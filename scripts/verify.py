"""Portable verification script for the BPSW Lean 4 formalization.

Runs:
1. Static scan for forbidden tokens (sorry, axiom, native_decide, etc.)
   across all 1116 core formal modules, supplementary audit files, and variants/
2. Build all seven library targets, treating warnings as errors.
3. Axiom audit on formal/BPSW/ResolutionAudit.lean
4. Independent verification of RootCheck, Witness, Unbounded, and all 6 variant files
5. Kernel replay via scripts/replay_resolution.lean
"""
from pathlib import Path
import time
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB = "905b95818eb32af7874a58b427f50c1711a5e96c"
CORE_LIST = "2e7bf880f7c9d8cf4c0994348c3a26c7df1b82b2b151e21963dc626ac6260181"
LOCK_SHA256 = "ba7845d06df2b8575d13110db85b1c563711420e6b210913042fe823f402ab17"
TARGETS = ["BPSW", "ProofBranch", "Variants", "RootCheck", "Witness", "Unbounded", "Statements"]
BANNED_RE = re.compile(
    r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|axiom|unsafe|implemented_by|extern|run_tac|run_cmd|elab)\b"
)
EXTRA_FILES = [
    ("Statements.lean", "."),
    ("checks/RootCheck.lean", "checks"),
    ("checks/Witness.lean", "checks"),
    ("checks/Unbounded.lean", "checks"),
    ("variants/Variants/WW_WeakBPSW.lean", "variants"),
    ("variants/Variants/SW_StrongMRWeakLucas.lean", "variants"),
    ("variants/Variants/WS_WeakFermatStrongLucas.lean", "variants"),
    ("variants/Variants/SS_StrongBPSW_MethodA.lean", "variants"),
    ("variants/Variants/SS_StrongBPSW_MethodAStar.lean", "variants"),
    ("variants/Variants/EnhancedBPSW_BFW2021.lean", "variants"),
    ("variants/Variants/AllRefutations.lean", "variants"),
]
REQUIRED_ROOTS = [
    "BPSW.Resolution.common_composite",
    "BPSW.Resolution.not_correct_ss",
    "BPSW.Resolution.not_correct_ww",
    "BPSW.Resolution.not_correct_sw",
    "BPSW.Resolution.not_correct_ws",
]


def check_pins(root):
    if (root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.32.2":
        raise RuntimeError("Unexpected Lean toolchain")
    raw = (root / "lake-manifest.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != LOCK_SHA256:
        raise RuntimeError("Dependency manifest differs from the reviewed version")
    lock = json.loads(raw)
    pins = {p["name"]: p["rev"] for p in lock["packages"] if p["type"] == "git"}
    if len(pins) != len(lock["packages"]) or pins.get("mathlib") != MATHLIB:
        raise RuntimeError("Unexpected Mathlib revision or non-git dependency")
    index = (root / "formal.sha256").read_bytes()
    if hashlib.sha256(index).hexdigest() != CORE_LIST:
        raise RuntimeError("Core checksum index changed")
    expected = dict(line.split("  ", 1)[::-1] for line in index.decode().splitlines())
    actual = {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in (root / "formal").rglob("*.lean")}
    if len(actual) != 1116 or actual != expected:
        raise RuntimeError("Core file set or SHA-256 mismatch")


def collect_modules(root: Path):
    out, seen = [], set()
    extra = {Path(rel).stem: root / rel for rel, folder in EXTRA_FILES if folder != "variants"}

    def visit(mod: str):
        if mod in seen:
            return
        seen.add(mod)
        folder = "variants" if mod.split(".")[0] == "Variants" else "formal"
        src = extra.get(mod, root / folder / (mod.replace(".", "/") + ".lean"))
        text = src.read_text(encoding="utf-8-sig")
        imports = re.findall(r"(?m)^[ \t]*(?:public\s+)?import[ \t]+([\w.]+)", text)
        for imp in imports:
            if imp.split(".")[0] != "Mathlib":
                visit(imp)
        out.append((mod, src, imports))

    visit("BPSW.ResolutionAudit")
    for mod in extra:
        if mod != "Statements":
            visit(mod)
    visit("Variants")
    visit("Statements")
    if len(out) != 1129:
        raise RuntimeError(f"Unexpected module count {len(out)}")
    return out


def parse_axioms(output: str):
    reports = re.findall(r"'([^\r\n]+?)' depends on axioms:\s*\[([^\]]*)\]", output)
    if len(reports) != output.count("depends on axioms:"):
        raise RuntimeError("Failed to parse axiom output")
    ax = {name: [x.strip() for x in raw.split(",") if x.strip()] for name, raw in reports}
    for name in re.findall(r"'([^\r\n]+?)' does not depend on any axioms", output):
        ax[name] = []
    return ax


def run_cmd(cmd, cwd: Path, capture=False, timeout=3600):
    print(">>", " ".join(cmd), flush=True)
    if capture:
        return subprocess.run(
            cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout
        )
    res = subprocess.run(cmd, cwd=cwd, timeout=timeout)
    if res.returncode != 0:
        raise RuntimeError(f"Command failed with exit code {res.returncode}: {' '.join(cmd)}")
    return res


def main():
    start = time.monotonic()
    root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--static-only", action="store_true", help="Check inputs without running Lean")
    mode.add_argument("--fetch-cache", action="store_true", help="Fetch Mathlib imports before the build")
    args = parser.parse_args()

    # Step 1: Static scan
    check_pins(root)
    modules = collect_modules(root)
    seen_paths = {src for _, src, _ in modules}
    seen_paths.update(root / "scripts" / p for p in ("replay_resolution.lean", "replay_skips.lean"))
    inputs = set(root.glob("*.lean"))
    for folder in ("formal", "variants", "checks", "scripts"):
        inputs.update((root / folder).rglob("*.lean"))
    if inputs != seen_paths:
        raise RuntimeError(f"Unaccounted or missing Lean files: {inputs ^ seen_paths}")
    print(f"[1/5] Static scan on {len(seen_paths)} Lean files (1116 core, 13 additional, 2 drivers)...", flush=True)
    for src in seen_paths:
        text = src.read_text(encoding="utf-8-sig")
        m = BANNED_RE.search(text)
        if m:
            raise RuntimeError(f"Forbidden token '{m.group(0)}' in {src}")
    print("      Static scan OK.", flush=True)
    if args.static_only:
        print("Static checks only. No Lean verification was performed.")
        return
    lake = shutil.which("lake")
    if not lake:
        raise RuntimeError("Lake not found. Install elan first.")
    if args.fetch_cache:
        imports = sorted({m for _, _, imps in modules for m in imps if m.split(".")[0] == "Mathlib"})
        run_cmd([lake, "exe", "cache", "get", *imports], cwd=root, timeout=None)
        check_pins(root)

    # Step 2: Lake build
    print("[2/5] Building all proof and audit libraries...", flush=True)
    run_cmd([lake, "--wfail", "build", *TARGETS], cwd=root, timeout=None)
    check_pins(root)

    audit(root, lake, modules)
    print(f"Elapsed: {time.monotonic()-start:.1f} seconds.")
    print("ALL CHECKS PASSED.", flush=True)


def audit(root, lake, modules):
    # Step 3: Check ResolutionAudit axioms
    print("[3/5] Checking axioms in formal/BPSW/ResolutionAudit.lean...", flush=True)
    audit_src = root / "formal/BPSW/ResolutionAudit.lean"
    p = run_cmd(
        [lake, "env", "lean", "-j1", "-s65536", "--root", str((root / "formal").resolve()), str(audit_src.resolve())],
        cwd=root,
        capture=True,
        timeout=600,
    )
    body = p.stdout.decode("utf-8", errors="replace")
    if p.returncode != 0 or ": warning" in body or ": error" in body:
        print(body, flush=True)
        raise RuntimeError("ResolutionAudit check failed")
    ax = parse_axioms(body)
    expected = set(re.findall(r"(?m)^#print axioms +(\S+)", audit_src.read_text(encoding="utf-8-sig")))
    if set(ax) != expected or len(ax) != 11:
        raise RuntimeError("Incomplete core axiom audit")
    for name in REQUIRED_ROOTS:
        if name not in ax:
            raise RuntimeError(f"Missing axiom report for {name}")
    for name, used in ax.items():
        if not set(used) <= ALLOWED_AXIOMS:
            raise RuntimeError(f"Disallowed axioms for {name}: {used}")
    print(f"      ResolutionAudit axioms OK ({len(ax)} reports).", flush=True)

    # Step 4: Check supplementary audit and variant files
    print("[4/5] Checking supplementary audit files and all 6 BPSW variant files...", flush=True)
    count = len(ax)
    for rel, root_rel in EXTRA_FILES:
        src = root / rel
        lean_root = root / root_rel
        text = src.read_text(encoding="utf-8-sig")
        required = re.findall(r"(?m)^#print axioms +(\S+)", text)
        p = run_cmd(
            [lake, "env", "lean", "-j1", "-s65536", "--root", str(lean_root.resolve()), str(src.resolve())],
            cwd=root,
            capture=True,
            timeout=600,
        )
        body = p.stdout.decode("utf-8", errors="replace")
        if p.returncode != 0 or ": warning" in body or ": error" in body:
            print(body, flush=True)
            raise RuntimeError(f"Check failed for {rel}")
        file_ax = parse_axioms(body)
        if rel == "Statements.lean":
            print(body, flush=True)
            names = {"recurrence", "primes", "common", "refutations", "WW_iff", "SW_iff",
                     "WS_iff", "SS_iff", "AStar_iff", "Enhanced2021_iff"}
            if set(file_ax) != {"BPSW.Statements." + n for n in names}:
                raise RuntimeError("Missing or unexpected statement audit")
        count += len(file_ax)
        if not required or set(required) != set(file_ax):
            raise RuntimeError(f"Axiom report mismatch in {rel}: expected {required}, got {list(file_ax)}")
        for name, used in file_ax.items():
            if not set(used) <= ALLOWED_AXIOMS:
                raise RuntimeError(f"Disallowed axioms for {name} in {rel}: {used}")
        print(f"      {rel}: OK ({len(file_ax)} axiom reports)", flush=True)

    if count != 92:
        raise RuntimeError(f"Expected 92 axiom reports, got {count}")
    print("[5/5] Replaying all 1129 proof and audit modules...", flush=True)
    ext = sorted({imp for _, _, imps in modules for imp in imps if imp.split(".")[0] == "Mathlib"})
    loc = [mod for mod, _, _ in modules]
    with tempfile.TemporaryDirectory() as tmp:
        ext_file = Path(tmp) / "external.txt"
        loc_file = Path(tmp) / "local.txt"
        ext_file.write_text("\n".join(ext) + "\n", encoding="utf-8")
        loc_file.write_text("\n".join(loc) + "\n", encoding="utf-8")
        skips = run_cmd(
            [lake, "env", "lean", "-j1", "-s65536", "--run", "scripts/replay_skips.lean", str(loc_file)],
            cwd=root, capture=True, timeout=600,
        )
        listed = skips.stdout.decode("utf-8", errors="replace")
        print(listed, flush=True)
        check_skips(listed, skips.returncode)
        p = run_cmd(
            [lake, "env", "lean", "-j1", "-s65536", "--run", "scripts/replay_resolution.lean", str(ext_file), str(loc_file)],
            cwd=root,
            capture=True,
            timeout=3600,
        )
        out = p.stdout.decode("utf-8", errors="replace")
        print(out, flush=True)
        if (p.returncode != 0 or "warning:" in out or "error:" in out or
                not re.search(rf"(?m)^PASS local modules={len(loc)} entries=\d+ skipped=8\s*$", out)):
            raise RuntimeError("Kernel replay failed")

    print(f"Checked {count} axiom reports in total.")


def check_skips(output, code):
    expected = (Path(__file__).resolve().parent / "expected_skips.txt").read_text().splitlines()
    if code or len(expected) != 9 or sorted(output.splitlines()) != sorted(expected):
        raise RuntimeError("Unexpected skipped declarations")


if __name__ == "__main__":
    main()
