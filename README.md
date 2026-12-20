# Infinitely many composite numbers pass six Baillie–PSW tests

**Start with [Statements.lean](Statements.lean).** This is the single file to read to determine which tests and which claims Lean checks. It includes the strengthened 2021 test. The proof is an existence proof. It supplies no numerical counterexample.

For every natural bound $B$, **one and the same** squarefree composite $N$ passes all six tests. It has a prime divisor $a$ with $B < a < N$. The bound applies to at least one prime divisor. There is no assertion here that the smallest prime divisor exceeds $B$. All six tests also accept every prime.

## 1. What to inspect

In [Statements.lean](Statements.lean), the namespace is `BPSW.Statements`. Section numbers below refer to the comments in that file.

| Section | What to compare with the mathematical claim |
|---|---|
| 1 · `recurrence` | The actual Lucas functions have initial pairs $(0,1)$ and $(2,P)$ and satisfy $W_{i+2}=P W_{i+1}-Q W_i$. |
| 2 · `D`, `Q`, `Pstar`, `Qstar`, `guards` | The first index, the gcd tests, input restrictions and the two parameter conventions. |
| 3 · `fermat`, `mr`, `ordinary`, `strong` | The actual modular equalities and ranges of the exponents. Equality in `ZMod n` means equality modulo $n$. |
| 4 · `WW` through `Enhanced2021` | The six predicates. The same index $k$ is used in every condition within a test. |
| 5 · the six `_iff` theorems | For every natural $n$, the corresponding Boolean function returns `true` **if and only if** the displayed arithmetic predicate holds. |
| 6 · `primes`, `common`, `refutations` | Every prime passes. For each $B$, a single existentially quantified $N$ passes all six tests. Each of the six universal equivalences with `Nat.Prime` is false. |

### Which version is which?

| Predicate | Base 2 | Lucas | Selfridge | Extra conditions |
|---|---|---|---|---|
| `WW` | Fermat | Ordinary | A | — |
| `SW` | Strong Miller–Rabin | Ordinary | A | — |
| `WS` | Fermat | Strong | A | — |
| `SS` | Strong Miller–Rabin | Strong | A | — |
| `AStar` | Strong Miller–Rabin | Strong | A* | — |
| **`Enhanced2021`** | **Strong Miller–Rabin** | **Strong** | **A*** | **Lucas V and Euler–Jacobi** |

**Parameter selection.** The domain is the natural numbers. The input 2 is accepted separately. Otherwise the input must be odd, at least 3 and nonsquare. Search $D=5,-7,9,-11,13,-15,\ldots$ for the first Jacobi symbol $(D/n)=-1$. Up to and including that index a proper common divisor $1<\gcd(|D|,n)<n$ causes rejection. A gcd equal to $n$ is not a proper factor. Method A uses $P=1$ and $Q=(1-D)/4$. Method A* uses $P=Q=5$ at $D=5$ and Method A otherwise. The selected $Q$ must satisfy $\gcd(|Q|,n)=1$.

**The 2021 comparison.** Read the [English Wikipedia description and its “Other changes” section](https://en.wikipedia.org/wiki/Baillie%E2%80%93PSW_primality_test#Other_changes) together with [Baillie, Fiori and Wagstaff, *Strengthening the Baillie–PSW Primality Test*, section 6](https://arxiv.org/pdf/2006.14425#page=9) ([journal version](https://doi.org/10.1090/mcom/3616)). Compare the five steps with `Enhanced2021` in this order.

1. `mr n` is the strong base-2 test.
2. `guards` with `Pstar` and `Qstar` implements Method A*. For an odd input, a zero Jacobi symbol with $n$ not dividing $D$ gives precisely the proper-gcd rejection above.
3. `strong` is the strong Lucas condition with the selected pair.
4. $V_{n+1}(P,Q)\equiv 2Q\pmod n$.
5. $Q^{(n+1)/2}\equiv Q\cdot(Q/n)\pmod n$, with the Jacobi symbol on the right.

The optional preliminary trial division mentioned by Wikipedia is omitted. The displayed predicate spells out the square check and coprimality guard. It specifies acceptance, independent of evaluation order. This scope matters when comparing the theorem with programs that add extra screens. For the executable definitions see [Common.lean](variants/Variants/Common.lean) and [Executable.lean](formal/BPSW/Executable.lean).

## 2. Reproduce on a fresh machine

**GitHub alternative.** On the default branch of a repository containing this [workflow](.github/workflows/verify.yml), open **Actions → Verify Lean proof → Run workflow**. Select the branch, start the run and compare its printed commit hash with the revision you intend to verify. The Ubuntu job uses the same script as below. It is manual and restores no project build cache. A timeout is inconclusive. The local commands have no overall job limit.

Use a current 64-bit Ubuntu installation, for example Ubuntu 24.04. On Windows, a fresh Ubuntu environment can be installed from an administrator PowerShell with `wsl --install -d Ubuntu-24.04`. Restart if prompted, launch Ubuntu and create the Linux user. Run the following commands **inside Ubuntu**. Work in the Linux home directory. No preinstalled Lean, Elan, Mathlib, editor or Python packages are required.

Allow several hours and a reliable internet connection. One earlier sequential Windows build took **2 h 30 min** for the 1,116 core modules alone. A separate Windows run with those core objects available took **3 minutes** to recheck the core audit, compile the other 13 modules and replay all 1,129 modules, including **58 seconds** for replay. For planning, allow roughly **3–5 hours** including setup, the remaining modules and replay. This estimate has not been benchmarked on a fresh Ubuntu runner. A slower machine or a Mathlib cache miss can take longer. Budget about 25 GiB of free disk space and 16 GiB of RAM as a starting point. On a constrained machine use `LEAN_NUM_THREADS=1`.

```bash
set -euo pipefail
sudo apt-get update
sudo apt-get install -y git curl ca-certificates python3 build-essential zstd unzip
cd "$HOME"
git clone https://github.com/ivanovmp/bpsw-refutation-lean.git
cd bpsw-refutation-lean
git rev-parse HEAD
time bash scripts/check.sh 2>&1 | tee ../bpsw-verification.log
```

For an archive, install the same packages, extract the ZIP in a new directory, enter the directory containing `lean-toolchain` and run the final command with `set -o pipefail` enabled. Record the ZIP SHA-256 in place of the Git commit. Do not bring in any compiled project files from another build.

[check.sh](scripts/check.sh) installs [Elan](https://lean-lang.org/install/manual/) if missing, selects [Lean 4.32.2](lean-toolchain), then runs `python3 -B -X utf8 scripts/verify.py --fetch-cache`. The [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/commit/905b95818eb32af7874a58b427f50c1711a5e96c) and its dependencies. The cache request names only the imported Mathlib modules and their dependencies. It does not fetch any precompiled BPSW proof. Keep the manifest as shipped.

## 3. What counts as success?

Require exit code **0** and the final line **`ALL CHECKS PASSED.`** Inspect the preceding output of [verify.py](scripts/verify.py).

| Stage | Required evidence |
|---|---|
| 1 | Static scan of 1,131 Lean sources, including two replay drivers. All 1,116 core source hashes and the manifest digest match. |
| 2 | Lake successfully builds `BPSW ProofBranch Variants RootCheck Witness Unbounded Statements` with warnings treated as errors. |
| 3 | All 11 reports from [ResolutionAudit.lean](formal/BPSW/ResolutionAudit.lean) are present. |
| 4 | The displayed `common` and `refutations` types match section 6 of [Statements.lean](Statements.lean). All 92 axiom reports across stages 3 and 4 pass, including the ten in that file. |
| 5 | The output lists the replayed theorems, including `BPSW.Statements.common` and `BPSW.Statements.refutations`, then `PASS local modules=1129 entries=… skipped=8`. |

`--static-only` checks files without invoking Lean. It cannot certify a proof. If the full run is interrupted, rerun `bash scripts/check.sh` in the same checkout to reuse completed Lake work. For a fresh reproduction use a new checkout.

## 4. Independently inspect the Lean output

After the build, the following commands use Lean directly. The first rebuilds the seven targets as needed. The second checks the source of the public statements, displays the main types and prints all ten dependency reports. You can inspect them without relying on the Python parser.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake --wfail build BPSW ProofBranch Variants RootCheck Witness Unbounded Statements
lake env lean -j1 -s65536 --root . Statements.lean
```

To query the built module separately without creating any source files, run this command in the same directory.

```bash
lake env lean -j1 -s65536 --stdin <<'LEAN'
import Statements
#print BPSW.Statements.Enhanced2021
#check @BPSW.Statements.Enhanced2021_iff
#check @BPSW.Statements.common
#check @BPSW.Statements.refutations
#print axioms BPSW.Statements.Enhanced2021_iff
#print axioms BPSW.Statements.common
#print axioms BPSW.Statements.refutations
LEAN
```

**Reading the reports.** `#print axioms` reports transitive axiom dependencies of the named declaration. Every list must be a subset of `[propext, Classical.choice, Quot.sound]`. The three final results are expected to report exactly those three. In particular, `sorryAx` or any additional assumption is a failure. The source token scan is only a preliminary check.

**Replay boundary.** [replay_resolution.lean](scripts/replay_resolution.lean) imports external Mathlib modules, verifies the named local roots are absent initially, rejects local axiom declarations and replays the local modules in dependency order. It compares the types of the safe, non-partial declarations and checks the named results are theorems. The entry total includes eight compiler-generated partial declarations. [replay_skips.lean](scripts/replay_skips.lean) enumerates them and the verifier compares their exact names and flags with [expected_skips.txt](scripts/expected_skips.txt). None is a theorem. Lean, its runtime and the external imported environment are trusted. This is a replay using Lean's kernel, not an independent implementation of that kernel.

## 5. Source map and attribution

- [Statements.lean](Statements.lean) is the public mathematical interface. [AllRefutations.lean](variants/Variants/AllRefutations.lean) gives the combined result for the six executable tests.
- [Resolution.lean](formal/BPSW/Resolution.lean) contains the original four refutations. [checks](checks/) contains supplementary Lean checks. [formal.sha256](formal.sha256) records the exact core sources.
- Mikhail Ivanov initiated and directed the project and contributed to the proof idea with AI assistance. The detailed argument and formalization were developed with OpenAI models, including GPT-6.3 Astra and GPT-6.2 Sol. AI tools also assisted with packaging and verification.
- [MIT license](LICENSE).
