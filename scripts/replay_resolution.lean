import Lean.Replay
import Lean.CoreM

/- Additional audit outside the proof. Read Mathlib as usual, but submit each
   local module's safe declarations to the kernel in topological order.
   The proof uses no declarations from this executable. -/
open Lean

def main (args : List String) : IO Unit := do
  let [externalFile, localFile] := args | throw (IO.userError "expected two module lists")
  initSearchPath (← findSysroot)
  let externalNames ← IO.FS.lines externalFile
  let locals ← IO.FS.lines localFile
  let mut imports : Array Import := #[]
  for s in externalNames do
    let n := s.toName
    unless (`Mathlib).isPrefixOf n do
      throw (IO.userError s!"unexpected external module {n}")
    imports := imports.push { module := n }
  let mut env ← importModules imports {} 0
  let roots := [`BPSW.Resolution.not_correct_ss, `BPSW.Resolution.common_composite,
    `BPSW.Resolution.not_correct_ww, `BPSW.Resolution.not_correct_sw, `BPSW.Resolution.not_correct_ws,
    `BPSW.Unbounded.unbounded_common_composite,
    `BPSW.Variants.EnhancedBPSW_BFW2021.spec,
    `BPSW.Variants.AllRefutations.all_six_accept_primes,
    `BPSW.Variants.AllRefutations.unbounded_common_composite_all_six,
    `BPSW.Variants.AllRefutations.all_six_not_correct,
    `BPSW.Statements.recurrence, `BPSW.Statements.WW_iff, `BPSW.Statements.SW_iff,
    `BPSW.Statements.WS_iff, `BPSW.Statements.SS_iff, `BPSW.Statements.AStar_iff,
    `BPSW.Statements.Enhanced2021_iff, `BPSW.Statements.primes,
    `BPSW.Statements.common, `BPSW.Statements.refutations]
  for n in roots do
    if (env.toKernelEnv.find? n).isSome then throw (IO.userError s!"preloaded {n}")
  let mut entries := 0
  let mut skipped := 0
  let mut modules := 0
  for s in locals do
    let f ← findOLean s.toName
    let parts ← readModuleDataParts #[f]
    let some (data, _) := parts[0]? | throw (IO.userError s!"empty module {s}")
    if data.isModule then throw (IO.userError s!"unexpected split object {s}")
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw (IO.userError s!"unexpected local assumption {ci.name}")
      if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
      cs := cs.insert ci.name ci
    try
      env ← env.replay cs
    catch e =>
      throw (IO.userError s!"in {s}: {e}")
    for (name, ci) in cs do
      unless ci.isUnsafe || ci.isPartial do
        let some newInfo := env.toKernelEnv.find? name | throw (IO.userError s!"absent after replay {name}")
        unless newInfo.type == ci.type do throw (IO.userError s!"changed type {name}")
    entries := entries + cs.size
    modules := modules + 1
    if modules % 100 == 0 then IO.println s!"{modules} {s}"
  for n in roots do
    let some (.thmInfo _) := env.toKernelEnv.find? n | throw (IO.userError s!"missing theorem {n}")
    IO.println s!"replayed {n}"
  IO.println s!"PASS local modules={modules} entries={entries} skipped={skipped}"
