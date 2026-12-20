import Lean.CoreM
open Lean

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a local module list")
  initSearchPath (← findSysroot)
  let mut count := 0
  for s in (← IO.FS.lines file) do
    let f ← findOLean s.toName
    let parts ← readModuleDataParts #[f]
    let some (data, _) := parts[0]? | throw (IO.userError s!"empty module {s}")
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"{s} {ci.name} isUnsafe={ci.isUnsafe} isPartial={ci.isPartial}"
        count := count + 1
  IO.println s!"skipped {count}"
