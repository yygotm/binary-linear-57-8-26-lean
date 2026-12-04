import Lake
open Lake DSL

package binaryDistance26 where
  version := v!"0.1.0"
  weakLeanArgs := #["-j1"]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib BinaryBasics
lean_lib CodeArithmetic
lean_lib Binary58
lean_lib Binary60
lean_lib Binary57
lean_lib BinaryD26
lean_lib Verification57

private def verifyJobs : Option String := get_config? verifyJobs

@[default_target]
target checked pkg : Unit := do
  let width := (verifyJobs.bind String.toNat?).getD 1
  unless width == 1 || width == 2 do
    error "verifyJobs must be 1 or 2"
  let rows ← IO.FS.lines (pkg.dir / "BuildGraph.csv")
  let mut active := #[]
  for row in rows.toList.drop 1 do
    let name := (row.splitOn ",").head!.toName
    let some m ← findModule? name | error s!"Unknown module {name}"
    active := active.push (← m.leanArts.fetch)
    if active.size == width then
      if let some first := active[0]? then
        discard first.await
        active := active.extract 1 active.size
  for job in active do
    discard job.await
  return Job.nil
