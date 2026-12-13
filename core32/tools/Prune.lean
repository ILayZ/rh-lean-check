import Development.AutomorphicArithmetic.AutomorphicVarieties.CurveDVRSpecialization.AbsMain
open Lean Elab Command

def isProjectMod (m : Name) : Bool :=
  !(m.getRoot ∈ [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets,
     `Plausible, `ImportGraph, `LeanSearchClient, `Lake])

partial def modClosure (env : Environment) (start : Name) : NameSet := Id.run do
  let names := env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for i in [0:names.size] do idx := idx.insert names[i]! i
  let mut seen : NameSet := {}
  let mut stack := #[start]
  while h : stack.size > 0 do
    let m := stack.back
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := idx[m]? then
      for imp in env.header.moduleData[i]!.imports do
        if isProjectMod imp.module then stack := stack.push imp.module
  return seen

elab "#prune_report" : command => do
  let env ← getEnv
  let top := `Development.AutomorphicArithmetic.AutomorphicVarieties.CurveDVRSpecialization.AbsMain
  let frozenTop := `Development.AutomorphicArithmetic.AutomorphicVarieties.CurveDVRSpecialization.SecondThirdPrimeConditionTransferAlt
  let all := modClosure env top
  let frozen := modClosure env frozenTop
  let editable := all.toList.filter (!frozen.contains ·)
  let edSet : NameSet := editable.foldl (·.insert ·) {}
  -- reachability from absMain
  let mut reach : NameSet := {}
  let mut stack := #[`UpperTheory.V.Pr.absMain]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if reach.contains c then continue
    reach := reach.insert c
    if let some ci := env.find? c then
      for d in ci.type.getUsedConstants do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do stack := stack.push d
      match ci with
      | .inductInfo ii => for k in ii.ctors do stack := stack.push k
      | .ctorInfo ki => stack := stack.push ki.induct
      | _ => pure ()
  -- collect ranges per module
  let names := env.header.moduleNames
  let mut out : Array Json := #[]
  for (c, _) in env.constants.map₁.toList do
    let some mi := env.getModuleIdxFor? c | continue
    let m := names[mi.toNat]!
    unless edSet.contains m do continue
    let some r ← liftCoreM (findDeclarationRanges? c) | continue
    out := out.push <| Json.mkObj [("c", toJson c.toString), ("m", toJson m.toString),
      ("keep", toJson (reach.contains c)),
      ("sl", toJson r.range.pos.line), ("sc", toJson r.range.charUtf16),
      ("el", toJson r.range.endPos.line), ("ec", toJson r.range.endCharUtf16)]
  let res := Json.mkObj [("editable", toJson (editable.map toString)),
    ("frozen", toJson (frozen.toList.map toString)), ("decls", Json.arr out)]
  IO.FS.writeFile "prune_report.json" res.compress
  logInfo m!"editable {editable.length} frozen {frozen.size} decls {out.size} reachable {reach.size}"

#prune_report
