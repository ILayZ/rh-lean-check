import Development.AutomorphicArithmetic.AutomorphicVarieties.CurveDVRSpecialization.AbsMain
/-! For every theorem declared in an editable module, try short closing tactics on its
elaborated statement. Writes auto_<shard>.json: one entry per theorem a tactic closed. -/
open Lean Elab Meta Term Command

partial def importClosure (env : Environment) (start : Name) : NameSet := Id.run do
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
      for imp in env.header.moduleData[i]!.imports do stack := stack.push imp.module
  return seen

def autoTactics : List String :=
  ["simp", "grind", "simp_all", "omega", "norm_num", "aesop", "tauto", "ring", "linarith", "fun_prop", "positivity", "decide"]

def tryTac (ty : Expr) (tac : String) : TermElabM (Option Expr) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic tac | return none
  let s ← saveState
  let ok ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := 40000 * 1000 }) <| withCurrHeartbeats do
        let mv ← mkFreshExprMVar ty
        let rem ← Tactic.run mv.mvarId! (Tactic.evalTactic stx)
        synthesizeSyntheticMVarsNoPostponing
        let v ← instantiateMVars mv
        pure (if rem.isEmpty && !v.hasSorry && !v.hasExprMVar then some v else none))
      (fun _ => pure none)
  s.restore
  return ok

elab "#try_auto" : command => do
  let env ← getEnv
  let shard := ((← IO.getEnv "SHARD").bind String.toNat?).getD 0
  let nsh := ((← IO.getEnv "NSHARDS").bind String.toNat?).getD 1
  let edMods := (← IO.FS.readFile "editable.txt").splitOn "\n" |>.filter (· ≠ "")
  let edSet : NameSet := edMods.foldl (fun s m => s.insert m.toName) {}
  let names := env.header.moduleNames
  let mut cands : Array (Name × Name) := #[]
  for (c, ci) in env.constants.map₁.toList do
    unless ci matches .thmInfo _ do continue
    if c.isInternal then continue
    let some mi := env.getModuleIdxFor? c | continue
    let m := names[mi.toNat]!
    if edSet.contains m then cands := cands.push (c, m)
  cands := cands.qsort (fun a b => a.1.toString < b.1.toString)
  let mut out : Array Json := #[]
  let mut closures : Std.HashMap Name NameSet := {}
  let mut i := 0
  for (c, m) in cands do
    i := i + 1
    if i % nsh != shard then continue
    let some ci := env.find? c | continue
    let some r ← liftCoreM (findDeclarationRanges? c) | continue
    let clo := match closures[m]? with
      | some s => s
      | none => importClosure env m
    closures := closures.insert m clo
    for tac in autoTactics do
      let some v ← liftTermElabM <| tryTac ci.type tac | continue
      -- every constant the proof uses must exist where the theorem is written
      let mut okDeps := true
      for d in v.getUsedConstants do
        if d == c then
          okDeps := false
        else if let some dmi := env.getModuleIdxFor? d then
          let dm := names[dmi.toNat]!
          if dm == m then
            match ← liftCoreM (findDeclarationRanges? d) with
            | some dr => if dr.range.pos.line ≥ r.range.pos.line then okDeps := false
            | none => pure ()
          else if !clo.contains dm then
            okDeps := false
      if okDeps then
        out := out.push <| Json.mkObj [("c", toJson c.toString), ("m", toJson m.toString), ("tac", toJson tac),
          ("sl", toJson r.range.pos.line), ("sc", toJson r.range.charUtf16),
          ("el", toJson r.range.endPos.line), ("ec", toJson r.range.endCharUtf16)]
        break
  IO.FS.writeFile s!"auto_{shard}.json" (Json.arr out).compress
  logInfo m!"shard {shard}/{nsh}: candidates {cands.size}, closed {out.size}"

#try_auto
