import SlopeTwoCriterion
import Lean.Util.FoldConsts
import Lean.DeclarationRange
open Lean Elab Command
private partial def listDeps (todo : List Name) (seen : NameSet) : CommandElabM Unit := do
  match todo with
  | []=>return
  | c::rest=>
    if seen.contains c then listDeps rest seen else
    let seen:=seen.insert c
    let env←getEnv
    let some idx:=env.getModuleIdxFor? c | listDeps rest seen
    let mod:=env.header.moduleNames[idx]!
    let root:=mod.getRoot.toString
    if ["Mathlib","Init","Lean","Std","Batteries","OMAReductions","OMAStatements","FormalConjectures","Qq","Aesop","ProofWidgets","Plausible","ImportGraph"].contains root then listDeps rest seen else
    let some info:=env.find? c | listDeps rest seen
    let deps:=info.getUsedConstantsAsSet.toList
    let r←findDeclarationRanges? c
    let pos:=r.map (fun v=>(v.range.pos.line,v.range.endPos.line))
    liftIO <| IO.println s!"SRCDEP {mod} {c} {pos} {deps.length}"
    listDeps (deps++rest) seen
run_cmd listDeps [`MinkowskiSeparation.CenterGrowth.reverse_calibrated_with_area,`MinkowskiSeparation.MixedGrowth.Chords.integer_row_adjacent] {}
