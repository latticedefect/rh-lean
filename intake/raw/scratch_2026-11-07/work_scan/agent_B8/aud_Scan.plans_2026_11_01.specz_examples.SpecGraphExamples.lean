import Scan.plans_2026_11_01.specz_examples.SpecGraphExamples
open Lean Meta

def isRHConcl (e : Expr) : Bool :=
  e.isConstOf ``RiemannHypothesis || e.isConstOf `RH.Thesis.RiemannHypothesis || e.isConstOf `RH.Hub.Leaf ||
  (e.isAppOfArity ``Ne 3 && (e.getArg! 1).getAppFn.isConstOf ``riemannZeta) ||
  (e.getAppFn.isConstOf `RH.Thesis.RiemannHypothesis) || e.getAppFn.isConstOf `RH.Thesis.PhotonFree.PhotonFreePositivity

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let some idx := mods.findIdx? (· == `Scan.plans_2026_11_01.specz_examples.SpecGraphExamples) | logInfo "nomod"
  let mut rows : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some i := env.getModuleIdxFor? n | continue
    unless i.toNat == idx do continue
    rows := rows.push (n, ci)
  for (n, ci) in rows do
    let kind := match ci with | .thmInfo _ => "thm" | .axiomInfo _ => "AXIOM" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .opaqueInfo _ => "opaque" | _ => "other"
    if kind == "ind" || kind == "other" then continue
    let (cls, hyps, concl) ← forallTelescope ci.type fun xs c => do
      let mut hs : Array String := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit then
          let nm := if d.userName.hasMacroScopes then "_" else d.userName.toString
          hs := hs.push s!"({nm} : {← ppExpr d.type})"
      let cl := if isRHConcl c then "DOOR" else if c.isAppOfArity ``Iff 2 && (isRHConcl (c.getArg! 0) || isRHConcl (c.getArg! 1)) then "IFFRH" else "-"
      return (cl, hs, toString (← ppExpr c))
    let axs ← if kind == "thm" || kind == "def" then collectAxioms n else pure #[]
    let ax := axs.filter (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound)
    let flag := if cls != "-" then s!"\t{String.intercalate " " hyps.toList} ⊢ {concl}" else ""
    IO.println s!"ROW\t{n}\t{kind}\t{cls}\t{ax.toList}{flag}"
