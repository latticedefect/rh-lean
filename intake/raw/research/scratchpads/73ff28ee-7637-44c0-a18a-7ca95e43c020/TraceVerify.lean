import OAI.NumberTheory.DirichletL.Nonvanishing
open Lean Meta Elab Command
partial def oaiDeps (env : Environment) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[n]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | some ci => for d in ci.getUsedConstantsAsSet.toList do
        if (`OAI).isPrefixOf d && !seen.contains d then stack := stack.push d
    | none => pure ()
  return seen
#eval show CommandElabM Unit from do
  let env ← getEnv
  let d := oaiDeps env `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re
  for n in [`OAI.SevenEighths.ProbeFinalAssemblyCertifiedBands.chosen_moments_of_certified,
            `OAI.SevenEighths.ProbeFinalAssembly.common_probe_of_chosen_moments,
            `OAI.SevenEighths.HeckeCommonProbe.beta_le_seven_eighths,
            `OAI.SevenEighths.HeckeCommonProbe.zeta_of_common_probe,
            `OAI.SevenEighths.Continuation.nonzero_of_regularized_signal,
            `OAI.SevenEighths.ProbeFinalAssembly.SourceData.probe] do
    IO.println s!"{n}: {d.contains n}"
