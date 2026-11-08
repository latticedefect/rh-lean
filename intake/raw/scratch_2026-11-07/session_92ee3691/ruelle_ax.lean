import Plans.Nov01.Ruelle.NSpinFull
import Plans.Nov01.Ruelle.Brandt167
open Lean in
run_meta do
  for n in (← getEnv).constants.toList.map (·.1) do
    let s := n.toString
    if s.endsWith "lee_yang_n_spin_ferromagnetic" || s.endsWith "ruelle_core_aux" || s.endsWith "lee_yang_brandt167" || s.endsWith "brandt167_zeros_on_circle" then
      logInfo m!"{n}: {← Lean.collectAxioms n}"
