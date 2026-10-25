import Mathlib
import OAI.Thesis.RHProof.GraphRH
import OAI.Thesis.RHProof.GramPoints

/-!
# Two thesis axioms are inconsistent as stated (2026-10-24)

The ported thesis (`OAI/Thesis/RHProof/`, copied verbatim from `thesis_final/14_number_theory/rh_proof/lean`) states
some of its inputs as `axiom`s. Two of them prove `False`:

* `RHProof.GraphRH.deligne_bound (q) (hq : 0 < q) (lam) (hcusp : True) : lam ^ 2 ≤ 4 * q` quantifies over **every**
  real `lam` (the `hcusp : True` hypothesis carries no information), so `q = 1, lam = 3` gives `9 ≤ 4`
  (`deligne_bound_inconsistent`). Deligne's bound holds for Hecke eigenvalues of cusp forms, not for arbitrary reals.
* `RHProof.GramPoints.gramPoint_exists_unique (n) (hn : n ≥ 1) : ∃! t, 2π < t ∧ riemannSiegelTheta t = nπ`. The thesis's
  `riemannSiegelTheta t = arg Γ(¼ + it/2) − (t/2) log π` uses the principal `arg ≤ π`, so for `t > 2π` it is
  `< π − π log π < 0 < π` (`log π > 1`): no `t` exists for `n = 1` (`gramPoint_axiom_inconsistent`). The classical Gram
  points need the continuous branch of `θ`.

`RHProof.Main.riemann_hypothesis_via_gram` and `rh_of_gram_nonneg` rest on the second (wiring report `[AXIOM]`s), so
that route is vacuous as formalized. (Sweep 3 also reports `LeeYang.lee_yang_circle_theorem` inconsistent at `n = 3`,
all `A_ij = −1`, `z_k = −2 + √3`; not re-checked here.)
-/

namespace OAI

namespace Bridge.ThesisAxiomCheck

/-- **`deligne_bound` proves `False`.** -/
theorem deligne_bound_inconsistent : False := by
  have h := RHProof.GraphRH.deligne_bound 1 one_pos 3 trivial
  norm_num at h

/-- **`gramPoint_exists_unique` proves `False`:** with the principal `arg`, `θ(t) < 0` for `t > 2π`. -/
theorem gramPoint_axiom_inconsistent : False := by
  obtain ⟨t, ⟨ht, hθ⟩, -⟩ := RHProof.GramPoints.gramPoint_exists_unique 1 le_rfl
  rw [RHProof.ThroatMeasure.riemannSiegelTheta_real] at hθ
  have harg := Complex.arg_le_pi (RHProof.ThroatMeasure.gammaArg t)
  have hlog : 1 < Real.log Real.pi := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  have hpi := Real.pi_pos
  have h2 : Real.pi < t / 2 * Real.log Real.pi := by
    have : Real.pi < t / 2 := by linarith
    nlinarith
  push_cast at hθ
  linarith

end Bridge.ThesisAxiomCheck

end OAI

#print axioms OAI.Bridge.ThesisAxiomCheck.deligne_bound_inconsistent
#print axioms OAI.Bridge.ThesisAxiomCheck.gramPoint_axiom_inconsistent
