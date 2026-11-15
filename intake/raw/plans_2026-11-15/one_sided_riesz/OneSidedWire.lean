-- rh-lean's own (2026-11-15; Tom: "does it open other stuff widen core is not the only thing we have", "keep and mark in
-- the dag the useful stuff"). What the one-sided door feeds elsewhere in the record: a one-sided bound at one fixed
-- exponent, for one sign, gives a zero-free half-plane (`RieszDoor.zeta_ne_zero_of_oneSided_exponent`), and with it
-- the fold route's first step and its rungs (`plans_2026-11-08/fold_step/FoldStep.lean`) and the sealed de Bruijn
-- statement `realRooted_of_sevenEighths`. Intake only: not built, not in the DAG.
import RieszDoor
import FoldStep
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_realRooted_of_sevenEighths

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open RH.FoldStepChase RH.FoldOrbits

/-- A one-sided bound at exponent `e` makes `ζ` zero-free on `Re s > ½ + e` (the fold route's `ZeroFreeAbove`).
Proof path: the one-sided door as a feeder of the fold route. -/
theorem zeroFreeAbove_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    ZeroFreeAbove (1 / 2 + e) :=
  fun s hs => zeta_ne_zero_of_oneSided_exponent k σ hσ e he hbound s hs

/-- **The first fold step from a one-sided bound.** Any exponent `e < ½`, one sign: `FoldStepAt 4` (the quasi-Riemann
hypothesis). Proof path: the fold route's first step down from the photon rung, fed by a reader bound. -/
theorem foldStepAt_four_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e) (he2 : e < 1 / 2)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    FoldStepAt 4 :=
  foldStepAt_four_iff_quasiRH.2 ⟨1 / 2 + e, by linarith, zeroFreeAbove_of_oneSided k σ hσ e he hbound⟩

/-- **The rungs a one-sided bound makes definite**: every rung `D` with `2 + 4e < D ≤ 4`.
Proof path: the exponent of the one-sided bound is the rung: `D = 2 + 4e`. -/
theorem rungs_definite_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    ∀ D : ℝ, 2 + 4 * e < D → D ≤ 4 → RungDefinite D := fun D hD h4 =>
  (rungs_definite_iff_zeroFree (θ := 1 / 2 + e) (by linarith)).2
    (zeroFreeAbove_of_oneSided k σ hσ e he hbound) D (by linarith) h4

/-- **De Bruijn: real-rootedness from a one-sided bound.** If for one sign `σ · errK k x ≤ C · x^(k + ½ + 3/8)` for all
large `x`, then `H_t` is real-rooted for every `t ≥ 9/128` (the sealed `realRooted_of_sevenEighths`).
Proof path: the hypothesis "no zero right of 7/8" of the sealed de Bruijn statements, supplied by the one-sided door. -/
theorem realRooted_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + 3 / 8)) :
    ∀ t : ℝ, 9 / 128 ≤ t → RH.Thesis.Polya.RealRooted t :=
  RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.realRooted_of_sevenEighths
    (fun s hs => zeta_ne_zero_of_oneSided_exponent k σ hσ (3 / 8) (by norm_num) hbound s (by linarith))

end RH.OneSided

#print axioms RH.OneSided.zeroFreeAbove_of_oneSided
#print axioms RH.OneSided.foldStepAt_four_of_oneSided
#print axioms RH.OneSided.rungs_definite_of_oneSided
#print axioms RH.OneSided.realRooted_of_oneSided
