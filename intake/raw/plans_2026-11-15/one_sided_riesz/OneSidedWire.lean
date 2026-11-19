import RieszDoor
import FoldStep
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_realRooted_of_sevenEighths
import Theorems.Thm_RH_Connections_Wire_widen_core_iff_rungDefinite_all
import Theorems.Thm_RH_FoldOrbits_rh_of_rungDefinite

/-!
# What the one-sided door feeds on the fold route

A one-sided bound, for one sign, on Riesz's error `errK k` at one exponent `e` makes `ζ` zero-free on `Re s > ½ + e`
(`zeroFreeAbove_of_oneSided`), which gives the fold route's first step (`foldStepAt_four_of_oneSided`), the rungs
`2 + 4e < D ≤ 4` (`rungs_definite_of_oneSided`) and, at `e = 3/8`, de Bruijn's real-rootedness of `H_t` for `t ≥ 9/128`
(`realRooted_of_oneSided`). At every exponent `e > 0` it makes every rung `2 < D ≤ 4` definite, so it gives the widening
step at every level (`widen_core_of_oneSided`) and the Riemann hypothesis through the rungs
(`riemannHypothesis_of_oneSided_rungs`).
-/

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
    ∀ D : ℝ, 2 + 4 * e < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D := fun D hD h4 =>
  (rungs_definite_iff_zeroFree (θ := 1 / 2 + e) (by linarith)).2
    (zeroFreeAbove_of_oneSided k σ hσ e he hbound) D (by linarith) h4

/-- **De Bruijn: real-rootedness from a one-sided bound.** If for one sign `σ · errK k x ≤ C · x^(k + ½ + 3/8)` for all
large `x`, then `H_t` is real-rooted for every `t ≥ 9/128` (`realRooted_of_sevenEighths`).
Proof path: the hypothesis "no zero right of 7/8" of the de Bruijn statements, supplied by the one-sided door. -/
theorem realRooted_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + 3 / 8)) :
    ∀ t : ℝ, 9 / 128 ≤ t → RH.Thesis.Polya.RealRooted t :=
  RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.realRooted_of_sevenEighths
    (fun s hs => zeta_ne_zero_of_oneSided_exponent k σ hσ (3 / 8) (by norm_num) hbound s (by linarith))

/-- **The one-sided rungs.** If for one sign `σ` and every exponent `e > 0`, `σ · errK k x ≤ C · x^(k + ½ + e)` for all
large `x`, then every rung `2 < D ≤ 4` is definite.
Proof path: rung `D` is made definite by the bound at the exponent `e = (D − 2)/8`. -/
theorem rungs_all_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ e : ℝ, 0 < e → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    ∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D := fun D hD h4 =>
  rungs_definite_of_oneSided k σ hσ ((D - 2) / 8) (by linarith) (hbound _ (by linarith)) D (by linarith) h4

/-- **The widening step from one-sided bounds.** Under the hypothesis of `rungs_all_of_oneSided`, at every integer
`n ≥ 2`, photon-free positivity at level `n` gives `0 ≤ weilForm n g` on every window `g` of level `n + 1` with pole
moment zero.
Proof path: the widening step at every level is the live path's open statement, and by `widen_core_iff_rungDefinite_all`
it is every rung `2 < D ≤ 4`; the one-sided bounds give the rungs. -/
theorem widen_core_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ e : ℝ, 0 < e → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
        0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.Connections.Wire.widen_core_iff_rungDefinite_all.2 (rungs_all_of_oneSided k σ hσ hbound)

/-- **The one-sided door through the rungs.** Under the hypothesis of `rungs_all_of_oneSided`, Mathlib's
`RiemannHypothesis` holds.
Proof path: the fold route's door `rh_of_rungDefinite`, every rung `2 < D ≤ 4` definite, fed by the one-sided bounds. -/
theorem riemannHypothesis_of_oneSided_rungs (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ e : ℝ, 0 < e → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    RiemannHypothesis :=
  rh_of_rungDefinite (rungs_all_of_oneSided k σ hσ hbound)

end RH.OneSided

#print axioms RH.OneSided.zeroFreeAbove_of_oneSided
#print axioms RH.OneSided.foldStepAt_four_of_oneSided
#print axioms RH.OneSided.rungs_definite_of_oneSided
#print axioms RH.OneSided.realRooted_of_oneSided
#print axioms RH.OneSided.rungs_all_of_oneSided
#print axioms RH.OneSided.widen_core_of_oneSided
#print axioms RH.OneSided.riemannHypothesis_of_oneSided_rungs
