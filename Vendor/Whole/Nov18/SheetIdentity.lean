-- VENDORED from intake/raw/plans_2026-11-18/two_block_n3/SheetIdentity.lean@bc4e05055 (whole file, sealed as it is; source sha256 6b6aafed284ab8719ee91f414c83f6eef3c9d67843edf807728a08acbf0b2d5e): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_OddPrimeTwo_integrableOn_sq_one
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four
import Definitions.Def_U63_DedekindGaussian
import Mathlib

/-!
# The sheet identity for `ℚ(i)`: the two sheets of the Dedekind form are one form

`weilFormK = weilForm + weilFormChi` is the Weil form of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)`. The two sheets differ by exactly:
the Wick flip term `π sech(πτ)` (the record's `flipKernel` doubled, `RH.HornWick.Wick`), the conductor `log 4`, and the
primes that do not split, weighted `1 − χ₋₄(n)` (2 for the inert primes, 1 for the ramified prime 2). The kernel half is the
sealed `archKernelChi_sub_archKernel`; the prime half is `chi4`-bookkeeping on the two combs.
-/

namespace RH.Connect.SheetIdentity

open RH.Thesis RH.Plans.DedekindGaussian MeasureTheory Set
open scoped ArithmeticFunction

/-- The swapped and ramified primes' comb: `Σ_{n ≤ x} Λ(n)(1 − χ₋₄(n)) n^{−1/2} A_g(log n)`. On the proof path it is
the only arithmetic difference between the two sheets of the `ℚ(i)` form. -/
noncomputable def swapComb (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (1 - chi4 n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- The flip form `(1/π) ∫₀^∞ ĝ(τ)² π sech(πτ) dτ`, the archimedean difference of the two sheets beyond `log 4`. -/
noncomputable def flipFormChi (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))

/-- The twisted comb is `ζ`'s comb minus the swap comb. -/
theorem primeCombChi_eq (x : ℝ) (g : ℝ → ℝ) : primeCombChi x g = primeComb x g - swapComb x g := by
  unfold primeCombChi primeComb swapComb
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem integrableOn_flip {g : ℝ → ℝ} (h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0)) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Ioi 0) := by
  refine Integrable.mul_bdd (c := Real.pi) h2 ?_ ?_
  · exact (Continuous.div continuous_const (by fun_prop) fun τ => (Real.cosh_pos _).ne').aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun τ => ?_
    have hc : 1 ≤ Real.cosh (Real.pi * τ) := Real.one_le_cosh _
    have hpos : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
    rw [Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos hpos)]
    exact div_le_self Real.pi_pos.le hc

/-- **The sheet identity.** On any `g` whose transform square is integrable against `ζ`'s kernel and against `1`, the
`L(·, χ₋₄)` sheet of the `ℚ(i)` form is `ζ`'s pole-free form plus the flip form, plus `log 4` times the `L²` mass, plus
twice the swap comb. On the proof path it says where the two sheets of the `ℚ(i)` ladder (`riemannHypothesis_of_pfLevelK_ge_four`)
can differ: only by these three terms, the first two nonnegative. -/
theorem weilFormChi_eq_sheet (x : ℝ) (g : ℝ → ℝ)
    (hA : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Ioi 0))
    (h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0)) :
    weilFormChi x g = (weilForm x g - 2 * poleMoment g ^ 2) + flipFormChi g
      + Real.log 4 * ((1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2) + 2 * swapComb x g := by
  have hk : ∀ τ, cosTransform g τ ^ 2 * archKernelChi τ =
      (cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)))
        + Real.log 4 * cosTransform g τ ^ 2 := fun τ => by
    have := archKernelChi_sub_archKernel τ
    rw [show archKernelChi τ = archKernel τ + (Real.pi / Real.cosh (Real.pi * τ) + Real.log 4) by linarith]
    ring
  have hint : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ =
      (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)))
        + Real.log 4 * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 := by
    have h12 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ
        + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Ioi 0) := hA.add (integrableOn_flip h2)
    have h3 : IntegrableOn (fun τ => Real.log 4 * cosTransform g τ ^ 2) (Ioi 0) := h2.const_mul _
    simp_rw [hk]
    rw [integral_add h12 h3, integral_add hA (integrableOn_flip h2), integral_const_mul]
  unfold weilFormChi weilForm flipFormChi
  rw [hint, primeCombChi_eq]
  ring

/-- **The two sheets summed.** The `ℚ(i)` form is twice `ζ`'s form less the pole term, plus the flip form, `log 4` times
the mass and twice the swap comb: the flip kernel enters `ζ` with a minus sign (`RH.HornWick.Wick.weilForm_wick`) and the
`L(·, χ₋₄)` sheet with a plus sign. -/
theorem weilFormK_eq_sheets (x : ℝ) (g : ℝ → ℝ)
    (hA : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Ioi 0))
    (h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0)) :
    weilFormK x g = 2 * weilForm x g - 2 * poleMoment g ^ 2 + flipFormChi g
      + Real.log 4 * ((1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2) + 2 * swapComb x g := by
  unfold weilFormK
  rw [weilFormChi_eq_sheet x g hA h2]
  ring

/-- The flip form is nonnegative. -/
theorem flipFormChi_nonneg (g : ℝ → ℝ) : 0 ≤ flipFormChi g := by
  unfold flipFormChi
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ _ => ?_)
  exact mul_nonneg (sq_nonneg _) (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)

/-! ## The door: the `ℚ(i)` form covering its sheet correction -/

/-- **The sheet excess at level `x`**: on every pole-free window of level `x`, the `ℚ(i)` form is at least its sheet
correction, the flip form plus `log 4` times the mass plus twice the swap comb. On the proof path it is `PFLevel x`
(`pfLevel_iff_sheetExcess`), read through the `ℚ(i)` form. -/
def SheetExcess (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    flipFormChi g + Real.log 4 * ((1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2) + 2 * swapComb x g
      ≤ weilFormK x g

/-- The sheet identity on a window, with no integrability hypotheses: windows carry them (`RH.Bet.integrableOn_sq_arch`,
`RH.OddPrimeTwo.integrableOn_sq_one`). -/
theorem weilFormK_eq_sheets_of_window {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilFormK x g = 2 * weilForm x g - 2 * poleMoment g ^ 2 + flipFormChi g
      + Real.log 4 * ((1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2) + 2 * swapComb x g := by
  have h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0) := by
    simpa using RH.OddPrimeTwo.integrableOn_sq_one hg
  exact weilFormK_eq_sheets x g (RH.Bet.integrableOn_sq_arch hg) h2

/-- Photon-free positivity of `ζ` at level `x` is the sheet excess at level `x`: on a pole-free window the `ℚ(i)` form minus
its sheet correction is twice `ζ`'s form. -/
theorem pfLevel_iff_sheetExcess (x : ℝ) : RH.Thesis.Transfer.PFLevel x ↔ SheetExcess x := by
  constructor
  · intro h g hg hM
    have hW := h g hg hM
    rw [weilFormK_eq_sheets_of_window (x := x) hg, hM]
    nlinarith
  · intro h g hg hM
    have hE := h g hg hM
    rw [weilFormK_eq_sheets_of_window (x := x) hg, hM] at hE
    nlinarith

/-- **Door.** The sheet excess at every integer level `n ≥ 4` gives Mathlib's `RiemannHypothesis`, through
`pfLevel_iff_sheetExcess` and the sealed `RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four`. On the proof path
it is the live ladder read through the `ℚ(i)` form: the open input at each level is that the `L(·, χ₋₄)` sheet, the
sign-reversed flip term, the conductor and the swapped primes, covers what `ζ`'s sheet would lack. -/
theorem riemannHypothesis_of_sheetExcess (h : ∀ n : ℕ, 4 ≤ n → SheetExcess (n : ℝ)) : _root_.RiemannHypothesis :=
  RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn => (pfLevel_iff_sheetExcess n).2 (h n hn)

end RH.Connect.SheetIdentity
