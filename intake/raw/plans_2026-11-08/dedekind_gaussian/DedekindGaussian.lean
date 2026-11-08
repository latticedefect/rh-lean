/-
Intake (not built). The Dedekind ζ of ℚ(i) as a second route beside `widen_core`.
Source: De Clerck–Hartnoll–Yang, arXiv:2507.08788, §5.3 (105)–(111): ζ_{ℤ[i]} = ζ · L(·, χ₋₄).
Tom: "Dedekind ζ(ℚ(i)) route". Compile: `lake env lean intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean`.
Imports: Mathlib and the sealed `Def_RH_Thesis_WeilForm`, `RH.Stitch.B2.autocorr_endpoint_zero`,
`RH.riemann_hypothesis_of_zeta_ne_zero`.

The Weil form of `L(s, χ₋₄)` in the normalisation of `RH.Thesis.weilForm`: no pole term, the archimedean kernel of the odd
character of conductor 4, `k_χ(τ) = Re ψ(¾ + iτ/2) + log 4 − log π`, and the twisted prime comb. The form of `ζ_{ℚ(i)}` is the
sum `weilForm + weilFormChi`. Its prime weights are `Λ(n)(1 + χ₋₄(n)) ≥ 0`: split primes doubled, inert odd powers removed.
-/
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

namespace RH.Plans.DedekindGaussian

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `χ₋₄` as a real function on `ℕ` (Mathlib's `ZMod.χ₄`). -/
noncomputable def chi4 (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

/-- `k_χ(τ) = Re ψ(¾ + iτ/2) + log 4 − log π`, the archimedean kernel of `L(s, χ₋₄)`. -/
noncomputable def archKernelChi (τ : ℝ) : ℝ :=
  (Complex.digamma (3 / 4 + (τ : ℂ) / 2 * Complex.I)).re + Real.log 4 - Real.log Real.pi

/-- The twisted prime comb `Σ_{n≤x} Λ(n) χ₋₄(n) n^{−1/2} A_g(log n)`. -/
noncomputable def primeCombChi (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * chi4 n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- The Weil form of `L(s, χ₋₄)` at level `x` (no pole term). -/
noncomputable def weilFormChi (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ) - 2 * primeCombChi x g

/-- The Weil form of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` at level `x`. -/
noncomputable def weilFormK (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g + weilFormChi x g

/-- Photon-free positivity of the `ℚ(i)` form at one level. -/
def PFLevelK (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilFormK x g

/-! ## The prime weights -/

theorem chi4_cases (n : ℕ) : chi4 n = 0 ∨ chi4 n = 1 ∨ chi4 n = -1 := by
  unfold chi4
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

theorem chi4_two : chi4 2 = 0 := by
  unfold chi4; rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num

theorem chi4_three : chi4 3 = -1 := by
  unfold chi4; rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num

/-- The `ℚ(i)` prime weights are nonnegative: `Λ(n)(1 + χ₋₄(n)) ∈ {0, Λ(n), 2Λ(n)}`. -/
theorem weightK_nonneg (n : ℕ) : 0 ≤ Λ n * (1 + chi4 n) := by
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  rcases chi4_cases n with h | h | h <;> rw [h] <;> nlinarith

/-- The `ℚ(i)` comb is the `ζ` comb plus the twisted comb, with weights `Λ(n)(1 + χ₋₄(n))`. -/
theorem primeComb_add_primeCombChi (x : ℝ) (g : ℝ → ℝ) :
    primeComb x g + primeCombChi x g
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (1 + chi4 n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by
  unfold primeComb primeCombChi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-! ## Level 3: the twisted comb reads nothing -/

/-- On a level-3 window the twisted comb vanishes: `Λ(1) = 0`, `χ₋₄(2) = 0` (2 ramifies), and `A_g(log 3) = 0` at the
support edge (sealed `RH.Stitch.B2.autocorr_endpoint_zero`). -/
theorem primeCombChi_three (g : ℝ → ℝ) (hg : IsWindow 3 g) : primeCombChi 3 g = 0 := by
  unfold primeCombChi
  have h3 : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [h3, show Finset.Icc 1 3 = {1, 2, 3} by rfl]
  have hedge : autocorr g (Real.log ((3 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 3) (by norm_num) hg
    simpa using this
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hedge, chi4_two]
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- At level 3 the `ℚ(i)` form is `ζ`'s form plus the archimedean term of `L(s, χ₋₄)` alone. -/
theorem weilFormK_three (g : ℝ → ℝ) (hg : IsWindow 3 g) :
    weilFormK 3 g = weilForm 3 g + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ) := by
  unfold weilFormK weilFormChi
  rw [primeCombChi_three g hg]
  ring

/-! ## The door into RH -/

/-- `χ₋₄` as a complex Dirichlet character mod 4. -/
noncomputable def chiC : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Every zero of `ζ` is a zero of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)`: a zero-free `ζ_{ℚ(i)}` on `Re s > ½` gives Mathlib's RH
(through the sealed `RH.riemann_hypothesis_of_zeta_ne_zero`). -/
theorem riemannHypothesis_of_dedekindGaussian_ne_zero
    (h : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s * DirichletCharacter.LFunction chiC s ≠ 0) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero fun s hs => left_ne_zero_of_mul (h s hs)

/-- The hypothesis is not vacuous at the pole: `L(1, χ₋₄) ≠ 0` (Mathlib's nonvanishing at `s = 1`). -/
theorem LFunction_chiC_one_ne_zero : DirichletCharacter.LFunction chiC 1 ≠ 0 := by
  apply DirichletCharacter.LFunction_apply_one_ne_zero
  intro h
  have := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  simp [chiC, MulChar.ringHomComp_apply] at this
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at this
  norm_num at this

end RH.Plans.DedekindGaussian

#print axioms RH.Plans.DedekindGaussian.weightK_nonneg
#print axioms RH.Plans.DedekindGaussian.primeComb_add_primeCombChi
#print axioms RH.Plans.DedekindGaussian.primeCombChi_three
#print axioms RH.Plans.DedekindGaussian.weilFormK_three
#print axioms RH.Plans.DedekindGaussian.riemannHypothesis_of_dedekindGaussian_ne_zero
#print axioms RH.Plans.DedekindGaussian.LFunction_chiC_one_ne_zero
