/-
Intake (not built). The Dedekind ζ of ℚ(i) as a second route beside `widen_core`.
Source: De Clerck–Hartnoll–Yang, arXiv:2507.08788, §5.3 (105)–(111): ζ_{ℤ[i]} = ζ · L(·, χ₋₄).
Tom: "Dedekind ζ(ℚ(i)) route". Compile: `lake env lean intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean`.
Imports: Mathlib and the sealed `Def_RH_Thesis_WeilForm`, `Def_RH_LPMargin` (`archOdd`), `RH.Stitch.B2.autocorr_endpoint_zero`,
`RH.riemann_hypothesis_of_zeta_ne_zero`, and the vendored `Zeta23.digamma_conj`.

The Weil form of `L(s, χ₋₄)` in the normalisation of `RH.Thesis.weilForm`: no pole term, the archimedean kernel of the odd
character of conductor 4, `k_χ(τ) = Re ψ(¾ + iτ/2) + log 4 − log π`, and the twisted prime comb. The form of `ζ_{ℚ(i)}` is the
sum `weilForm + weilFormChi`. Its prime weights are `Λ(n)(1 + χ₋₄(n)) ≥ 0`: split primes doubled, inert odd powers removed.
-/
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_LPMargin
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Vendor.P2M.Theorems.Thm_Zeta23_digamma_conj

namespace RH.Plans.DedekindGaussian

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `χ₋₄` as a real function on `ℕ` (Mathlib's `ZMod.χ₄`). -/
noncomputable def chi4 (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

/-- `k_χ(τ) = Re ψ(¾ + iτ/2) + log 4 − log π`, the archimedean kernel of `L(s, χ₋₄)`: the repo's odd-sector kernel
`RH.LPMargin.archOdd` plus the conductor term `log 4`. -/
noncomputable def archKernelChi (τ : ℝ) : ℝ := RH.LPMargin.archOdd τ + Real.log 4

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

/-! ## The kernel difference `k_χ − k = π sech(πτ) + log 4` -/

/-- Digamma reflection `ψ(z) − ψ(1 − z) = −π cos(πz)/sin(πz)` off the integers: the logarithmic derivative of Mathlib's
`Gamma_mul_Gamma_one_sub`, the method of the sealed `digamma_one_quarter_sub_three_quarters` at a general point. -/
theorem digamma_sub_digamma_one_sub {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) :
    Complex.digamma z - Complex.digamma (1 - z)
      = -(Real.pi : ℂ) * (Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)) := by
  have hzN : ∀ m : ℕ, z ≠ -m := fun m h => hz (-(m : ℤ)) (by rw [h]; push_cast; ring)
  have h1zN : ∀ m : ℕ, 1 - z ≠ -m := fun m h => hz ((m : ℤ) + 1) (by push_cast; linear_combination -h)
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzN
  have hG1 : Complex.Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero h1zN
  have hdG : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma _ hzN
  have hdG1 : DifferentiableAt ℂ Complex.Gamma (1 - z) := Complex.differentiableAt_Gamma _ h1zN
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    apply hz k
    have := mul_left_cancel₀ hπ (hk.trans (mul_comm _ _))
    exact this
  have hdcomp : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (1 - w)) z :=
    DifferentiableAt.comp (g := Complex.Gamma) (f := fun w : ℂ => (1 : ℂ) - w) z hdG1 (by fun_prop)
  have hL : logDeriv (fun w : ℂ => Complex.Gamma w * Complex.Gamma (1 - w)) z
      = Complex.digamma z - Complex.digamma (1 - z) := by
    rw [logDeriv_mul z hG hG1 hdG hdcomp]
    have hc : logDeriv (fun w : ℂ => Complex.Gamma (1 - w)) z = -Complex.digamma (1 - z) := by
      have hstep := logDeriv_comp (f := Complex.Gamma) (g := fun w : ℂ => (1 : ℂ) - w) (x := z) hdG1 (by fun_prop)
      rw [show (fun w : ℂ => Complex.Gamma (1 - w)) = Complex.Gamma ∘ (fun w : ℂ => (1 : ℂ) - w) from rfl, hstep]
      have hd : deriv (fun w : ℂ => (1 : ℂ) - w) z = -1 := by
        simp
      rw [hd]
      show Complex.digamma (1 - z) * (-1) = -Complex.digamma (1 - z)
      ring
    rw [hc]
    show Complex.digamma z + -Complex.digamma (1 - z) = Complex.digamma z - Complex.digamma (1 - z)
    ring
  have hR : logDeriv (fun w : ℂ => (Real.pi : ℂ) / Complex.sin (Real.pi * w)) z
      = -(Real.pi : ℂ) * (Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)) := by
    have hds : HasDerivAt (fun w : ℂ => Complex.sin (Real.pi * w)) (Complex.cos (Real.pi * z) * Real.pi) z := by
      simpa using ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).csin
    rw [logDeriv_div z hπ hsin (by fun_prop) hds.differentiableAt]
    rw [logDeriv_apply, logDeriv_apply, hds.deriv]
    simp only [deriv_const', zero_div, zero_sub]
    field_simp
  have hfun : (fun w : ℂ => Complex.Gamma w * Complex.Gamma (1 - w))
      = (fun w : ℂ => (Real.pi : ℂ) / Complex.sin (Real.pi * w)) := funext Complex.Gamma_mul_Gamma_one_sub
  rw [← hL, hfun, hR]

/-- `Re cot(π/4 + iy) = 1 / cosh(2y)`. -/
theorem re_cot_quarter (y : ℝ) :
    (Complex.cos ((Real.pi / 4 : ℝ) + (y : ℂ) * Complex.I)
      / Complex.sin ((Real.pi / 4 : ℝ) + (y : ℂ) * Complex.I)).re = 1 / Real.cosh (2 * y) := by
  rw [Complex.cos_add_mul_I, Complex.sin_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.cos_pi_div_four, Real.sin_pi_div_four]
  set C := Real.cosh y
  set S := Real.sinh y
  set r := Real.sqrt 2 / 2
  have hr : r ≠ 0 := by positivity
  have hC : 0 < C := Real.cosh_pos y
  have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
  have hden : (r : ℂ) * C + (r : ℂ) * S * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    rcases this with h1 | h1
    · exact hr h1
    · exact hC.ne' h1
  have hpos : 0 < C ^ 2 + S ^ 2 := by positivity
  have hcosh2 : Real.cosh (2 * y) = C ^ 2 + S ^ 2 := by rw [Real.cosh_two_mul]
  have key : ((r : ℂ) * C - (r : ℂ) * S * Complex.I) / ((r : ℂ) * C + (r : ℂ) * S * Complex.I)
      = (1 - 2 * C * S * Complex.I) / ((C ^ 2 + S ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff hden (by exact_mod_cast hpos.ne')]
    push_cast
    have hCS' : (C : ℂ) ^ 2 - (S : ℂ) ^ 2 = 1 := by exact_mod_cast hCS
    linear_combination ((r : ℂ) * (C + S * Complex.I)) * hCS' + (2 * (r : ℂ) * C * S ^ 2) * Complex.I_sq
  rw [key, Complex.div_ofReal_re, hcosh2]
  simp

/-- `Re ψ(¾ + iτ/2) − Re ψ(¼ + iτ/2) = π / cosh(πτ)`. -/
theorem re_digamma_three_quarters_sub_one_quarter (τ : ℝ) :
    (Complex.digamma (3 / 4 + (τ : ℂ) / 2 * Complex.I)).re
      - (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re = Real.pi / Real.cosh (Real.pi * τ) := by
  set z : ℂ := 1 / 4 + (τ : ℂ) / 2 * Complex.I
  have hz : ∀ n : ℤ, z ≠ n := by
    intro n h
    have := congrArg Complex.re h
    simp [z] at this
    have h4 : (4 : ℝ) * n = 1 := by linarith [this]
    have : (4 : ℤ) * n = 1 := by exact_mod_cast h4
    omega
  have hrefl := digamma_sub_digamma_one_sub hz
  have hconj : 1 - z = (starRingEnd ℂ) (3 / 4 + (τ : ℂ) / 2 * Complex.I) := by
    simp only [z, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, Zeta23.digamma_conj] at hrefl
  have hre := congrArg Complex.re hrefl
  rw [Complex.sub_re, Complex.conj_re] at hre
  have harg : (Real.pi : ℂ) * z = ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * τ / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [z]; push_cast; ring
  rw [harg] at hre
  have hcot := re_cot_quarter (Real.pi * τ / 2)
  have hneg : (-(Real.pi : ℂ) * (Complex.cos (((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * τ / 2 : ℝ) : ℂ) * Complex.I)
      / Complex.sin (((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * τ / 2 : ℝ) : ℂ) * Complex.I))).re
      = -Real.pi * (1 / Real.cosh (2 * (Real.pi * τ / 2))) := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, hcot]; ring
  rw [hneg, show 2 * (Real.pi * τ / 2) = Real.pi * τ by ring] at hre
  have hgoal : Real.pi / Real.cosh (Real.pi * τ) = Real.pi * (1 / Real.cosh (Real.pi * τ)) := by ring
  rw [hgoal]
  linarith [hre]

/-- `k_χ − k = π sech(πτ) + log 4 > 0`: the kernel of `L(s, χ₋₄)` exceeds `ζ`'s at every frequency. -/
theorem archKernelChi_sub_archKernel (τ : ℝ) :
    archKernelChi τ - archKernel τ = Real.pi / Real.cosh (Real.pi * τ) + Real.log 4 := by
  unfold archKernelChi RH.LPMargin.archOdd archKernel
  have := re_digamma_three_quarters_sub_one_quarter τ
  linarith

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
#print axioms RH.Plans.DedekindGaussian.digamma_sub_digamma_one_sub
#print axioms RH.Plans.DedekindGaussian.re_cot_quarter
#print axioms RH.Plans.DedekindGaussian.re_digamma_three_quarters_sub_one_quarter
#print axioms RH.Plans.DedekindGaussian.archKernelChi_sub_archKernel
