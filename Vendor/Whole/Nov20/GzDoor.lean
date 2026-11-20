-- VENDORED from intake/raw/plans_2026-11-20/gz_door/GzDoor.lean@af0d118fb (whole file, sealed as it is; source sha256 bb85b035ec1d44e5112cedb63afb54558c8abadd0ae44000b6a36afe58530d51): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Nov15.OneSidedGeneral
import Vendor.Nov15.TailPrimitive
import Vendor.Nov15.RieszReader
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# GzDoor — Landau's one-sided door for the Guinand–Weil sum `Gz`

`Gz(x) = Σ_{n≤x} Λ(n)(x/n − 1) − x log x + (1 + γ)x` is the sum the alpo.ge tree's engine bounds
(`Formalism.StatementOC.Gz`, `Level.ChebyshevGrowthImpliesZeroFree` at the trivial character). Its Mellin transform is
`−ζ′/ζ(s)/(s(s−1)) − 1/(s−1)² + (1+γ)/(s−1)`, whose poles at `s = 1` cancel. A one-sided bound
`σ · Gz(x) ≤ C x^{1/2 + ε}` for one sign and every `ε > 0` gives the Riemann hypothesis (`riemannHypothesis_of_Gz_bound`),
through the Landau step of the one-sided route (`landau_core`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.GzDoor

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided
open scoped ArithmeticFunction

/-! ## Chebyshev's function and the integrand -/

/-- Chebyshev's `ψ(t) = Σ_{n≤t} Λ(n)`. -/
def cheb (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Λ n : ℝ)

theorem cheb_nonneg (t : ℝ) : 0 ≤ cheb t :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem cheb_le_sq {t : ℝ} (ht : 1 ≤ t) : cheb t ≤ t ^ 2 := by
  unfold cheb
  have h0 : (0 : ℝ) ≤ t := by linarith
  calc ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Λ n : ℝ) ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, t := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        have hnt : (n : ℝ) ≤ t := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hn).2) (Nat.floor_le h0)
        calc (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ n := (Real.log_le_sub_one_of_pos (by exact_mod_cast hn1)).trans (by linarith)
          _ ≤ t := hnt
    _ = (⌊t⌋₊ : ℝ) * t := by simp [Finset.sum_const, Nat.card_Icc]
    _ ≤ t * t := mul_le_mul_of_nonneg_right (Nat.floor_le h0) h0
    _ = t ^ 2 := by ring

theorem cheb_eq_re (t : ℝ) : cheb t = (psum vonM t).re := by
  simp [cheb, psum, vonM, Complex.re_sum]

theorem psum_vonM_eq (t : ℝ) : psum vonM t = (cheb t : ℂ) := by
  simp [cheb, psum, vonM]

theorem measurable_cheb : Measurable cheb := by
  have : cheb = fun t => (psum vonM t).re := funext cheb_eq_re
  rw [this]; exact Complex.measurable_re.comp (measurable_psum vonM)

/-- `(ψ(t) − t)/t²` for `t ≥ 1`, and `0` below. -/
def eG (t : ℝ) : ℝ := if 1 ≤ t then (cheb t - t) / t ^ 2 else 0

theorem abs_eG_le (t : ℝ) : |eG t| ≤ 1 := by
  unfold eG
  split_ifs with ht
  · have hp : 0 < t ^ 2 := by positivity
    rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]
    have := cheb_nonneg t; have := cheb_le_sq ht
    constructor <;> nlinarith
  · simp

theorem measurable_eG : Measurable eG := by
  unfold eG
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_cheb.sub measurable_id).div (measurable_id.pow_const 2)

theorem intervalIntegrable_eG (a b : ℝ) : IntervalIntegrable eG volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun measurable_eG.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using abs_eG_le t

/-- `x (∫₁^x (ψ(t) − t)/t² dt + 1 + γ)`, equal to `Gz x` for `x ≥ 1` (`Gz_eq_Gint`). -/
def Gint (x : ℝ) : ℝ := x * ((∫ t in (1 : ℝ)..x, eG t) + 1 + Real.eulerMascheroniConstant)

theorem continuous_Gint : Continuous Gint :=
  continuous_id.mul ((((intervalIntegral.continuous_primitive intervalIntegrable_eG 1)).add continuous_const).add
    continuous_const)

theorem abs_integral_eG_le {x : ℝ} (hx : 1 ≤ x) : |∫ t in (1 : ℝ)..x, eG t| ≤ x - 1 := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := x) (C := 1) (f := eG)
    (fun t _ => by simpa [Real.norm_eq_abs] using abs_eG_le t)
  simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)] using this

theorem abs_Gint_le {x : ℝ} (hx : 1 ≤ x) : |Gint x| ≤ 3 * x ^ 2 := by
  unfold Gint
  have hI := abs_integral_eG_le hx
  have hγ : Real.eulerMascheroniConstant ≤ 1 := Real.eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num)
  have hγ0 : 0 ≤ Real.eulerMascheroniConstant := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
    Real.one_half_lt_eulerMascheroniConstant.le
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
  have h2 : |1 + Real.eulerMascheroniConstant| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have : |(∫ t in (1 : ℝ)..x, eG t) + 1 + Real.eulerMascheroniConstant| ≤ x + 1 := by
    calc _ ≤ |∫ t in (1 : ℝ)..x, eG t| + |1 + Real.eulerMascheroniConstant| := by
          rw [add_assoc]; exact abs_add_le _ _
      _ ≤ x + 1 := by linarith
  nlinarith [abs_nonneg ((∫ t in (1 : ℝ)..x, eG t) + 1 + Real.eulerMascheroniConstant)]

/-! ## `Gz` and its integral form -/

/-- `Σ_{n≤x} Λ(n)(x/n − 1)`. -/
def Sz (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (x / n - 1)

/-- **The Guinand–Weil sum** `Gz(x) = Σ_{n≤x} Λ(n)(x/n − 1) − x log x + (1 + γ)x`. On the proof path it is the quantity
whose one-sided growth the door turns into zero-freeness. -/
def Gz (x : ℝ) : ℝ := Sz x - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x

theorem sum_Icc_zero_vonMangoldt (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (Λ k : ℝ) = ∑ k ∈ Finset.Icc 1 n, (Λ k : ℝ) := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, ← Finset.Icc_add_one_left_eq_Ioc]
  simp

/-- Abel summation: `Σ_{n≤x} Λ(n)(x/n − 1) = x ∫₁^x (eG(t) + 1/t) dt` for `x ≥ 1`. -/
theorem Sz_eq_integral {x : ℝ} (hx : 1 ≤ x) : Sz x = x * ∫ t in (1 : ℝ)..x, (eG t + t⁻¹) := by
  have hx0 : 0 < x := by linarith
  set f : ℝ → ℝ := fun t => x / t - 1 with hf
  have hderiv : ∀ t : ℝ, t ≠ 0 → HasDerivAt f (-(x / t ^ 2)) t := by
    intro t ht
    have h := ((hasDerivAt_inv ht).const_mul x).sub_const (1 : ℝ)
    have e : f = fun t => x * t⁻¹ - 1 := by funext t; simp [hf, div_eq_mul_inv]
    rw [e]; exact h.congr_deriv (by rw [div_eq_mul_inv]; ring)
  have hdiff : ∀ t ∈ Set.Icc 1 x, DifferentiableAt ℝ f t := fun t ht =>
    (hderiv t (by linarith [ht.1] : (0 : ℝ) < t).ne').differentiableAt
  have hdf : Set.EqOn (deriv f) (fun t => -(x / t ^ 2)) (Set.Icc 1 x) := fun t ht =>
    (hderiv t (by linarith [ht.1] : (0 : ℝ) < t).ne').deriv
  have hint : IntegrableOn (deriv f) (Set.Icc 1 x) := by
    refine IntegrableOn.congr_fun ?_ hdf.symm measurableSet_Icc
    refine ContinuousOn.integrableOn_Icc ?_
    refine (continuousOn_const.div (continuousOn_id.pow 2) fun t ht => ?_).neg
    have : (0 : ℝ) < t := by linarith [ht.1]
    exact pow_ne_zero 2 this.ne'
  have hab := sum_mul_eq_sub_sub_integral_mul (fun k => (Λ k : ℝ)) zero_le_one hx hdiff hint
  rw [Nat.floor_one] at hab
  have hfx : f x = 0 := by simp [hf, div_self hx0.ne']
  have h01 : ∑ k ∈ Finset.Icc 0 1, (Λ k : ℝ) = 0 := by
    simp [Finset.sum_Icc_succ_top, ArithmeticFunction.vonMangoldt_apply_one]
  rw [hfx, h01, zero_mul, mul_zero, sub_zero, zero_sub] at hab
  -- the left side is `Sz x`
  have hn1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hL : ∑ k ∈ Finset.Ioc 1 ⌊x⌋₊, f k * (Λ k : ℝ) = Sz x := by
    unfold Sz
    rw [Finset.Icc_eq_cons_Ioc hn1, Finset.sum_cons, ArithmeticFunction.vonMangoldt_apply_one]
    simp only [Nat.cast_one, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k _ => by simp [hf]; ring
  rw [← hL, hab, intervalIntegral.integral_of_le hx, ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  have ht1 : 1 ≤ t := ht.1.le
  have ht0 : 0 < t := by linarith
  rw [hdf ⟨ht1, ht.2⟩, sum_Icc_zero_vonMangoldt]
  simp only [eG, if_pos ht1]
  change -(-(x / t ^ 2) * cheb t) = x * ((cheb t - t) / t ^ 2 + t⁻¹)
  field_simp
  ring

/-- `Gz x = x (∫₁^x (ψ(t) − t)/t² dt + 1 + γ)` for `x ≥ 1`. -/
theorem Gz_eq_Gint {x : ℝ} (hx : 1 ≤ x) : Gz x = Gint x := by
  have hx0 : 0 < x := by linarith
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 x := by
    refine intervalIntegral.intervalIntegrable_inv (fun t ht => ?_) continuousOn_id
    have : (1 : ℝ) ≤ t := by
      rcases Set.mem_uIcc.1 ht with h | h
      · exact h.1
      · linarith [h.1, h.2]
    exact (by linarith : (0 : ℝ) < t).ne'
  unfold Gz Gint
  rw [Sz_eq_integral hx, intervalIntegral.integral_add (intervalIntegrable_eG 1 x) hinv,
    integral_inv_of_pos zero_lt_one hx0, div_one]
  ring

/-! ## The Mellin relation -/

/-- The reader `Gz(x) x^{−1/2}`, through its integral form. -/
def rG (x : ℝ) : ℝ := Gint x * x ^ (-(1 / 2 : ℝ))

theorem cpow_Gint {s : ℂ} {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (-s - 1 / 2) * ((rG x : ℝ) : ℂ)
      = (x : ℂ) ^ (-s) * (((∫ t in (1 : ℝ)..x, eG t) : ℝ) : ℂ)
        + ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  unfold rG Gint
  generalize (∫ t in (1 : ℝ)..x, eG t) = I
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hx.le]
  push_cast
  have h1 : (x : ℂ) ^ (-s - 1 / 2) * (x : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ)) = (x : ℂ) ^ (-s) := by
    calc (x : ℂ) ^ (-s - 1 / 2) * (x : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ))
        = (x : ℂ) ^ (-s - 1 / 2) * (x : ℂ) ^ (-(1 / 2 : ℂ)) * (x : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]; ring
      _ = (x : ℂ) ^ ((-s - 1 / 2) + -(1 / 2 : ℂ) + 1) := by rw [Complex.cpow_add _ _ hx', Complex.cpow_add _ _ hx']
      _ = (x : ℂ) ^ (-s) := by congr 1; ring
  linear_combination ((I : ℂ) + 1 + (Real.eulerMascheroniConstant : ℂ)) * h1

theorem integral_Ioi_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow]
  have : -s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  field_simp
  ring

theorem integrableOn_cpow_neg {s : ℂ} (hs : 1 < s.re) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
  integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos

theorem norm_cpow_of_pos {t : ℝ} (ht : 0 < t) (w : ℂ) : ‖(t : ℂ) ^ w‖ = t ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht w

theorem integrableOn_of_bound {f : ℝ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 1))) {a : ℝ}
    (ha : a < -1) (hb : ∀ t : ℝ, 1 < t → ‖f t‖ ≤ t ^ a) : IntegrableOn f (Ioi 1) :=
  Integrable.mono' (integrableOn_Ioi_rpow_of_lt ha one_pos) hf (ae_restrict_of_forall_mem measurableSet_Ioi hb)

/-- `∫₁^∞ t^{−(s−1)} eG(t) dt = L(Λ, s)/s − 1/(s − 1)` for `Re s > 2`. -/
theorem integral_eG {s : ℂ} (hs : 2 < s.re) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s - 1)) * ((eG t : ℝ) : ℂ) = LSeries vonM s / s - 1 / (s - 1) := by
  have h1 : 1 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  have hpt : ∀ t : ℝ, 1 < t → (t : ℂ) ^ (-(s - 1)) * ((eG t : ℝ) : ℂ)
      = psum vonM t * (t : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-s) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
    have e1 : (t : ℂ) ^ (-(s - 1)) = (t : ℂ) ^ (-s) * t := by
      rw [show -(s - 1) = -s + 1 by ring, Complex.cpow_add _ _ ht', Complex.cpow_one]
    have e2 : (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) * (t : ℂ)⁻¹ := by
      rw [show -(s + 1) = -s + (-1) by ring, Complex.cpow_add _ _ ht', Complex.cpow_neg_one]
    rw [e1, e2, psum_vonM_eq]
    simp only [eG, if_pos ht.le]
    push_cast
    field_simp
  have hA : IntegrableOn (fun t : ℝ => psum vonM t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    refine integrableOn_of_bound (((measurable_psum vonM).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable) (a := 1 - s.re) (by linarith) ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    rw [norm_mul, norm_cpow_of_pos ht0, psum_vonM_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cheb_nonneg t)]
    have hc := cheb_le_sq ht.le
    have hp : 0 < t ^ (-(s + 1)).re := Real.rpow_pos_of_pos ht0 _
    calc cheb t * t ^ (-(s + 1)).re ≤ t ^ 2 * t ^ (-(s + 1)).re := mul_le_mul_of_nonneg_right hc hp.le
      _ = t ^ (1 - s.re) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub hA (integrableOn_cpow_neg h1),
    integral_Ioi_cpow_neg h1]
  have hO : psum vonM =O[atTop] fun x : ℝ => x ^ (2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [psum_vonM_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cheb_nonneg x), one_mul,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_two]
    exact cheb_le_sq hx
  have hL := LSeries_eq_mellinCont vonM (by norm_num : (0 : ℝ) ≤ 2) hO (by linarith : (2 : ℝ) < s.re)
    (LSeriesSummable_vonM h1)
  rw [hL]
  unfold mellinCont
  field_simp

/-- The transform of the reader: `L(Λ, s)/(s(s−1)) − 1/(s−1)² + (1+γ)/(s−1)` for `Re s > 2`. -/
theorem tailMellin_rG {s : ℂ} (hs : 2 < s.re) :
    tailMellin rG s = (s - 1)⁻¹ * (LSeries vonM s / s - 1 / (s - 1))
      + ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) / (s - 1) := by
  have h1 : 1 < s.re := by linarith
  have hP : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s) * (((∫ t in (1 : ℝ)..x, eG t) : ℝ) : ℂ)) (Ioi 1) := by
    refine integrableOn_of_bound (((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
      (intervalIntegral.continuous_primitive intervalIntegrable_eG 1).measurable)).aestronglyMeasurable)
      (a := 1 - s.re) (by linarith) ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith
    rw [norm_mul, norm_cpow_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
    have hI := abs_integral_eG_le hx.le
    have hp : 0 < x ^ (-s).re := Real.rpow_pos_of_pos hx0 _
    calc x ^ (-s).re * |∫ t in (1 : ℝ)..x, eG t| ≤ x ^ (-s).re * x :=
          mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ = x ^ (1 - s.re) := by
          rw [mul_comm, ← Real.rpow_one_add' hx0.le (by simp only [Complex.neg_re]; linarith)]
          simp only [Complex.neg_re]; ring_nf
  have hC : IntegrableOn (fun x : ℝ => ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s)) (Ioi 1) :=
    (integrableOn_cpow_neg h1).const_mul _
  unfold tailMellin
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => cpow_Gint (lt_trans one_pos hx)),
    integral_add hP hC, integral_const_mul, integral_Ioi_cpow_neg h1]
  have htp := tail_primitive_vendored eG measurable_eG 0 le_rfl
    (fun t _ => by rw [Real.rpow_zero]; exact abs_eG_le t) (s - 1) (by simp; linarith)
  rw [show -(s - 1 + 1) = -s by ring] at htp
  rw [htp, integral_eG hs]
  ring

/-! ## The entire right side -/

theorem deriv_zetaReg_one : deriv zetaReg 1 = (Real.eulerMascheroniConstant : ℂ) := by
  have hd : HasDerivAt zetaReg (deriv zetaReg 1) 1 := (differentiable_zetaReg 1).hasDerivAt
  have heq : slope zetaReg 1 =ᶠ[𝓝[≠] 1] fun s => riemannZeta s - 1 / (s - 1) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s - 1 ≠ 0 := sub_ne_zero.2 hs
    rw [slope_def_field, zetaReg_of_ne hs, show zetaReg 1 = 1 by simp [zetaReg]]
    field_simp
  exact tendsto_nhds_unique (hd.tendsto_slope.congr' heq) tendsto_riemannZeta_sub_one_div

theorem zetaSing_of_ne {s : ℂ} (hs : s ≠ 1) : zetaSing s = riemannZeta s - 1 / (s - 1) := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.2 hs
  unfold zetaSing
  rw [dslope_of_ne _ hs, slope_def_field, zetaReg_of_ne hs, show zetaReg 1 = 1 by simp [zetaReg]]
  field_simp

/-- `R₀(s) = −zetaReg′(s) + ((1+γ)s − 1) zetaReg(s)`, which vanishes at `s = 1`. -/
def R0 (s : ℂ) : ℂ := -deriv zetaReg s + (((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * s - 1) * zetaReg s

theorem R0_one : R0 1 = 0 := by
  simp only [R0, deriv_zetaReg_one, show zetaReg 1 = 1 by simp [zetaReg]]
  push_cast; ring

theorem differentiable_R0 : Differentiable ℂ R0 := by
  have hdz : Differentiable ℂ (deriv zetaReg) := (differentiable_zetaReg.contDiff (n := 2)).differentiable_deriv_two
  exact hdz.neg.add (((differentiable_const _).mul differentiable_id).sub (differentiable_const _) |>.mul
    differentiable_zetaReg)

/-- `R₀(s)/(s − 1)`, extended across `s = 1`. -/
def Rg : ℂ → ℂ := dslope R0 1

theorem differentiable_Rg : Differentiable ℂ Rg :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2 differentiable_R0.differentiableOn)

/-- **The relation**: `s · zetaReg(s) · (transform of the reader) = Rg(s)` for `Re s > 2`. -/
theorem rel_rG {s : ℂ} (hs : 2 < s.re) : s * zetaReg s * tailMellin rG s = Rg s := by
  have h1 : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  have hs0 : s ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  rw [tailMellin_rG hs]
  unfold Rg
  rw [dslope_of_ne _ hs1, slope_def_field, R0_one, sub_zero]
  unfold R0
  rw [deriv_zetaReg h1, zetaSing_of_ne hs1, LSeries_one_eq_riemannZeta h1, zetaReg_of_ne hs1]
  field_simp
  ring

/-! ## The door -/

theorem integrableOn_of_bound' {f : ℝ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 1))) {a K : ℝ}
    (ha : a < -1) (hb : ∀ t : ℝ, 1 < t → ‖f t‖ ≤ K * t ^ a) : IntegrableOn f (Ioi 1) :=
  Integrable.mono' ((integrableOn_Ioi_rpow_of_lt ha one_pos).const_mul K) hf
    (ae_restrict_of_forall_mem measurableSet_Ioi hb)

theorem abs_rG_le {x : ℝ} (hx : 1 ≤ x) : |rG x| ≤ 3 * x ^ (3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  unfold rG
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  calc |Gint x| * x ^ (-(1 / 2 : ℝ)) ≤ 3 * x ^ 2 * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_Gint_le hx) (Real.rpow_pos_of_pos hx0 _).le
    _ = 3 * x ^ (3 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num

/-- **Door: a one-sided bound on the Guinand–Weil sum `Gz` gives the Riemann hypothesis.** If for one sign `σ` and every
`ε > 0` there are `C, X₀` with `σ · Gz(x) ≤ C · x^{1/2 + ε}` for all `x ≥ X₀`, then RH. On the proof path it is the
one-sided input of the alpo.ge tree's engine at the trivial character (`Gz(y) ≤ y^θ` for every `θ > ½`) read as a door
of ours, through Landau's step (`landau_core`). -/
theorem riemannHypothesis_of_Gz_bound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * Gz x ≤ C * x ^ (1 / 2 + ε)) :
    _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => ?_)
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  set ε : ℝ := (s.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C, X0, hC⟩ := hbound ε hε
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := 3 * X1 ^ (3 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hone : ∀ x : ℝ, 1 < x → σ * rG x ≤ max C K * x ^ ε := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
    rcases le_or_gt X0 x with hX | hX
    · have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc σ * rG x = (σ * Gz x) * x ^ (-(1 / 2 : ℝ)) := by rw [Gz_eq_Gint hx.le]; unfold rG; ring
        _ ≤ (C * x ^ (1 / 2 + ε)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (hC x hX) hp.le
        _ = C * x ^ ε := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc σ * rG x ≤ |σ * rG x| := le_abs_self _
        _ = |rG x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ 3 * x ^ (3 / 2 : ℝ) := abs_rG_le hx.le
        _ ≤ K := by rw [hK]; gcongr
        _ ≤ K * x ^ ε := le_mul_of_one_le_right hK0 hxε
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hcont : ContinuousOn rG (Ioi 1) := continuous_Gint.continuousOn.mul fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
  have hloc : LocallyIntegrableOn rG (Ioi 1) := hcont.locallyIntegrableOn measurableSet_Ioi
  have hinit : IntegrableOn (tailFun rG ((3 : ℝ) : ℂ)) (Ioi 1) := by
    refine integrableOn_of_bound' (a := -2) (K := 3) ?_ (by norm_num) ?_
    · exact ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
        (continuous_Gint.measurable.mul (measurable_id.pow_const _)))).aestronglyMeasurable
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith
      simp only [tailFun]
      rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      have hr := abs_rG_le ht.le
      have hp : 0 < t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
      calc t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * |rG t| ≤ t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * (3 * t ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr hp.le
        _ = 3 * t ^ (-2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; norm_num
  obtain ⟨T, hTd, hTrel⟩ := landau_core_vendored rG (fun z => z) Rg differentiable_id differentiable_Rg
    (fun t ht => Complex.ofReal_ne_zero.2 (by linarith : (0 : ℝ) < t).ne') hloc 3 hinit
    (fun z hz => rel_rG (by linarith)) σ ε (max C K) hε hone
  set b : ℂ := ((1 / 2 + ε : ℝ) : ℂ) with hb
  have hUo : IsOpen {z : ℂ | 1 / 2 + ε < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ {z : ℂ | 1 / 2 + ε < z.re} := by show 1 / 2 + ε < s.re; rw [hεdef]; linarith
  have hbne : ∀ z : ℂ, 1 / 2 + ε < z.re → z - b ≠ 0 := by
    intro z hz h0
    have := congrArg Complex.re h0
    rw [hb] at this
    simp at this
    linarith
  set c : ℂ := ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) with hc
  set q : ℂ → ℂ := fun z => (z - 1) * ((z - b) * z * T z - ((max C K : ℝ) : ℂ) * z) / ((σ : ℂ) * (z - b)) + (c * z - 1)
    with hq
  have hTc : ContinuousAt T s := (hTd.differentiableAt (hUo.mem_nhds hsU)).continuousAt
  have hden : (σ : ℂ) * (s - b) ≠ 0 := mul_ne_zero hσ0 (hbne s hsU)
  have hqc : ContinuousAt q s := by
    refine ContinuousAt.add (ContinuousAt.div ?_ ?_ hden) ?_
    · exact (continuousAt_id.sub continuousAt_const).mul
        ((((continuousAt_id.sub continuousAt_const).mul continuousAt_id).mul hTc).sub
          (continuousAt_const.mul continuousAt_id))
    · exact continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
    · exact (continuousAt_const.mul continuousAt_id).sub continuousAt_const
  have hne1 : ∀ᶠ z in 𝓝 s, z ≠ 1 := isOpen_ne.mem_nhds hs1
  have hode : ∀ᶠ z in 𝓝 s, deriv zetaReg z = q z * zetaReg z := by
    filter_upwards [hUo.mem_nhds hsU, hne1] with z hz hz1
    have he := hTrel z hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    have hdz : (σ : ℂ) * (z - b) ≠ 0 := mul_ne_zero hσ0 (hbne z hz)
    have hzb : z - b ≠ 0 := hbne z hz
    simp only [Rg] at he
    rw [dslope_of_ne _ hz1, slope_def_field, R0_one, sub_zero] at he
    simp only [R0] at he
    rw [← hc] at he
    simp only [hq]
    field_simp at he ⊢
    linear_combination -he
  intro hzero
  have hz0 : zetaReg s = 0 := by rw [zetaReg_of_ne hs1, hzero, mul_zero]
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul (differentiable_zetaReg.analyticAt s) hqc hode hz0
  have hall : Set.EqOn zetaReg 0 (Set.univ : Set ℂ) :=
    (differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s) hloc0
  exact zetaReg_ne_zero_of_one_le_re (s := 2) (by norm_num) (hall (Set.mem_univ 2))

end RH.GzDoor
