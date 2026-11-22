import RH_StoppedHole
import RH_TwistedPsi

/-!
# Deep RH for almost every `x`

Deep RH for `χ` is `ψ₀(χ, x) = o(√x log x)` (`RH.ExplicitPull.PsiLittleO`). Under GRH for a primitive `χ` this file proves
it outside a set of finite logarithmic measure: for every `ε > 0` the `x > 1` with `|ψ₀(χ, x)| > ε √x log x` have
`∫ dx/x < ∞` (`deepRH_almost_every`).

The route is Cramér's mean square.
- `expSum_sq_le`: for a finite exponential sum `S(v) = Σ c_j e^{iγ_j v}`, `∫_a^{a+L} |S|² ≤ e^L Σ_{j,k} |c_j||c_k| 2/(1 + (γ_j − γ_k)²)`,
  through the kernel `e^{−|v − a|}`, whose Fourier transform `2/(1 + d²)` is positive.
- `inner_le`: the zeros near a height `t`, weighted by `2/(1 + (γ − t)²)`, number `O(log(q(|t| + 2)))`, from the outside
  tree's unit-window zero counts (`zeroCount_holds`).
- `zsumR_log_recip_sq_le`: under GRH, `Σ_ρ log(q(|γ| + 2))/|ρ|²` is bounded uniformly in the height.
- `pair_le`: so the pair sum `Σ_{ρ,ρ'} (m_ρ/|ρ|)(m_ρ'/|ρ'|) 2/(1 + (γ − γ')²)` is bounded uniformly in the height.
- `block_sq_le`: under GRH, `∫_X^{2X} |ψ₀(χ, u)|²/u² du` is bounded for large `X`, from the outside tree's explicit formula at
  height `X`.
- Chebyshev on each dyadic block and the sum over the blocks give `deepRH_almost_every`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlmostDeep

open Filter Topology MeasureTheory GlobalTheory.Mem.An
open Formalism.MainNotions.GlobalTheoryTheory (psi0)

/-! ## A finite exponential sum in mean square -/

section ExpSum

open Set Complex

/-- The right half of the kernel `e^{-|v - a|}` against `e^{idv}`: `∫_{v > a} e^{a - v} e^{idv} dv = e^{ida}/(1 - id)`. -/
theorem expSum_kernel_Ioi (a d : ℝ) :
    IntegrableOn (fun v : ℝ => ((Real.exp (a - v) : ℝ) : ℂ) * cexp (((d * v : ℝ) : ℂ) * I)) (Ioi a) ∧
    ∫ v in Ioi a, ((Real.exp (a - v) : ℝ) : ℂ) * cexp (((d * v : ℝ) : ℂ) * I) =
      cexp (((d * a : ℝ) : ℂ) * I) / (1 - d * I) := by
  have hfun : (fun v : ℝ => ((Real.exp (a - v) : ℝ) : ℂ) * cexp (((d * v : ℝ) : ℂ) * I)) =
      fun v : ℝ => cexp (a : ℂ) * cexp ((-1 + d * I) * (v : ℂ)) := by
    funext v
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : ((-1 + d * I : ℂ)).re < 0 := by simp
  have hne : (1 - d * I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [hfun]
  refine ⟨(integrableOn_exp_mul_complex_Ioi hre a).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre a]
  have hne' : (-1 + d * I : ℂ) ≠ 0 := by
    intro h; apply hne; linear_combination -h
  have hexp : cexp (a : ℂ) * cexp ((-1 + d * I) * a) = cexp (((d * a : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_div_assoc', mul_neg, hexp, div_eq_div_iff hne' hne]
  ring

/-- The left half of the kernel `e^{-|v - a|}` against `e^{idv}`: `∫_{v ≤ a} e^{v - a} e^{idv} dv = e^{ida}/(1 + id)`. -/
theorem expSum_kernel_Iic (a d : ℝ) :
    IntegrableOn (fun v : ℝ => ((Real.exp (v - a) : ℝ) : ℂ) * cexp (((d * v : ℝ) : ℂ) * I)) (Iic a) ∧
    ∫ v in Iic a, ((Real.exp (v - a) : ℝ) : ℂ) * cexp (((d * v : ℝ) : ℂ) * I) =
      cexp (((d * a : ℝ) : ℂ) * I) / (1 + d * I) := by
  have hfun : (fun v : ℝ => ((Real.exp (v - a) : ℝ) : ℂ) * cexp (((d * v : ℝ) : ℂ) * I)) =
      fun v : ℝ => cexp (-(a : ℂ)) * cexp ((1 + d * I) * (v : ℂ)) := by
    funext v
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : 0 < ((1 + d * I : ℂ)).re := by simp
  have hne : (1 + d * I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [hfun]
  refine ⟨(integrableOn_exp_mul_complex_Iic hre a).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_complex_Iic hre a]
  field_simp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The two halves together: `E/(1 - id) + E/(1 + id) = E · 2/(1 + d²)`. -/
theorem expSum_kernel_add (d : ℝ) (E : ℂ) :
    E / (1 - d * I) + E / (1 + d * I) = E * (((2 / (1 + d ^ 2) : ℝ)) : ℂ) := by
  have h1 : (1 - d * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : (1 + d * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h3 : (1 + (d : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + d ^ 2 : ℝ) ≠ 0)
  push_cast
  rw [div_add_div _ _ h1 h2, mul_div_assoc', div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring_nf
  rw [I_sq]
  ring

/-- `|S(v)|² = Σ_{j,k} c_j conj(c_k) e^{i(γ_j − γ_k)v}`. -/
theorem expSum_sq_eq {ι : Type*} (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) (v : ℝ) :
    (((‖∑ j ∈ s, c j * Complex.exp (((γ j * v : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ j ∈ s, ∑ k ∈ s, c j * (starRingEnd ℂ) (c k) * cexp ((((γ j - γ k) * v : ℝ) : ℂ) * I) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **The mean square of a finite exponential sum**: for `S(v) = Σ_{j ∈ s} c_j e^{iγ_j v}` and `L ≥ 0`,
`∫_a^{a+L} |S(v)|² dv ≤ e^L Σ_{j,k} |c_j| |c_k| · 2/(1 + (γ_j − γ_k)²)`. On the deep RH route: the zeros' clocks in mean
square, with the off-diagonal pairs damped by `1/(1 + (γ − γ')²)`. -/
theorem expSum_sq_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) (a L : ℝ) (hL : 0 ≤ L) :
    ∫ v in a..(a + L), ‖∑ j ∈ s, c j * Complex.exp (((γ j * v : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp L * ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ * (2 / (1 + (γ j - γ k) ^ 2)) := by
  set f : ℝ → ℝ := fun v => ‖∑ j ∈ s, c j * Complex.exp (((γ j * v : ℝ) : ℂ) * Complex.I)‖ ^ 2 with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hf0 : ∀ v, 0 ≤ f v := fun v => by positivity
  set A : ι → ι → ℂ := fun j k => c j * (starRingEnd ℂ) (c k) with hA
  -- the right half
  set G1 : ℝ → ℝ := fun v => Real.exp (a - v) * f v with hG1
  have hG1c : ∀ v, ((G1 v : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s, A j k *
      (((Real.exp (a - v) : ℝ) : ℂ) * cexp ((((γ j - γ k) * v : ℝ) : ℂ) * I)) := by
    intro v
    rw [show ((G1 v : ℝ) : ℂ) = ((Real.exp (a - v) : ℝ) : ℂ) * ((f v : ℝ) : ℂ) from Complex.ofReal_mul _ _,
      show ((f v : ℝ) : ℂ) = _ from expSum_sq_eq s c γ v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hA]
    ring
  have hG1int_c : IntegrableOn (fun v => ((G1 v : ℝ) : ℂ)) (Ioi a) := by
    simp only [hG1c]
    refine integrable_finsetSum s fun j _ => integrable_finsetSum s fun k _ => ?_
    exact (expSum_kernel_Ioi a (γ j - γ k)).1.const_mul _
  have hG1int : IntegrableOn G1 (Ioi a) := by
    have h := hG1int_c.re
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
    exact h
  have hX1 : ((∫ v in Ioi a, G1 v : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s, A j k *
      (cexp ((((γ j - γ k) * a : ℝ) : ℂ) * I) / (1 - ((γ j - γ k : ℝ) : ℂ) * I)) := by
    rw [← integral_complex_ofReal]
    simp only [hG1c]
    rw [integral_finsetSum s fun j _ => integrable_finsetSum s fun k _ =>
      (expSum_kernel_Ioi a (γ j - γ k)).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum s fun k _ => (expSum_kernel_Ioi a (γ j - γ k)).1.const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (expSum_kernel_Ioi a (γ j - γ k)).2]
  -- the left half
  set G2 : ℝ → ℝ := fun v => Real.exp (v - a) * f v with hG2
  have hG2c : ∀ v, ((G2 v : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s, A j k *
      (((Real.exp (v - a) : ℝ) : ℂ) * cexp ((((γ j - γ k) * v : ℝ) : ℂ) * I)) := by
    intro v
    rw [show ((G2 v : ℝ) : ℂ) = ((Real.exp (v - a) : ℝ) : ℂ) * ((f v : ℝ) : ℂ) from Complex.ofReal_mul _ _,
      show ((f v : ℝ) : ℂ) = _ from expSum_sq_eq s c γ v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hA]
    ring
  have hX2 : ((∫ v in Iic a, G2 v : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s, A j k *
      (cexp ((((γ j - γ k) * a : ℝ) : ℂ) * I) / (1 + ((γ j - γ k : ℝ) : ℂ) * I)) := by
    rw [← integral_complex_ofReal]
    simp only [hG2c]
    rw [integral_finsetSum s fun j _ => integrable_finsetSum s fun k _ =>
      (expSum_kernel_Iic a (γ j - γ k)).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum s fun k _ => (expSum_kernel_Iic a (γ j - γ k)).1.const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (expSum_kernel_Iic a (γ j - γ k)).2]
  have hX2nn : 0 ≤ ∫ v in Iic a, G2 v :=
    setIntegral_nonneg measurableSet_Iic fun v _ => mul_nonneg (Real.exp_pos _).le (hf0 v)
  -- the whole line
  have hsum : (((∫ v in Ioi a, G1 v) + ∫ v in Iic a, G2 v : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s, A j k *
      (cexp ((((γ j - γ k) * a : ℝ) : ℂ) * I) * (((2 / (1 + (γ j - γ k) ^ 2) : ℝ)) : ℂ)) := by
    rw [Complex.ofReal_add, hX1, hX2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add, expSum_kernel_add]
  have hbound : (∫ v in Ioi a, G1 v) + (∫ v in Iic a, G2 v) ≤
      ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ * (2 / (1 + (γ j - γ k) ^ 2)) := by
    calc (∫ v in Ioi a, G1 v) + (∫ v in Iic a, G2 v)
        ≤ ‖((((∫ v in Ioi a, G1 v) + ∫ v in Iic a, G2 v : ℝ)) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      _ = ‖∑ j ∈ s, ∑ k ∈ s, A j k *
            (cexp ((((γ j - γ k) * a : ℝ) : ℂ) * I) * (((2 / (1 + (γ j - γ k) ^ 2) : ℝ)) : ℂ))‖ := by
          rw [hsum]
      _ ≤ ∑ j ∈ s, ‖∑ k ∈ s, A j k *
            (cexp ((((γ j - γ k) * a : ℝ) : ℂ) * I) * (((2 / (1 + (γ j - γ k) ^ 2) : ℝ)) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ s, ∑ k ∈ s, ‖A j k *
            (cexp ((((γ j - γ k) * a : ℝ) : ℂ) * I) * (((2 / (1 + (γ j - γ k) ^ 2) : ℝ)) : ℂ))‖ :=
          Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ = ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ * (2 / (1 + (γ j - γ k) ^ 2)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hpos : 0 < 2 / (1 + (γ j - γ k) ^ 2) := by positivity
          rw [hA]
          simp only [norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hpos, one_mul]
  -- the window `[a, a + L]` under the kernel
  have hwin : ∫ v in a..(a + L), f v ≤ Real.exp L * ∫ v in Ioi a, G1 v := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ v in Ioc a (a + L), f v
        ≤ ∫ v in Ioc a (a + L), Real.exp L * G1 v := by
          refine setIntegral_mono_on hfc.integrableOn_Ioc
            (by rw [hG1]; exact (by fun_prop : Continuous fun v => Real.exp L *
              (Real.exp (a - v) * f v)).integrableOn_Ioc) measurableSet_Ioc fun v hv => ?_
          have h1 : 1 ≤ Real.exp L * Real.exp (a - v) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hv.2])
          calc f v = 1 * f v := (one_mul _).symm
            _ ≤ Real.exp L * Real.exp (a - v) * f v := mul_le_mul_of_nonneg_right h1 (hf0 v)
            _ = Real.exp L * G1 v := by rw [hG1]; ring
      _ = Real.exp L * ∫ v in Ioc a (a + L), G1 v := integral_const_mul _ _
      _ ≤ Real.exp L * ∫ v in Ioi a, G1 v := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact setIntegral_mono_set hG1int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ =>
              mul_nonneg (Real.exp_pos _).le (hf0 v))
            Ioc_subset_Ioi_self.eventuallyLE
  calc ∫ v in a..(a + L), f v ≤ Real.exp L * ∫ v in Ioi a, G1 v := hwin
    _ ≤ Real.exp L * ((∫ v in Ioi a, G1 v) + ∫ v in Iic a, G2 v) := by
        gcongr; linarith
    _ ≤ Real.exp L * ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ * (2 / (1 + (γ j - γ k) ^ 2)) := by
        gcongr

end ExpSum

/-! ## The zeros in pairs -/

open Classical in
/-- A zero `ρ` with `|Im ρ| ≤ T` has, for every real `t`,
`2/(1 + (Im ρ − t)²) ≤ 2 [ρ ∈ zerosIn χ t 1] + Σ_{k=1}^{⌊T + |t|⌋} 2 k⁻² ([ρ ∈ zerosIn χ (t + k) 1] + [ρ ∈ zerosIn χ (t − k) 1])`. -/
theorem win_inner_pt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T t : ℝ) (ρ : ℂ)
    (hρ : ρ ∈ zerosIn χ 0 T) :
    2 / (1 + (ρ.im - t) ^ 2) ≤ 2 * (if ρ ∈ zerosIn χ t 1 then 1 else 0) +
      ∑ k ∈ Finset.Icc 1 ⌊T + |t|⌋₊, 2 * ((k : ℝ) ^ 2)⁻¹ *
        ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0)) := by
  have hnn : ∀ j : ℕ, (0 : ℝ) ≤ 2 * ((j : ℝ) ^ 2)⁻¹ *
      ((if ρ ∈ zerosIn χ (t + j) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (t - j) 1 then 1 else 0)) := by
    intro j
    apply mul_nonneg (by positivity)
    apply add_nonneg <;> split_ifs <;> norm_num
  have hS : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 ⌊T + |t|⌋₊, 2 * ((k : ℝ) ^ 2)⁻¹ *
      ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0)) :=
    Finset.sum_nonneg (fun j _ => hnn j)
  have h0 : (0 : ℝ) ≤ 2 * (if ρ ∈ zerosIn χ t 1 then 1 else 0) := by split_ifs <;> norm_num
  obtain ⟨hre0, hre1, hT, hL⟩ := hρ
  rw [sub_zero] at hT
  have hpos : 0 < 1 + (ρ.im - t) ^ 2 := by positivity
  by_cases h1 : |ρ.im - t| ≤ 1
  · have hmem : ρ ∈ zerosIn χ t 1 := ⟨hre0, hre1, h1, hL⟩
    rw [if_pos hmem]
    have h2 : 2 / (1 + (ρ.im - t) ^ 2) ≤ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg (ρ.im - t)]
    linarith
  · replace h1 : 1 < |ρ.im - t| := not_le.mp h1
    have hk1 : 1 ≤ ⌊|ρ.im - t|⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact h1.le)
    have hdT : |ρ.im - t| ≤ T + |t| := by
      have := abs_sub ρ.im t
      linarith
    have hkT : ⌊|ρ.im - t|⌋₊ ≤ ⌊T + |t|⌋₊ := Nat.floor_mono hdT
    have hkle : (⌊|ρ.im - t|⌋₊ : ℝ) ≤ |ρ.im - t| := Nat.floor_le (abs_nonneg _)
    have hklt : |ρ.im - t| < ⌊|ρ.im - t|⌋₊ + 1 := Nat.lt_floor_add_one _
    have hkpos : (0 : ℝ) < ⌊|ρ.im - t|⌋₊ := by exact_mod_cast hk1
    have hind : (1 : ℝ) ≤ (if ρ ∈ zerosIn χ (t + (⌊|ρ.im - t|⌋₊ : ℝ)) 1 then 1 else 0) +
        (if ρ ∈ zerosIn χ (t - (⌊|ρ.im - t|⌋₊ : ℝ)) 1 then 1 else 0) := by
      rcases le_or_gt 0 (ρ.im - t) with hd | hd
      · have hmem : ρ ∈ zerosIn χ (t + (⌊|ρ.im - t|⌋₊ : ℝ)) 1 := by
          refine ⟨hre0, hre1, ?_, hL⟩
          have hab : |ρ.im - t| = ρ.im - t := abs_of_nonneg hd
          rw [abs_le]
          constructor <;> linarith
        rw [if_pos hmem]
        split_ifs <;> norm_num
      · have hmem : ρ ∈ zerosIn χ (t - (⌊|ρ.im - t|⌋₊ : ℝ)) 1 := by
          refine ⟨hre0, hre1, ?_, hL⟩
          have hab : |ρ.im - t| = -(ρ.im - t) := abs_of_neg hd
          rw [abs_le]
          constructor <;> linarith
        rw [if_pos hmem]
        split_ifs <;> norm_num
    have hsq : ((⌊|ρ.im - t|⌋₊ : ℕ) : ℝ) ^ 2 ≤ 1 + (ρ.im - t) ^ 2 := by
      have := sq_abs (ρ.im - t)
      nlinarith
    calc 2 / (1 + (ρ.im - t) ^ 2) ≤ 2 / ((⌊|ρ.im - t|⌋₊ : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = 2 * (((⌊|ρ.im - t|⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * (((⌊|ρ.im - t|⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ *
          ((if ρ ∈ zerosIn χ (t + (⌊|ρ.im - t|⌋₊ : ℝ)) 1 then 1 else 0) +
            (if ρ ∈ zerosIn χ (t - (⌊|ρ.im - t|⌋₊ : ℝ)) 1 then 1 else 0)) :=
          le_mul_of_one_le_right (by positivity) hind
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊T + |t|⌋₊, 2 * ((k : ℝ) ^ 2)⁻¹ *
          ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0)) :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_Icc.mpr ⟨hk1, hkT⟩)
      _ ≤ _ := le_add_of_nonneg_left h0

/-- **The zeros near a height**: for primitive `χ`, every height `T` and every real `t`,
`Σ_{|γ| ≤ T} m_ρ · 2/(1 + (γ − t)²) ≤ B log(q(|t| + 2))`, with `B` absolute. From the unit-window counts
`zsumR χ t 1 1 ≤ C log(q(|t| + 2))` (`zeroCount_holds`). On the deep RH route: the off-diagonal pairs of the mean square. -/
theorem inner_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ T t : ℝ, zsumR χ 0 T (fun ρ => 2 / (1 + (ρ.im - t) ^ 2)) ≤ B * Real.log (q * (|t| + 2)) := by
  classical
  obtain ⟨C0, hC0⟩ := GlobalTheory.Mem.An.zeroCount_holds
  set D := max C0 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  have hZ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      zsumR χ t 1 (fun _ => 1) ≤ D * Real.log (q * (|t| + 2)) := by
    intro q _ χ hχ t
    refine (hC0 q χ hχ t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg ?_))
    have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    nlinarith [abs_nonneg t]
  obtain ⟨S, hS0, hS⟩ := RH.ZeroSq.sum_log_div_sq_le
  refine ⟨D * (2 + 8 * S), by positivity, ?_⟩
  intro q _ χ hχ T t
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set L := Real.log (q * (|t| + 2)) with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hLh : 1 ≤ 2 * L := by linarith [Real.log_two_gt_d9]
  have hL0 : 0 ≤ L := by linarith
  have hfin' : ∀ s : ℝ, (zerosIn χ s 1).Finite := fun s => GlobalTheory.ExplicitFormulaRight.zfin χ s 1
  have hlog : ∀ k : ℕ, ∀ s : ℝ, |s| ≤ |t| + k →
      Real.log (q * (|s| + 2)) ≤ 2 * L * (1 + Real.log (k + 2)) := by
    intro k s hs
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hle : |s| + 2 ≤ (|t| + 2) * (k + 2) := by
      nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) hk0]
    have h1 : Real.log (q * (|s| + 2)) ≤ Real.log (q * (|t| + 2) * (k + 2)) := by
      apply Real.log_le_log (by positivity)
      calc q * (|s| + 2) ≤ q * ((|t| + 2) * (k + 2)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    have h3 : Real.log (q * (|t| + 2) * (k + 2)) = L + Real.log (k + 2) :=
      Real.log_mul (by positivity) (by positivity)
    have h2 : 0 ≤ Real.log (k + 2) := Real.log_nonneg (by linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * L - 1) h2]
  rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]
  set F := (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset with hF
  have hsplit : ∀ k : ℕ, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (2 * ((k : ℝ) ^ 2)⁻¹ *
      ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0))) =
      2 * ((k : ℝ) ^ 2)⁻¹ * (∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) +
        ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0)) := by
    intro k
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  have hlow : ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 else 0) ≤ D * L :=
    (sum_indicator_le_zsumR χ t 1 F (hfin' t)).trans (hZ q χ hχ t)
  have hwin : ∀ k ∈ Finset.Icc 1 ⌊T + |t|⌋₊, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (2 * ((k : ℝ) ^ 2)⁻¹ *
      ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0))) ≤
      8 * D * L * (((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2))) := by
    intro k _
    rw [hsplit k]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 := (sum_indicator_le_zsumR χ (t + k) 1 F (hfin' _)).trans (hZ q χ hχ (t + k))
    have e2 := (sum_indicator_le_zsumR χ (t - k) 1 F (hfin' _)).trans (hZ q χ hχ (t - k))
    have a1 : |t + (k : ℝ)| ≤ |t| + k := by
      have := abs_add_le t (k : ℝ)
      rwa [abs_of_nonneg hk0] at this
    have a2 : |t - (k : ℝ)| ≤ |t| + k := by
      have := abs_sub t (k : ℝ)
      rwa [abs_of_nonneg hk0] at this
    have l1 := mul_le_mul_of_nonneg_left (hlog k _ a1) hD0
    have l2 := mul_le_mul_of_nonneg_left (hlog k _ a2) hD0
    have hinv : (0 : ℝ) ≤ 2 * ((k : ℝ) ^ 2)⁻¹ := by positivity
    have hsum2 : ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) +
        ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0) ≤
        2 * (D * (2 * L * (1 + Real.log (k + 2)))) := by linarith
    calc _ ≤ 2 * ((k : ℝ) ^ 2)⁻¹ * (2 * (D * (2 * L * (1 + Real.log (k + 2))))) :=
          mul_le_mul_of_nonneg_left hsum2 hinv
      _ = _ := by ring
  calc ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (2 / (1 + (ρ.im - t) ^ 2))
      ≤ ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (2 * (if ρ ∈ zerosIn χ t 1 then 1 else 0) +
          ∑ k ∈ Finset.Icc 1 ⌊T + |t|⌋₊, 2 * ((k : ℝ) ^ 2)⁻¹ *
            ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0))) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact mul_le_mul_of_nonneg_left
          (win_inner_pt χ T t ρ ((GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).mem_toFinset.mp hρ))
          (Nat.cast_nonneg _)
    _ = 2 * ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 else 0) +
          ∑ k ∈ Finset.Icc 1 ⌊T + |t|⌋₊, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (2 * ((k : ℝ) ^ 2)⁻¹ *
            ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0))) := by
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [mul_add, Finset.mul_sum]
        ring
    _ ≤ 2 * (D * L) + ∑ k ∈ Finset.Icc 1 ⌊T + |t|⌋₊,
          8 * D * L * (((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2))) := by
        have := Finset.sum_le_sum hwin
        linarith
    _ = D * L * (2 + 8 * ∑ k ∈ Finset.Icc 1 ⌊T + |t|⌋₊, ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2))) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ D * L * (2 + 8 * S) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hS ⌊T + |t|⌋₊]
    _ = D * (2 + 8 * S) * L := by ring

/-- `Σ_{k=1}^N (1 + log(k + 2))²/k²` is bounded uniformly in `N`. -/
theorem win_sum_log_sq_div_sq_le : ∃ S : ℝ, 0 ≤ S ∧ ∀ N : ℕ,
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2)) ^ 2 ≤ S := by
  set g : ℕ → ℝ := fun k => ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2)) ^ 2 with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
  have hgle : ∀ k, g k ≤ 50 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hg]
    · have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hx0 : (0 : ℝ) < k := by linarith
      have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt hx0.le
      have hs0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hx0
      have hpow : (k : ℝ) ^ (3 / 2 : ℝ) = k * Real.sqrt k := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one, Real.sqrt_eq_rpow]
      have hlog : (1 + Real.log (k + 2)) ^ 2 ≤ 50 * Real.sqrt k := by
        have hl := RH.PsiOne.log_le_four_sqrt_sqrt ((k : ℝ) + 2) (by linarith)
        have hr1 : 1 ≤ Real.sqrt ((k : ℝ) + 2) := Real.one_le_sqrt.mpr (by linarith)
        have hr2 : 1 ≤ Real.sqrt (Real.sqrt ((k : ℝ) + 2)) := Real.one_le_sqrt.mpr hr1
        have hr3 : Real.sqrt (Real.sqrt ((k : ℝ) + 2)) ^ 2 = Real.sqrt ((k : ℝ) + 2) :=
          Real.sq_sqrt (Real.sqrt_nonneg _)
        have h2 : Real.sqrt ((k : ℝ) + 2) ≤ 2 * Real.sqrt k := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        have hl0 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
        have hA : 1 + Real.log ((k : ℝ) + 2) ≤ 5 * Real.sqrt (Real.sqrt ((k : ℝ) + 2)) := by linarith
        have hB := pow_le_pow_left₀ (by linarith) hA 2
        nlinarith
      have h3 : g k ≤ ((k : ℝ) ^ 2)⁻¹ * (50 * Real.sqrt k) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have e : ((k : ℝ) ^ 2)⁻¹ * (50 * Real.sqrt k) = 50 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [hpow]
        field_simp
        nlinarith [hs]
      linarith
  have hsum : Summable g :=
    Summable.of_nonneg_of_le hg0 hgle ((Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 50)
  refine ⟨∑' k, g k, tsum_nonneg hg0, fun N => ?_⟩
  exact hsum.sum_le_tsum _ (fun k _ => hg0 k)

open Classical in
/-- Under GRH a zero `ρ` with `|Im ρ| ≤ T` has
`log(q(|Im ρ| + 2))/‖ρ‖² ≤ 4 log(3q) [ρ ∈ zerosIn χ 0 1] + Σ_{k=1}^{⌊T⌋} k⁻² log(q(k + 3)) ([ρ ∈ zerosIn χ k 1] + [ρ ∈ zerosIn χ (−k) 1])`. -/
theorem win_log_recip_sq_pt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.ExplicitPull.GRHChi χ)
    (T : ℝ) (ρ : ℂ) (hρ : ρ ∈ zerosIn χ 0 T) :
    Real.log (q * (|ρ.im| + 2)) / ‖ρ‖ ^ 2 ≤ 4 * Real.log (3 * q) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) +
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * Real.log (q * (k + 3)) *
        ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hnn : ∀ j : ℕ, (0 : ℝ) ≤ ((j : ℝ) ^ 2)⁻¹ * Real.log (q * (j + 3)) *
      ((if ρ ∈ zerosIn χ (j : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(j : ℝ)) 1 then 1 else 0)) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    apply mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.log_nonneg (by nlinarith)))
    apply add_nonneg <;> split_ifs <;> norm_num
  have hS : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * Real.log (q * (k + 3)) *
      ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0)) :=
    Finset.sum_nonneg (fun j _ => hnn j)
  have hl3 : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
  have h0 : (0 : ℝ) ≤ 4 * Real.log (3 * q) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) := by
    split_ifs <;> norm_num
    exact hl3
  obtain ⟨hre0, hre1, hT, hL⟩ := hρ
  rw [sub_zero] at hT
  have hre : ρ.re = 1 / 2 := hG ρ hre0 hre1 hL
  have hn1 : (1 : ℝ) / 2 ≤ ‖ρ‖ := by
    have h := Complex.abs_re_le_norm ρ
    rwa [hre, abs_of_pos (by norm_num)] at h
  have hn0 : 0 < ‖ρ‖ ^ 2 := by positivity
  have hi1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
  have hlg0 : 0 ≤ Real.log (q * (|ρ.im| + 2)) := Real.log_nonneg (by nlinarith [abs_nonneg ρ.im])
  by_cases h1 : |ρ.im| ≤ 1
  · have hmem : ρ ∈ zerosIn χ 0 1 := ⟨hre0, hre1, by rw [sub_zero]; exact h1, hL⟩
    rw [if_pos hmem]
    have hlg : Real.log (q * (|ρ.im| + 2)) ≤ Real.log (3 * q) :=
      Real.log_le_log (by nlinarith [abs_nonneg ρ.im]) (by nlinarith)
    have h2 : Real.log (q * (|ρ.im| + 2)) / ‖ρ‖ ^ 2 ≤ 4 * Real.log (3 * q) := by
      rw [div_le_iff₀ hn0]
      have h4 : 1 ≤ 4 * ‖ρ‖ ^ 2 := by nlinarith
      nlinarith
    linarith
  · replace h1 : 1 < |ρ.im| := not_le.mp h1
    have hk1 : 1 ≤ ⌊|ρ.im|⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact h1.le)
    have hkT : ⌊|ρ.im|⌋₊ ≤ ⌊T⌋₊ := Nat.floor_mono hT
    have hkle : (⌊|ρ.im|⌋₊ : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
    have hklt : |ρ.im| < ⌊|ρ.im|⌋₊ + 1 := Nat.lt_floor_add_one _
    have hkpos : (0 : ℝ) < ⌊|ρ.im|⌋₊ := by exact_mod_cast hk1
    have hind : (1 : ℝ) ≤ (if ρ ∈ zerosIn χ (⌊|ρ.im|⌋₊ : ℝ) 1 then 1 else 0) +
        (if ρ ∈ zerosIn χ (-(⌊|ρ.im|⌋₊ : ℝ)) 1 then 1 else 0) := by
      rcases le_or_gt 0 ρ.im with him | him
      · have hmem : ρ ∈ zerosIn χ (⌊|ρ.im|⌋₊ : ℝ) 1 := by
          refine ⟨hre0, hre1, ?_, hL⟩
          have hab : |ρ.im| = ρ.im := abs_of_nonneg him
          rw [abs_le]
          constructor <;> linarith
        rw [if_pos hmem]
        split_ifs <;> norm_num
      · have hmem : ρ ∈ zerosIn χ (-(⌊|ρ.im|⌋₊ : ℝ)) 1 := by
          refine ⟨hre0, hre1, ?_, hL⟩
          have hab : |ρ.im| = -ρ.im := abs_of_neg him
          rw [abs_le]
          constructor <;> linarith
        rw [if_pos hmem]
        split_ifs <;> norm_num
    have hlg : Real.log (q * (|ρ.im| + 2)) ≤ Real.log (q * (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) + 3)) :=
      Real.log_le_log (by nlinarith [abs_nonneg ρ.im]) (by nlinarith)
    have hlk0 : 0 ≤ Real.log (q * (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) + 3)) := hlg0.trans hlg
    have hsq : ((⌊|ρ.im|⌋₊ : ℕ) : ℝ) ^ 2 ≤ ‖ρ‖ ^ 2 :=
      pow_le_pow_left₀ hkpos.le (hkle.trans hi1) 2
    calc Real.log (q * (|ρ.im| + 2)) / ‖ρ‖ ^ 2
        ≤ Real.log (q * (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) + 3)) / ‖ρ‖ ^ 2 :=
          div_le_div_of_nonneg_right hlg hn0.le
      _ ≤ Real.log (q * (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) + 3)) / ((⌊|ρ.im|⌋₊ : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hlk0 (by positivity) hsq
      _ = (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ * Real.log (q * (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) + 3)) := by
          rw [div_eq_inv_mul]
      _ ≤ (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ * Real.log (q * (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) + 3)) *
          ((if ρ ∈ zerosIn χ (⌊|ρ.im|⌋₊ : ℝ) 1 then 1 else 0) +
            (if ρ ∈ zerosIn χ (-(⌊|ρ.im|⌋₊ : ℝ)) 1 then 1 else 0)) :=
          le_mul_of_one_le_right (by positivity) hind
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * Real.log (q * (k + 3)) *
          ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0)) :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_Icc.mpr ⟨hk1, hkT⟩)
      _ ≤ _ := le_add_of_nonneg_left h0

/-- **The zeros' `Σ log(q(|γ| + 2))/|ρ|²` under GRH**: for primitive `χ` with GRH it is bounded uniformly in the height `T`.
On the deep RH route: the diagonal of the mean square, with the window counts' logarithm. -/
theorem zsumR_log_recip_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T →
      zsumR χ 0 T (fun ρ => Real.log (q * (|ρ.im| + 2)) / ‖ρ‖ ^ 2) ≤ C := by
  classical
  obtain ⟨C0, hC0⟩ := GlobalTheory.Mem.An.zeroCount_holds
  set D := max C0 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hZ : ∀ t : ℝ, zsumR χ t 1 (fun _ => 1) ≤ D * Real.log (q * (|t| + 2)) := by
    intro t
    refine (hC0 q χ hχ t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg ?_))
    nlinarith [abs_nonneg t]
  obtain ⟨S, hS0, hS⟩ := win_sum_log_sq_div_sq_le
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  set M := Real.log q + 2 with hM
  have hM2 : 2 ≤ M := by linarith
  have hl3 : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (q * (|(0 : ℝ)| + 2)) := Real.log_nonneg (by rw [abs_zero]; linarith)
  set A := 4 * Real.log (3 * q) * (D * Real.log (q * (|(0 : ℝ)| + 2))) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + 2 * D * M ^ 2 * S, by positivity, fun T hT => ?_⟩
  have hfin' : ∀ t : ℝ, (zerosIn χ t 1).Finite := fun t => GlobalTheory.ExplicitFormulaRight.zfin χ t 1
  rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]
  set F := (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset with hF
  have hsplit : ∀ k : ℕ, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (((k : ℝ) ^ 2)⁻¹ * Real.log (q * (k + 3)) *
      ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0))) =
      ((k : ℝ) ^ 2)⁻¹ * Real.log (q * (k + 3)) *
        (∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) +
          ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0)) := by
    intro k
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  have hlow : ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (4 * Real.log (3 * q) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0)) ≤ A := by
    have e : ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (4 * Real.log (3 * q) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0)) =
        4 * Real.log (3 * q) * ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left ((sum_indicator_le_zsumR χ 0 1 F (hfin' 0)).trans (hZ 0)) (by positivity)
  have hwin : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (((k : ℝ) ^ 2)⁻¹ * Real.log (q * (k + 3)) *
      ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0))) ≤
      2 * D * M ^ 2 * (((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2)) ^ 2) := by
    intro k _
    rw [hsplit k]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 := (sum_indicator_le_zsumR χ (k : ℝ) 1 F (hfin' _)).trans (hZ k)
    have e2 := (sum_indicator_le_zsumR χ (-(k : ℝ)) 1 F (hfin' _)).trans (hZ (-(k : ℝ)))
    rw [abs_neg] at e2
    rw [abs_of_nonneg hk0] at e1 e2
    have hl0 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hc2 : Real.log (q * (k + 2)) ≤ M * (1 + Real.log (k + 2)) := by
      rw [Real.log_mul (by linarith) (by linarith)]
      nlinarith
    have hk3 : Real.log ((k : ℝ) + 3) ≤ 2 * Real.log (k + 2) := by
      have h := Real.log_le_log (by linarith : (0 : ℝ) < k + 3) (by nlinarith : (k : ℝ) + 3 ≤ (k + 2) ^ 2)
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hc3 : Real.log (q * (k + 3)) ≤ M * (1 + Real.log (k + 2)) := by
      rw [Real.log_mul (by linarith) (by linarith)]
      nlinarith
    have hc30 : 0 ≤ Real.log (q * (k + 3)) := Real.log_nonneg (by nlinarith)
    have hx0 : 0 ≤ ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) +
        ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0) := by
      apply add_nonneg <;> apply Finset.sum_nonneg <;> intro ρ _ <;>
        exact mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)
    have hDl := mul_le_mul_of_nonneg_left hc2 hD0
    have hsum2 : ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) +
        ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0) ≤
        2 * (D * (M * (1 + Real.log (k + 2)))) := by linarith
    have hinv : (0 : ℝ) ≤ ((k : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    calc _ ≤ ((k : ℝ) ^ 2)⁻¹ * (M * (1 + Real.log (k + 2))) * (2 * (D * (M * (1 + Real.log (k + 2))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc3 hinv) hsum2 hx0 (by positivity)
      _ = _ := by ring
  calc ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (Real.log (q * (|ρ.im| + 2)) / ‖ρ‖ ^ 2)
      ≤ ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (4 * Real.log (3 * q) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) +
          ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * Real.log (q * (k + 3)) *
            ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0))) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact mul_le_mul_of_nonneg_left
          (win_log_recip_sq_pt χ hG T ρ ((GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).mem_toFinset.mp hρ))
          (Nat.cast_nonneg _)
    _ = ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (4 * Real.log (3 * q) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0)) +
          ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (((k : ℝ) ^ 2)⁻¹ * Real.log (q * (k + 3)) *
            ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0))) := by
        rw [Finset.sum_comm (s := Finset.Icc 1 ⌊T⌋₊), ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [mul_add, Finset.mul_sum]
    _ ≤ A + ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, 2 * D * M ^ 2 * (((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2)) ^ 2) := by
        have := Finset.sum_le_sum hwin
        linarith
    _ = A + 2 * D * M ^ 2 * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2)) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ A + 2 * D * M ^ 2 * S := by
        have := hS ⌊T⌋₊
        have : 0 ≤ 2 * D * M ^ 2 := by positivity
        nlinarith

/-- For a finite set `F`, nonnegative weights `m`, reals `x` and a symmetric nonnegative kernel `K`,
`Σ_{i,j ∈ F} (m_i x_i)(m_j x_j) K_{ij} ≤ Σ_{i ∈ F} m_i x_i² Σ_{j ∈ F} m_j K_{ij}`. -/
theorem pair_sum_le_diag {ι : Type*} (F : Finset ι) (m x : ι → ℝ) (K : ι → ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hK : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K i j = K j i) :
    ∑ i ∈ F, ∑ j ∈ F, m i * x i * (m j * x j) * K i j ≤
      ∑ i ∈ F, m i * x i ^ 2 * ∑ j ∈ F, m j * K i j := by
  have hpt : ∀ i j, m i * x i * (m j * x j) * K i j ≤
      (m i * x i ^ 2 * (m j * K i j) + m j * x j ^ 2 * (m i * K j i)) / 2 := by
    intro i j
    rw [hKs j i]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (hm i) (hm j)) (hK i j)) (sq_nonneg (x i - x j))]
  calc ∑ i ∈ F, ∑ j ∈ F, m i * x i * (m j * x j) * K i j
      ≤ ∑ i ∈ F, ∑ j ∈ F, (m i * x i ^ 2 * (m j * K i j) + m j * x j ^ 2 * (m i * K j i)) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (∑ i ∈ F, ∑ j ∈ F, m i * x i ^ 2 * (m j * K i j) +
          ∑ i ∈ F, ∑ j ∈ F, m j * x j ^ 2 * (m i * K j i)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ i ∈ F, ∑ j ∈ F, m i * x i ^ 2 * (m j * K i j) := by
        rw [Finset.sum_comm (s := F) (t := F) (f := fun i j => m j * x j ^ 2 * (m i * K j i))]
        ring
    _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]

/-- **The pair sum of the zeros**: for primitive `χ` with GRH,
`Σ_{ρ, ρ'} |m_ρ/ρ| |m_ρ'/ρ'| · 2/(1 + (γ − γ')²)` over the zeros with `|γ|, |γ'| ≤ T` is bounded uniformly in `T`. From
`inner_le` and `zsumR_log_recip_sq_le` by `xy ≤ (x² + y²)/2`. On the deep RH route: the mean square of the zeros' clocks
over a unit stretch of `log x` is bounded. -/
theorem pair_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ T : ℝ, 0 ≤ T →
      ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset,
        ∑ ρ' ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset,
          ‖(zmult χ ρ : ℂ) / ρ‖ * ‖(zmult χ ρ' : ℂ) / ρ'‖ * (2 / (1 + (ρ.im - ρ'.im) ^ 2)) ≤ P := by
  obtain ⟨B, hB0, hB⟩ := inner_le
  obtain ⟨C, hC0, hC⟩ := zsumR_log_recip_sq_le χ hχ hG
  refine ⟨B * C, mul_nonneg hB0 hC0, fun T hT => ?_⟩
  set F := (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset with hF
  have hnorm : ∀ ρ : ℂ, ‖(zmult χ ρ : ℂ) / ρ‖ = (zmult χ ρ : ℝ) * ‖ρ‖⁻¹ := by
    intro ρ
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
  simp only [hnorm]
  refine (pair_sum_le_diag F (fun ρ => (zmult χ ρ : ℝ)) (fun ρ => ‖ρ‖⁻¹)
    (fun ρ ρ' => 2 / (1 + (ρ.im - ρ'.im) ^ 2)) (fun _ => Nat.cast_nonneg _) (fun _ _ => by positivity)
    (fun ρ ρ' => by simp only [sub_sq_comm ρ.im ρ'.im])).trans ?_
  have hin : ∀ ρ : ℂ, ∑ ρ' ∈ F, (zmult χ ρ' : ℝ) * (2 / (1 + (ρ.im - ρ'.im) ^ 2)) ≤
      B * Real.log (q * (|ρ.im| + 2)) := by
    intro ρ
    have h := hB q χ hχ T ρ.im
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq] at h
    calc _ = ∑ ρ' ∈ F, (zmult χ ρ' : ℝ) * (2 / (1 + (ρ'.im - ρ.im) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro ρ' _
          rw [sub_sq_comm]
      _ ≤ _ := h
  have hC' := hC T hT
  rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq] at hC'
  calc ∑ ρ ∈ F, (zmult χ ρ : ℝ) * ‖ρ‖⁻¹ ^ 2 * ∑ ρ' ∈ F, (zmult χ ρ' : ℝ) * (2 / (1 + (ρ.im - ρ'.im) ^ 2))
      ≤ ∑ ρ ∈ F, (zmult χ ρ : ℝ) * ‖ρ‖⁻¹ ^ 2 * (B * Real.log (q * (|ρ.im| + 2))) :=
        Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hin ρ) (by positivity)
    _ = B * ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (Real.log (q * (|ρ.im| + 2)) / ‖ρ‖ ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        ring
    _ ≤ B * C := mul_le_mul_of_nonneg_left hC' hB0

/-! ## The prime sum in mean square on dyadic blocks -/

/-- For `u > 0` and `Re ρ = 1/2`, `u^ρ = √u · e^{i (Im ρ) log u}`. -/
theorem block_cpow_half {u : ℝ} (hu : 0 < u) (ρ : ℂ) (hre : ρ.re = 1 / 2) :
    (u : ℂ) ^ ρ = (Real.sqrt u : ℂ) * Complex.exp (((ρ.im * Real.log u : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.ne'), ← Complex.ofReal_log hu.le,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im ρ, hre]
  push_cast
  ring

/-- Under GRH for `χ` and `u > 0`, `Σ_{|γ| ≤ T} u^ρ/ρ = √u · Σ_{|γ| ≤ T} (m_ρ/ρ) e^{iγ log u}`. -/
theorem block_zsum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.ExplicitPull.GRHChi χ)
    (T u : ℝ) (hu : 0 < u) :
    zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ) = (Real.sqrt u : ℂ) *
      ∑ ρ ∈ (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset,
        (zmult χ ρ : ℂ) / ρ * Complex.exp (((ρ.im * Real.log u : ℝ) : ℂ) * Complex.I) := by
  rw [RH.SmoothedPsi.zsum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨h0, h1, _, hz⟩ := (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).mem_toFinset.1 hρ
  rw [block_cpow_half hu ρ (hG ρ h0 h1 hz)]
  ring

/-- For `C, R ≥ 0` and `q ≥ 1`, eventually in `X`, `2 (C (2 log²(2qX²) + log(2qX) + R))² ≤ X`. -/
theorem block_eventually (C R : ℝ) (q : ℕ) (hq : (1 : ℝ) ≤ q) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∀ᶠ X in atTop, 2 * (C * (2 * Real.log (2 * q * X * X) ^ 2 + Real.log (2 * q * X) + R)) ^ 2 ≤ X := by
  set a := Real.log (2 * q) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  set K := C * (2 * (a + 2) ^ 2 + (a + 1) + R) with hK
  have hK0 : 0 ≤ K := by positivity
  have ho := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound (c := 1 / (2 * K ^ 2 + 1)) (by positivity)
  filter_upwards [ho, eventually_ge_atTop (Real.exp 1)] with X hX hXe
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have ht : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  have e1 : Real.log (2 * q * X * X) = a + 2 * Real.log X := by
    rw [Real.log_mul (by positivity) hX0.ne', Real.log_mul (by positivity) hX0.ne']; ring
  have e2 : Real.log (2 * q * X) = a + Real.log X := Real.log_mul (by positivity) hX0.ne'
  rw [e1, e2]
  set t := Real.log X with htdef
  have hX4 : t ^ 4 ≤ 1 / (2 * K ^ 2 + 1) * X := by
    have h := hX
    simp only [id, Real.norm_eq_abs, abs_of_nonneg hX0.le, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4)] at h
    exact h
  have h1 : a + 2 * t ≤ (a + 2) * t := by nlinarith
  have h2 : (a + 2 * t) ^ 2 ≤ ((a + 2) * t) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : a + t ≤ (a + 1) * t ^ 2 := by nlinarith
  have h4 : R ≤ R * t ^ 2 := le_mul_of_one_le_right hR (by nlinarith)
  have hE0 : 0 ≤ C * (2 * (a + 2 * t) ^ 2 + (a + t) + R) := by
    have : 0 ≤ t := by linarith
    positivity
  have hE : C * (2 * (a + 2 * t) ^ 2 + (a + t) + R) ≤ K * t ^ 2 := by
    rw [hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    nlinarith
  have hKc : 2 * K ^ 2 * (1 / (2 * K ^ 2 + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc 2 * (C * (2 * (a + 2 * t) ^ 2 + (a + t) + R)) ^ 2 ≤ 2 * (K * t ^ 2) ^ 2 := by gcongr
    _ = 2 * K ^ 2 * t ^ 4 := by ring
    _ ≤ 2 * K ^ 2 * (1 / (2 * K ^ 2 + 1) * X) := by gcongr
    _ = (2 * K ^ 2 * (1 / (2 * K ^ 2 + 1))) * X := by ring
    _ ≤ 1 * X := by gcongr
    _ = X := one_mul X

/-- **`|ψ₀|²/u²` on a dyadic block under GRH**: for primitive `χ` with GRH there are `C` and `X₀ ≥ 2` with
`u ↦ |ψ₀(χ, u)|²/u²` integrable on `[X, 2X]` and `∫_X^{2X} |ψ₀(χ, u)|²/u² du ≤ C` for every `X ≥ X₀`. From the outside
tree's explicit formula at height `X`, `u^ρ = √u e^{iγ log u}`, `expSum_sq_le` and `pair_le`. On the deep RH route: Cramér's
mean square, `ψ₀(χ, x)/√x` bounded in mean square on each stretch of `log x`. -/
theorem block_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ C X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      IntervalIntegrable (fun u => ‖psi0 χ u‖ ^ 2 / u ^ 2) volume X (2 * X) ∧
        ∫ u in X..(2 * X), ‖psi0 χ u‖ ^ 2 / u ^ 2 ≤ C := by
  obtain ⟨C, hC0, hW⟩ := RH.SmoothedPsi.window_formula
  obtain ⟨P, hP0, hP⟩ := pair_le χ hχ hG
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hR1 : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]; exact Finset.sum_nonneg fun ρ _ => by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (block_eventually C _ q hq hC0 hR1)
  refine ⟨4 * P + 1, max 2 N, le_max_left _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hXX : X ≤ 2 * X := by linarith
  have hEX := hN X ((le_max_right _ _).trans hX)
  set EX := C * (2 * Real.log (2 * q * X * X) ^ 2 + Real.log (2 * q * X) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖))
    with hEXdef
  set F := (GlobalTheory.ExplicitFormulaRight.zfin χ 0 X).toFinset with hF
  set S : ℝ → ℂ := fun v => ∑ ρ ∈ F, (zmult χ ρ : ℂ) / ρ * Complex.exp (((ρ.im * v : ℝ) : ℂ) * Complex.I)
    with hSdef
  have hScont : Continuous S := by
    rw [hSdef]
    exact continuous_finsetSum _ fun ρ _ => continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  set g : ℝ → ℝ := fun u => 2 * EX ^ 2 / X ^ 2 + 2 * (‖S (Real.log u)‖ ^ 2 * u⁻¹) with hgdef
  -- the pointwise bound on the block
  have hpt : ∀ u ∈ Set.Icc X (2 * X), ‖psi0 χ u‖ ^ 2 / u ^ 2 ≤ g u := by
    rintro u ⟨hXu, hu2⟩
    have hu0 : 0 < u := by linarith
    have hw := hW q χ hχ X u hX2 hXu hu2
    rw [block_zsum_eq χ hG X u hu0] at hw
    have hnS : ‖(Real.sqrt u : ℂ) * S (Real.log u)‖ = Real.sqrt u * ‖S (Real.log u)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u)]
    have h1 : ‖psi0 χ u‖ ≤ EX + Real.sqrt u * ‖S (Real.log u)‖ := by
      have h := norm_sub_le (psi0 χ u + (Real.sqrt u : ℂ) * S (Real.log u)) ((Real.sqrt u : ℂ) * S (Real.log u))
      rw [add_sub_cancel_right, hnS] at h
      linarith
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
    have h2 : ‖psi0 χ u‖ ^ 2 ≤ 2 * EX ^ 2 + 2 * u * ‖S (Real.log u)‖ ^ 2 := by
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (EX - Real.sqrt u * ‖S (Real.log u)‖)]
    have hu2' : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX0.le hXu 2
    calc ‖psi0 χ u‖ ^ 2 / u ^ 2 ≤ (2 * EX ^ 2 + 2 * u * ‖S (Real.log u)‖ ^ 2) / u ^ 2 := by gcongr
      _ = 2 * EX ^ 2 / u ^ 2 + 2 * (‖S (Real.log u)‖ ^ 2 * u⁻¹) := by field_simp
      _ ≤ 2 * EX ^ 2 / X ^ 2 + 2 * (‖S (Real.log u)‖ ^ 2 * u⁻¹) := by gcongr
  -- integrability
  have hpos : ∀ u ∈ Set.uIcc X (2 * X), u ≠ 0 := by
    intro u hu
    rw [Set.uIcc_of_le hXX] at hu
    exact (lt_of_lt_of_le hX0 hu.1).ne'
  have hcS : ContinuousOn (fun u => ‖S (Real.log u)‖ ^ 2 * u⁻¹) (Set.uIcc X (2 * X)) :=
    ((hScont.comp_continuousOn (Real.continuousOn_log.mono fun u hu =>
      Set.mem_compl_singleton_iff.2 (hpos u hu))).norm.pow 2).mul
      (continuousOn_inv₀.mono fun u hu => Set.mem_compl_singleton_iff.2 (hpos u hu))
  have hh_int : IntervalIntegrable (fun u => ‖S (Real.log u)‖ ^ 2 * u⁻¹) volume X (2 * X) :=
    hcS.intervalIntegrable
  have hg_int : IntervalIntegrable g volume X (2 * X) :=
    intervalIntegrable_const.add (hh_int.const_mul 2)
  have hf_int : IntervalIntegrable (fun u => ‖psi0 χ u‖ ^ 2 / u ^ 2) volume X (2 * X) := by
    refine hg_int.mono_fun ?_ ?_
    · exact (((RH.TwistedPsi.psi0_measurable χ).norm.pow_const 2).div
        (measurable_id.pow_const 2)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun u hu => ?_
      rw [Set.uIoc_of_le hXX] at hu
      show ‖‖psi0 χ u‖ ^ 2 / u ^ 2‖ ≤ ‖g u‖
      rw [Real.norm_of_nonneg (by positivity)]
      exact (hpt u ⟨hu.1.le, hu.2⟩).trans (Real.le_norm_self _)
  refine ⟨hf_int, ?_⟩
  -- the integral of the comparison function
  have hcv : ∫ u in X..(2 * X), ‖S (Real.log u)‖ ^ 2 * u⁻¹ =
      ∫ v in Real.log X..(Real.log X + Real.log 2), ‖S v‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := X) (b := 2 * X) (f := Real.log)
      (f' := fun u => u⁻¹) (g := fun v => ‖S v‖ ^ 2)
      (fun u hu => Real.hasDerivAt_log (hpos u hu))
      (continuousOn_inv₀.mono fun u hu => Set.mem_compl_singleton_iff.2 (hpos u hu))
      (hScont.norm.pow 2)
    rw [Real.log_mul two_ne_zero hX0.ne', add_comm (Real.log 2)] at h
    exact h
  have hexp := expSum_sq_le F (fun ρ => (zmult χ ρ : ℂ) / ρ) (fun ρ => ρ.im) (Real.log X) (Real.log 2)
    (Real.log_nonneg one_le_two)
  rw [Real.exp_log two_pos] at hexp
  have hS2 : ∫ v in Real.log X..(Real.log X + Real.log 2), ‖S v‖ ^ 2 ≤ 2 * P :=
    hexp.trans (mul_le_mul_of_nonneg_left (hP X hX0.le) two_pos.le)
  have hg_eq : ∫ u in X..(2 * X), g u =
      2 * EX ^ 2 / X + 2 * ∫ u in X..(2 * X), ‖S (Real.log u)‖ ^ 2 * u⁻¹ := by
    rw [hgdef, intervalIntegral.integral_add intervalIntegrable_const (hh_int.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    congr 1
    field_simp
    ring
  have hEX1 : 2 * EX ^ 2 / X ≤ 1 := by rw [div_le_one hX0]; exact hEX
  calc ∫ u in X..(2 * X), ‖psi0 χ u‖ ^ 2 / u ^ 2 ≤ ∫ u in X..(2 * X), g u :=
        intervalIntegral.integral_mono_on hXX hf_int hg_int hpt
    _ = 2 * EX ^ 2 / X + 2 * ∫ v in Real.log X..(Real.log X + Real.log 2), ‖S v‖ ^ 2 := by rw [hg_eq, hcv]
    _ ≤ 1 + 2 * (2 * P) := by gcongr
    _ = 4 * P + 1 := by ring

/-! ## Deep RH outside a set of finite logarithmic measure -/

/-- The `x` where deep RH's ratio exceeds `ε`: `|ψ₀(χ, x)| > ε √x log x`. -/
def bad {q : ℕ} (χ : DirichletCharacter ℂ q) (ε : ℝ) : Set ℝ :=
  {u | ε * (Real.sqrt u * Real.log u) < ‖psi0 χ u‖}

/-- On a block `[X, 2X]` with `X ≥ 2`: if `u ↦ |ψ₀(χ, u)|²/u²` is integrable on `[X, 2X]` with integral at most `C`, then
`∫ dx/x` over the `x ∈ [X, 2X]` with `|ψ₀(χ, x)| > ε √x log x` is at most `C/(ε² log² X)`. -/
theorem ae_block_le {q : ℕ} (χ : DirichletCharacter ℂ q) {ε : ℝ} (hε : 0 < ε) {C X : ℝ} (hX : 2 ≤ X)
    (hint : IntervalIntegrable (fun u => ‖psi0 χ u‖ ^ 2 / u ^ 2) volume X (2 * X))
    (hle : ∫ u in X..(2 * X), ‖psi0 χ u‖ ^ 2 / u ^ 2 ≤ C) :
    ∫⁻ u in bad χ ε ∩ Set.Icc X (2 * X), ENNReal.ofReal (1 / u) ≤
      ENNReal.ofReal (C / (ε ^ 2 * Real.log X ^ 2)) := by
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set A := ε ^ 2 * Real.log X ^ 2 with hA
  have hApos : 0 < A := by positivity
  set f : ℝ → ℝ := fun u => ‖psi0 χ u‖ ^ 2 / u ^ 2 with hf
  have hfm : Measurable f :=
    ((RH.TwistedPsi.psi0_measurable χ).norm.pow_const 2).div (measurable_id.pow_const 2)
  have hpt : ∀ u ∈ bad χ ε ∩ Set.Icc X (2 * X),
      ENNReal.ofReal (1 / u) ≤ ENNReal.ofReal (A⁻¹ * f u) := by
    rintro u ⟨hb, hu1, -⟩
    apply ENNReal.ofReal_le_ofReal
    have hu : 0 < u := by linarith
    have hlogu : Real.log X ≤ Real.log u := Real.log_le_log (by linarith) hu1
    have hb' : ε * (Real.sqrt u * Real.log u) < ‖psi0 χ u‖ := hb
    have h0 : 0 ≤ ε * (Real.sqrt u * Real.log u) :=
      mul_nonneg hε.le (mul_nonneg (Real.sqrt_nonneg _) (hlogX.le.trans hlogu))
    have hsq : (ε * (Real.sqrt u * Real.log u)) ^ 2 < ‖psi0 χ u‖ ^ 2 :=
      pow_lt_pow_left₀ hb' h0 two_ne_zero
    have hsq' : (ε * (Real.sqrt u * Real.log u)) ^ 2 = ε ^ 2 * u * Real.log u ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hu.le]; ring
    have hkey : A * u ≤ ‖psi0 χ u‖ ^ 2 := by
      have : Real.log X ^ 2 ≤ Real.log u ^ 2 := pow_le_pow_left₀ hlogX.le hlogu 2
      calc A * u = ε ^ 2 * u * Real.log X ^ 2 := by rw [hA]; ring
        _ ≤ ε ^ 2 * u * Real.log u ^ 2 := by gcongr
        _ ≤ _ := by rw [← hsq']; exact hsq.le
    simp only [hf]
    rw [show A⁻¹ * (‖psi0 χ u‖ ^ 2 / u ^ 2) = ‖psi0 χ u‖ ^ 2 / (A * u ^ 2) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    calc 1 / u * (A * u ^ 2) = A * u := by field_simp
      _ ≤ _ := hkey
  have hint' : IntegrableOn f (Set.Ioc X (2 * X)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hint
  have hnn : ∀ u, 0 ≤ A⁻¹ * f u := fun u => by simp only [hf]; positivity
  calc ∫⁻ u in bad χ ε ∩ Set.Icc X (2 * X), ENNReal.ofReal (1 / u)
      ≤ ∫⁻ u in bad χ ε ∩ Set.Icc X (2 * X), ENNReal.ofReal (A⁻¹ * f u) :=
        setLIntegral_mono (ENNReal.measurable_ofReal.comp (measurable_const.mul hfm)) hpt
    _ ≤ ∫⁻ u in Set.Icc X (2 * X), ENNReal.ofReal (A⁻¹ * f u) :=
        lintegral_mono_set Set.inter_subset_right
    _ = ∫⁻ u in Set.Ioc X (2 * X), ENNReal.ofReal (A⁻¹ * f u) :=
        (setLIntegral_congr Ioc_ae_eq_Icc).symm
    _ = ENNReal.ofReal (∫ u in Set.Ioc X (2 * X), A⁻¹ * f u) :=
        (ofReal_integral_eq_lintegral_ofReal (hint'.const_mul _) (ae_of_all _ hnn)).symm
    _ = ENNReal.ofReal (A⁻¹ * ∫ u in X..(2 * X), f u) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    _ ≤ ENNReal.ofReal (C / A) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hApos.le)

/-- For `C ≥ 0`, `ε > 0`, `X₀ ≥ 2` and `k : ℕ`: `C/(ε² log²(2^k X₀)) ≤ C/(ε² log² 2) · 1/(k + 1)²`. -/
theorem ae_ratio_le {C ε X₀ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hX₀ : 2 ≤ X₀) (k : ℕ) :
    C / (ε ^ 2 * Real.log (2 ^ k * X₀) ^ 2) ≤
      C / (ε ^ 2 * Real.log 2 ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : ((k : ℝ) + 1) * Real.log 2 ≤ Real.log (2 ^ k * X₀) := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
    have := Real.log_le_log (by norm_num) hX₀
    rw [add_mul, one_mul]; linarith
  calc C / (ε ^ 2 * Real.log (2 ^ k * X₀) ^ 2)
      ≤ C / (ε ^ 2 * (((k : ℝ) + 1) * Real.log 2) ^ 2) := by
        apply div_le_div_of_nonneg_left hC (by positivity)
        gcongr
    _ = C / (ε ^ 2 * Real.log 2 ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
        field_simp

/-- For `D : ℝ`, `k ↦ D/(k + 1)²` is summable over `ℕ`. -/
theorem ae_summable (D : ℝ) : Summable (fun k : ℕ => D * (1 / ((k : ℝ) + 1) ^ 2)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  push_cast at h
  exact h.mul_left D

/-- **Deep RH for almost every `x`**: for primitive `χ` with GRH and every `ε > 0`, the `x > 1` with
`|ψ₀(χ, x)| > ε √x log x` have finite logarithmic measure, `∫ dx/x < ∞`. On the deep RH route: `PsiLittleO χ` holds outside
a set of finite logarithmic measure; what is open is the exceptional set itself. -/
theorem deepRH_almost_every {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (ε : ℝ) (hε : 0 < ε) :
    ∫⁻ u in bad χ ε ∩ Set.Ioi 1, ENNReal.ofReal (1 / u) < ⊤ := by
  obtain ⟨C, X₀, hX₀, hblock⟩ := block_sq_le χ hχ hG
  have hC : 0 ≤ C := by
    refine le_trans ?_ (hblock X₀ le_rfl).2
    exact intervalIntegral.integral_nonneg (by linarith) (fun u _ => by positivity)
  set D := C / (ε ^ 2 * Real.log 2 ^ 2) with hDdef
  have hD : 0 ≤ D := by positivity
  have hX₀pos : 0 < X₀ := by linarith
  have hcover : bad χ ε ∩ Set.Ioi 1 ⊆ Set.Ioc 1 X₀ ∪
      ⋃ k : ℕ, bad χ ε ∩ Set.Icc (2 ^ k * X₀) (2 * (2 ^ k * X₀)) := by
    rintro u ⟨hb, hu⟩
    by_cases h : u ≤ X₀
    · exact Or.inl ⟨hu, h⟩
    · replace h := not_le.1 h
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := u / X₀) (y := (2 : ℝ))
        (by rw [le_div_iff₀ hX₀pos]; linarith) one_lt_two
      refine Or.inr (Set.mem_iUnion.2 ⟨n, hb, ?_, ?_⟩)
      · rwa [le_div_iff₀ hX₀pos] at hn1
      · rw [div_lt_iff₀ hX₀pos, pow_succ] at hn2; linarith
  have hsmall : ∫⁻ u in Set.Ioc 1 X₀, ENNReal.ofReal (1 / u) < ⊤ := by
    calc ∫⁻ u in Set.Ioc 1 X₀, ENNReal.ofReal (1 / u) ≤ ∫⁻ _ in Set.Ioc 1 X₀, (1 : ENNReal) :=
          setLIntegral_mono measurable_const (fun u hu => ENNReal.ofReal_le_one.2
            (by rw [div_le_one (by linarith [hu.1])]; exact hu.1.le))
      _ = ENNReal.ofReal (X₀ - 1) := by rw [setLIntegral_const, Real.volume_Ioc, one_mul]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hblk : ∀ k : ℕ, ∫⁻ u in bad χ ε ∩ Set.Icc (2 ^ k * X₀) (2 * (2 ^ k * X₀)),
      ENNReal.ofReal (1 / u) ≤ ENNReal.ofReal (D * (1 / ((k : ℝ) + 1) ^ 2)) := by
    intro k
    have hXk : X₀ ≤ 2 ^ k * X₀ := le_mul_of_one_le_left hX₀pos.le (one_le_pow₀ one_le_two)
    obtain ⟨hi, hl⟩ := hblock (2 ^ k * X₀) hXk
    exact (ae_block_le χ hε (hX₀.trans hXk) hi hl).trans
      (ENNReal.ofReal_le_ofReal (ae_ratio_le hC hε hX₀ k))
  have hsum : ∑' k : ℕ, ENNReal.ofReal (D * (1 / ((k : ℝ) + 1) ^ 2)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (ae_summable D)]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ u in bad χ ε ∩ Set.Ioi 1, ENNReal.ofReal (1 / u)
      ≤ ∫⁻ u in Set.Ioc 1 X₀ ∪ ⋃ k : ℕ, bad χ ε ∩ Set.Icc (2 ^ k * X₀) (2 * (2 ^ k * X₀)),
          ENNReal.ofReal (1 / u) := lintegral_mono_set hcover
    _ ≤ (∫⁻ u in Set.Ioc 1 X₀, ENNReal.ofReal (1 / u)) +
          ∫⁻ u in ⋃ k : ℕ, bad χ ε ∩ Set.Icc (2 ^ k * X₀) (2 * (2 ^ k * X₀)),
            ENNReal.ofReal (1 / u) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ u in Set.Ioc 1 X₀, ENNReal.ofReal (1 / u)) +
          ∑' k : ℕ, ENNReal.ofReal (D * (1 / ((k : ℝ) + 1) ^ 2)) := by
        gcongr
        exact (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum hblk)
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hsmall, hsum⟩

/-- `deepRH_almost_every` for every primitive character, from the root statement `EveryCharacter` (GRH). -/
theorem deepRH_almost_every_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (ε : ℝ) (hε : 0 < ε) :
    ∫⁻ u in bad χ ε ∩ Set.Ioi 1, ENNReal.ofReal (1 / u) < ⊤ :=
  deepRH_almost_every χ hχ (RH.GRHWire.grhChi_of_everyCharacter h χ hχ) ε hε

end RH.AlmostDeep
