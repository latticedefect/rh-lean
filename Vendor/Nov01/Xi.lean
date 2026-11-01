-- VENDORED from intake/raw/plans_2026-11-01/thesis_xi/Xi.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean @ new-physics d2df593fa; namespaces renamed): the module laid out at Gate A as Plans.Nov01.Xi, minus the
-- declarations frozen in ['Def_RH_Thesis_Xi'], namespaces {'RiemannHypothesis': 'RH.Thesis', 'RHClose': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit24. Do not edit; regenerate.
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Integral.ExpDecay
import Vendor.Nov01.Zeros
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros

/-!
# ξ and its Hadamard layer — statements fixed 2026-07-04 (proof.md)

`ξ(s) = s(s−1)/2 · Λ(s)` completed to an entire function through
Mathlib's `completedRiemannZeta₀` (Λ = Λ₀ − 1/s − 1/(1−s), so
ξ(s) = s(s−1)/2·Λ₀(s) + ½ — no poles anywhere, ξ(0) = ξ(1) = ½).

The Hadamard route to the explicit formula, four steps, every
ingredient in the vendored Mathlib:
1. growth — ‖ξ(s)‖ ≤ exp(C‖s‖·log‖s‖) (Stirling + ζ bounds + the
   functional equation);
2. zero count — Jensen's formula (`MeromorphicOn.circleAverage_log_norm`)
   + growth ⟹ the divisor of ξ on the ball of radius R sums to
   O(R log R);
3. the product over the zeros converges (the `1/Γ` Weierstrass pattern,
   third use);
4. ξ/product = e^{A+Bs} (holomorphic log + Borel–Carathéodory +
   Liouville).
This module fixes the statements of steps 1–2 and the ξ-basics; the
product/log-derivative layer (steps 3–4) is stated after the bench
design in proof.md (task #11).
-/

namespace RH.Thesis.Xi

open Complex




/-- ξ is entire. -/
theorem xi_differentiable_vendored : Differentiable ℂ xi := by
  unfold xi
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).div_const 2).mul
    differentiable_completedZeta₀).add_const _

@[simp] theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

@[simp] theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

/-- Away from the poles of Λ, ξ is `s(s−1)/2·Λ(s)`. -/
theorem xi_eq_completed_vendored {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, xi]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- **The zeros of ξ are exactly the nontrivial zeros of ζ** (Γℝ never
vanishes; ζ's trivial zeros are cancelled; the pole factors are cleared
by `s(s−1)/2`). -/
theorem xi_zero_iff_vendored (ρ : ℂ) : xi ρ = 0 ↔ IsNontrivialZero ρ := by
  unfold IsNontrivialZero
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · constructor
    · intro h
      rw [xi_zero] at h
      norm_num at h
    · rintro ⟨-, h, -⟩
      simp at h
  rcases eq_or_ne ρ 1 with rfl | hρ1
  · constructor
    · intro h
      rw [xi_one] at h
      norm_num at h
    · rintro ⟨-, -, h⟩
      simp at h
  · rw [xi_eq_completed_vendored hρ0 hρ1]
    have hne : (ρ * (ρ - 1) / 2 : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) two_ne_zero
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | hcz
      · exact absurd h1 hne
      · have hζ : riemannZeta ρ = 0 := by
          rw [riemannZeta_def_of_ne_zero hρ0, hcz, zero_div]
        refine ⟨hζ, ?_, ?_⟩
        · by_contra hle
          push_neg at hle
          have hcz' : completedRiemannZeta (1 - ρ) = 0 :=
            (completedRiemannZeta_one_sub ρ).trans hcz
          have h1ρ_ne : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
          have hζ' : riemannZeta (1 - ρ) = 0 := by
            rw [riemannZeta_def_of_ne_zero h1ρ_ne, hcz', zero_div]
          have hre : (1 : ℝ) ≤ (1 - ρ).re := by
            rw [Complex.sub_re, Complex.one_re]
            linarith
          exact riemannZeta_ne_zero_of_one_le_re hre hζ'
        · by_contra hge
          push_neg at hge
          exact riemannZeta_ne_zero_of_one_le_re hge hζ
    · rintro ⟨hζ, hre0, hre1⟩
      have hGne : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
      have hdef := riemannZeta_def_of_ne_zero hρ0
      rw [hζ] at hdef
      have hcz : completedRiemannZeta ρ = 0 :=
        (div_eq_zero_iff.mp hdef.symm).resolve_right hGne
      rw [mul_eq_zero]
      right
      exact hcz

set_option maxHeartbeats 4000000 in
/-- **The strip bound for `Λ₀`** — the `hstrip` residual of `xi_growth_vendored`, proved:
on `−1 < Re s < 2`, `‖s‖ ≥ 2`, in fact `‖completedRiemannZeta₀ s‖` is bounded by a
constant. Route (the typed recipe, proof.md @ 680b0f0): `Λ₀ = mellin f_modif` by
definition, and `hurwitzEvenFEPair 0` is self-dual (`ε = 1`, `k = ½`, `f₀ = g₀ = 1`);
`toStrongFEPair.hasMellin (s/2)` gives the integral identity and integrability in
one; the kernel decay `isBigO_atTop_evenKernel_sub` upgrades to
`‖K(t) − 1‖ ≤ C₁e^{−pt}` for all `t ≥ 1` by a compact max; on `0 < t < 1` the
functional equation `evenKernel_functional_equation` gives
`f_modif t = t^{−1/2}(K(1/t) − 1)`, and `e^{−p/t}` dies against `x²e^{−px} ≤ 2/p²`,
leaving the head integrand `≤ C₁C′·t^{Re s/2 + 1/2} ≤ C₁C′` (uniform on the strip);
`f_modif 1 = 0` at the seam by design. The bound `K` is the SUM of the two majorant
integrals (defined, never evaluated), and `C_C = max 1 (log (max K 1))` works since
`‖s‖·log ‖s‖ ≥ 2 log 2 = log 4 ≥ 1`. Fill provenance: steps 1–3 grinder (commit
f99a015), steps 2/4/5 by hand. -/
theorem completedRiemannZeta₀_growth_on_strip :
    ∃ C_C : ℝ, 0 < C_C ∧ ∀ s : ℂ, -1 < s.re → s.re < 2 → 2 ≤ ‖s‖ →
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_C * ‖s‖ * Real.log ‖s‖) := by
  set P : WeakFEPair ℂ := HurwitzZeta.hurwitzEvenFEPair (0 : UnitAddCircle) with hPdef
  have hPf : ∀ t : ℝ, P.f t = (HurwitzZeta.evenKernel (0:UnitAddCircle) t : ℂ) := by
    intro t; rw [hPdef]; rfl
  have hPf0 : P.f₀ = (1:ℂ) := by rw [hPdef]; exact if_pos rfl
  have hPg0 : P.g₀ = (1:ℂ) := by rw [hPdef]; rfl
  have hPeps : P.ε = (1:ℂ) := by rw [hPdef]; rfl
  have hPk : P.k = (1/2 : ℝ) := by rw [hPdef]; rfl
  obtain ⟨p, hppos, hOd⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub (0 : UnitAddCircle)
  simp only [if_pos rfl] at hOd
  obtain ⟨c, hcpos, hcbound⟩ := Asymptotics.isBigO_iff'.mp hOd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcbound
  set N0 : ℝ := max N 1 with hN0def
  have hN0_ge1 : (1:ℝ) ≤ N0 := le_max_right _ _
  have hN0_geN : N ≤ N0 := le_max_left _ _
  have hcompact : IsCompact (Set.Icc (1:ℝ) N0) := isCompact_Icc
  have hne : (Set.Icc (1:ℝ) N0).Nonempty := ⟨1, Set.mem_Icc.mpr ⟨le_refl 1, hN0_ge1⟩⟩
  have hcont : ContinuousOn
      (fun t : ℝ => ‖(HurwitzZeta.evenKernel (0:UnitAddCircle) t : ℝ) - 1‖ * Real.exp (p * t))
      (Set.Icc (1:ℝ) N0) := by
    have hsub : Set.Icc (1:ℝ) N0 ⊆ Set.Ioi (0:ℝ) := fun t ht => lt_of_lt_of_le one_pos ht.1
    exact (((HurwitzZeta.continuousOn_evenKernel 0).mono hsub).sub continuousOn_const).norm.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨t0, ht0mem, ht0max⟩ := hcompact.exists_isMaxOn hne hcont
  set M : ℝ := ‖(HurwitzZeta.evenKernel (0:UnitAddCircle) t0 : ℝ) - 1‖ * Real.exp (p * t0) with hMdef
  set C₁ : ℝ := max c M with hC1def
  have hC1pos : 0 < C₁ := lt_of_lt_of_le hcpos (le_max_left _ _)
  have hexp1 : ∀ u : ℝ, Real.exp (p * u) * Real.exp (-p * u) = 1 := by
    intro u; rw [← Real.exp_add]; norm_num
  have hC₁ : ∀ t : ℝ, 1 ≤ t →
      ‖(HurwitzZeta.evenKernel (0:UnitAddCircle) t : ℝ) - 1‖ ≤ C₁ * Real.exp (-p * t) := by
    intro t ht
    by_cases htN0 : t ≤ N0
    · have htIcc : t ∈ Set.Icc (1:ℝ) N0 := ⟨ht, htN0⟩
      have hle : ‖(HurwitzZeta.evenKernel (0:UnitAddCircle) t : ℝ) - 1‖ * Real.exp (p * t) ≤ M :=
        ht0max htIcc
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-p * t)).le
      rw [mul_assoc, hexp1 t, mul_one] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right c M) (Real.exp_pos _).le)
    · push_neg at htN0
      have htN : N ≤ t := hN0_geN.trans htN0.le
      have hb := hN t htN
      have hexpnn : ‖Real.exp (-p * t)‖ = Real.exp (-p * t) := Real.norm_of_nonneg (Real.exp_pos _).le
      rw [hexpnn] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left c M) (Real.exp_pos _).le)
  obtain ⟨C', hC'pos, hC'⟩ : ∃ C' : ℝ, 0 < C' ∧ ∀ x : ℝ, 0 ≤ x → x ^ 2 * Real.exp (-p * x) ≤ C' := by
    refine ⟨2 / p ^ 2, by positivity, fun x hx => ?_⟩
    have hpx : (0:ℝ) ≤ p * x := mul_nonneg hppos.le hx
    have h1 := Real.pow_div_factorial_le_exp (p * x) hpx 2
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 2),
        mul_pow, mul_comm (p ^ 2) (x ^ 2)] at h1
    have h5 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-p * x)).le
    rw [mul_assoc (Real.exp (p * x)) 2 (Real.exp (-p * x)), mul_comm (2:ℝ) (Real.exp (-p * x)),
        ← mul_assoc (Real.exp (p * x)) (Real.exp (-p * x)) 2, hexp1 x, one_mul] at h5
    rwa [le_div_iff₀ (show (0:ℝ) < p ^ 2 by positivity), mul_right_comm]
  have hnorm_ge : ∀ t : ℝ, 1 < t → ‖P.f_modif t‖ ≤ C₁ * Real.exp (-p * t) := by
    intro t ht
    have h1 : t ∈ Set.Ioi (1:ℝ) := ht
    have h2 : t ∉ Set.Ioo (0:ℝ) 1 := fun h => absurd h.2 (not_lt.mpr ht.le)
    have hval : P.f_modif t = ((HurwitzZeta.evenKernel (0:UnitAddCircle) t - 1 : ℝ) : ℂ) := by
      unfold WeakFEPair.f_modif
      rw [Pi.add_apply, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero, hPf, hPf0]
      push_cast
      rfl
    rw [hval, Complex.norm_real]
    exact hC₁ t ht.le
  have hnorm_lt : ∀ t : ℝ, 0 < t → t < 1 →
      ‖P.f_modif t‖ ≤ t ^ (-(1/2:ℝ)) * (C₁ * Real.exp (-p / t)) := by
    intro t ht ht1
    have h1 : t ∉ Set.Ioi (1:ℝ) := not_lt.mpr ht1.le
    have h2 : t ∈ Set.Ioo (0:ℝ) 1 := ⟨ht, ht1⟩
    have hval1 : P.f_modif t
        = ((HurwitzZeta.evenKernel (0:UnitAddCircle) t - t ^ (-(1/2:ℝ)) : ℝ) : ℂ) := by
      unfold WeakFEPair.f_modif
      rw [Pi.add_apply, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add,
        hPf, hPg0, hPeps, hPk, smul_eq_mul, one_mul, mul_one]
      push_cast
      rfl
    have hfe : HurwitzZeta.evenKernel (0:UnitAddCircle) t
        = t ^ (-(1/2:ℝ)) * HurwitzZeta.evenKernel (0:UnitAddCircle) (1/t) := by
      rw [HurwitzZeta.evenKernel_functional_equation (0:UnitAddCircle) t,
          ← congrFun HurwitzZeta.evenKernel_eq_cosKernel_of_zero (1/t),
          one_div (t ^ (1/2:ℝ)), Real.rpow_neg ht.le]
    have hval2 : P.f_modif t
        = ((t ^ (-(1/2:ℝ)) * (HurwitzZeta.evenKernel (0:UnitAddCircle) (1/t) - 1) : ℝ) : ℂ) := by
      rw [hval1, hfe, mul_sub, mul_one]
    have hnn : (0:ℝ) ≤ t ^ (-(1/2:ℝ)) := Real.rpow_nonneg ht.le _
    rw [hval2, Complex.norm_real, norm_mul, Real.norm_of_nonneg hnn]
    have ht1' : (1:ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have hb := hC₁ (1/t) ht1'
    rw [neg_mul, mul_one_div, ← neg_div] at hb
    exact mul_le_mul_of_nonneg_left hb hnn
  -- ── Steps 2/4/5 (by hand, ledger 680b0f0): the Mellin identity, the two-band
  -- majorization uniform on the strip, the fold into an explicit constant. ──
  -- The s-independent majorant integral K (defined, not evaluated).
  set K : ℝ := (∫ _t in Set.Ioc (0:ℝ) 1, C₁ * C') +
      ∫ t in Set.Ioi (1:ℝ), C₁ * Real.exp (-p * t) with hKdef
  have hKint1 : MeasureTheory.IntegrableOn (fun _ : ℝ => C₁ * C') (Set.Ioc (0:ℝ) 1) :=
    MeasureTheory.integrableOn_const measure_Ioc_lt_top.ne
  have hKint2 : MeasureTheory.IntegrableOn (fun t : ℝ => C₁ * Real.exp (-p * t))
      (Set.Ioi (1:ℝ)) := (exp_neg_integrableOn_Ioi 1 hppos).const_mul C₁
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    have hz1 : 0 ≤ ∫ _t in Set.Ioc (0:ℝ) 1, C₁ * C' :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity
    have hz2 : 0 ≤ ∫ t in Set.Ioi (1:ℝ), C₁ * Real.exp (-p * t) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
    linarith
  refine ⟨max 1 (Real.log (max K 1)), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun s hm1 h2re hs => ?_⟩
  -- Step 2: the Mellin representation of Λ₀ at s/2 — identity and integrability in one.
  have hmell : HasMellin P.f_modif (s / 2) (P.Λ₀ (s / 2)) := ⟨(P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1, rfl⟩
  have hval : completedRiemannZeta₀ s = P.Λ₀ (s / 2) / 2 := by rw [hPdef]; rfl
  have hwre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
  have hintnorm : MeasureTheory.IntegrableOn
      (fun t : ℝ => ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖) (Set.Ioi (0:ℝ)) := hmell.1.norm
  have hnorm_int : ‖P.Λ₀ (s / 2)‖
      ≤ ∫ t in Set.Ioi (0:ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ :=
    calc ‖P.Λ₀ (s / 2)‖ = ‖mellin P.f_modif (s / 2)‖ := by rw [hmell.2]
      _ ≤ _ := MeasureTheory.norm_integral_le_integral_norm _
  -- Step 4: split at t = 1 (`f_modif 1 = 0` by design) and majorize each band.
  have hsplit : (∫ t in Set.Ioi (0:ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖)
      = (∫ t in Set.Ioc (0:ℝ) 1, ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖)
        + ∫ t in Set.Ioi (1:ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hintnorm.mono_set Set.Ioc_subset_Ioi_self)
        (hintnorm.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hhead : (∫ t in Set.Ioc (0:ℝ) 1, ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖)
      ≤ ∫ _t in Set.Ioc (0:ℝ) 1, C₁ * C' := by
    refine MeasureTheory.setIntegral_mono_on (hintnorm.mono_set Set.Ioc_subset_Ioi_self) hKint1
      measurableSet_Ioc fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · -- the seam t = 1: `f_modif 1 = 0` (the intervals deliberately don't join up)
      have hfm1 : P.f_modif 1 = 0 := by
        unfold WeakFEPair.f_modif
        rw [Pi.add_apply,
          Set.indicator_of_notMem (by simp : (1:ℝ) ∉ Set.Ioi (1:ℝ)),
          Set.indicator_of_notMem (by simp : (1:ℝ) ∉ Set.Ioo (0:ℝ) 1), add_zero]
      rw [← h1] at hfm1
      rw [hfm1, smul_zero, norm_zero]
      positivity
    · have h0 : (0:ℝ) < t := ht.1
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos h0, hwre]
      have hexpb : Real.exp (-p / t) ≤ C' * t ^ 2 := by
        have h := hC' (1/t) (by positivity)
        rw [mul_one_div, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
          div_le_iff₀ (by positivity : (0:ℝ) < t ^ 2)] at h
        exact h
      have hb := hnorm_lt t h0 h1
      calc t ^ (s.re / 2 - 1) * ‖P.f_modif t‖
          ≤ t ^ (s.re / 2 - 1) * (t ^ (-(1/2:ℝ)) * (C₁ * Real.exp (-p / t))) :=
            mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg h0.le _)
        _ ≤ t ^ (s.re / 2 - 1) * (t ^ (-(1/2:ℝ)) * (C₁ * (C' * t ^ 2))) := by
            have hx1 := mul_le_mul_of_nonneg_left hexpb hC1pos.le
            have hx2 := mul_le_mul_of_nonneg_left hx1 (Real.rpow_nonneg h0.le (-(1/2:ℝ)))
            exact mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg h0.le _)
        _ = (C₁ * C') * (t ^ (s.re / 2 - 1) * t ^ (-(1/2:ℝ)) * t ^ (2:ℕ)) := by ring
        _ ≤ C₁ * C' := by
            have hcollect : t ^ (s.re / 2 - 1) * t ^ (-(1/2:ℝ)) * t ^ (2:ℕ)
                = t ^ (s.re / 2 - 1 + -(1/2:ℝ) + 2) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_add h0, ← Real.rpow_add h0]
              norm_num
            rw [hcollect]
            have hle1 : t ^ (s.re / 2 - 1 + -(1/2:ℝ) + 2) ≤ 1 :=
              Real.rpow_le_one h0.le h1.le (by linarith)
            calc (C₁ * C') * t ^ (s.re / 2 - 1 + -(1/2:ℝ) + 2) ≤ (C₁ * C') * 1 :=
                  mul_le_mul_of_nonneg_left hle1 (by positivity)
              _ = C₁ * C' := mul_one _
  have htail : (∫ t in Set.Ioi (1:ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖)
      ≤ ∫ t in Set.Ioi (1:ℝ), C₁ * Real.exp (-p * t) := by
    refine MeasureTheory.setIntegral_mono_on
      (hintnorm.mono_set (Set.Ioi_subset_Ioi zero_le_one)) hKint2
      measurableSet_Ioi fun t ht => ?_
    have h0 : (0:ℝ) < t := lt_trans one_pos ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos h0, hwre]
    have hle1 : t ^ (s.re / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) (by linarith)
    calc t ^ (s.re / 2 - 1) * ‖P.f_modif t‖ ≤ 1 * (C₁ * Real.exp (-p * t)) :=
          mul_le_mul hle1 (hnorm_ge t ht) (norm_nonneg _) one_pos.le
      _ = C₁ * Real.exp (-p * t) := one_mul _
  -- Step 5: fold into the constant.
  have hΛK : ‖P.Λ₀ (s / 2)‖ ≤ K := by
    calc ‖P.Λ₀ (s / 2)‖ ≤ _ := hnorm_int
      _ = _ := hsplit
      _ ≤ (∫ _t in Set.Ioc (0:ℝ) 1, C₁ * C') + ∫ t in Set.Ioi (1:ℝ), C₁ * Real.exp (-p * t) :=
          add_le_add hhead htail
      _ = K := hKdef.symm
  have hK1pos : (0:ℝ) < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfin : ‖completedRiemannZeta₀ s‖ ≤ max K 1 := by
    rw [hval, norm_div]
    have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2n]
    calc ‖P.Λ₀ (s / 2)‖ / 2 ≤ K / 2 := by linarith
      _ ≤ K := half_le_self hK0
      _ ≤ max K 1 := le_max_left _ _
  -- 1 ≤ ‖s‖·log ‖s‖ from ‖s‖ ≥ 2: 2·log 2 = log 4 ≥ 1 since e < 4.
  have hlog4 : (1:ℝ) ≤ 2 * Real.log 2 := by
    have h4 : (1:ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)]
      calc Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        _ ≤ 4 := by norm_num
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hxlx : (1:ℝ) ≤ ‖s‖ * Real.log ‖s‖ := by
    have hl2 : Real.log 2 ≤ Real.log ‖s‖ := Real.log_le_log two_pos hs
    have hl2nn : (0:ℝ) ≤ Real.log 2 := by linarith
    have hmul : 2 * Real.log 2 ≤ ‖s‖ * Real.log ‖s‖ :=
      mul_le_mul hs hl2 hl2nn (norm_nonneg s)
    linarith
  calc ‖completedRiemannZeta₀ s‖ ≤ max K 1 := hfin
    _ = Real.exp (Real.log (max K 1)) := (Real.exp_log hK1pos).symm
    _ ≤ Real.exp (max 1 (Real.log (max K 1)) * ‖s‖ * Real.log ‖s‖) := by
        apply Real.exp_le_exp.mpr
        have hCC0 : (0:ℝ) ≤ max 1 (Real.log (max K 1)) :=
          le_trans zero_le_one (le_max_left _ _)
        calc Real.log (max K 1) ≤ max 1 (Real.log (max K 1)) := le_max_right _ _
          _ = max 1 (Real.log (max K 1)) * 1 := (mul_one _).symm
          _ ≤ max 1 (Real.log (max K 1)) * (‖s‖ * Real.log ‖s‖) :=
              mul_le_mul_of_nonneg_left hxlx hCC0
          _ = max 1 (Real.log (max K 1)) * ‖s‖ * Real.log ‖s‖ := (mul_assoc _ _ _).symm

/-- **Step 1 — order-one growth**: `‖ξ(s)‖ ≤ exp(C·‖s‖·log ‖s‖)` for
`‖s‖ ≥ 2`. Assembly: Stirling for Γ (Mathlib), `‖ζ‖` bounded on
`Re ≥ 2`, the functional equation `completedRiemannZeta₀_one_sub` to
reflect, and the maximum principle (Phragmén–Lindelöf not required at
this exponent). -/
theorem xi_growth_vendored :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖xi s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) :=
  set_option maxHeartbeats 4000000 in by
  -- n! ≤ n^n
  have hfact : ∀ n : ℕ, (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [Nat.factorial_succ]
      push_cast
      calc ((k:ℝ)+1) * (Nat.factorial k : ℝ) ≤ ((k:ℝ)+1) * (k:ℝ)^k := by
              apply mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ ((k:ℝ)+1) * ((k:ℝ)+1)^k := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply pow_le_pow_left₀ (by positivity) (by linarith)
        _ = ((k:ℝ)+1)^(k+1) := by ring
  -- Gamma ≤ 1 on [1,2], via convexity and Gamma(1) = Gamma(2) = 1
  have hgamma12 : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → Real.Gamma x ≤ 1 := by
    intro x hx1 hx2
    have hconv := Real.convexOn_Gamma
    have h1 : (1:ℝ) ∈ Set.Ioi (0:ℝ) := by norm_num
    have h2 : (2:ℝ) ∈ Set.Ioi (0:ℝ) := by norm_num
    have ha : (0:ℝ) ≤ 2 - x := by linarith
    have hb : (0:ℝ) ≤ x - 1 := by linarith
    have hab : (2 - x) + (x - 1) = 1 := by ring
    have hthis := hconv.2 h1 h2 ha hb hab
    simp only [smul_eq_mul] at hthis
    have hxeq : (2 - x) * 1 + (x - 1) * 2 = x := by ring
    rw [hxeq] at hthis
    rw [Real.Gamma_one, Real.Gamma_two] at hthis
    linarith [hthis]
  -- Real Gamma order-1 bound: Gamma(x) ≤ exp(4 x log x) for x ≥ 1. [1,2] is tight via
  -- convexity (needed since log x → 0 there); [2,∞) via ceiling + factorial ≤ n^n.
  have hgammareal : ∀ x : ℝ, 1 ≤ x → Real.Gamma x ≤ Real.exp (4 * x * Real.log x) := by
    intro x hx1
    by_cases hx2 : x ≤ 2
    · have hg1 : Real.Gamma x ≤ 1 := hgamma12 x hx1 hx2
      have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
      calc Real.Gamma x ≤ 1 := hg1
        _ ≤ Real.exp (4 * x * Real.log x) := by
            rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
            apply Real.exp_le_exp.mpr
            positivity
    · push_neg at hx2
      have hx2' := hx2.le
      have hxn : x ≤ (⌈x⌉₊:ℝ) := Nat.le_ceil x
      have hn2 : (2:ℝ) ≤ (⌈x⌉₊:ℝ) := le_trans hx2' hxn
      have hmono : Real.Gamma x ≤ Real.Gamma (⌈x⌉₊:ℝ) :=
        Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hx2') (Set.mem_Ici.mpr hn2) hxn
      have hn2' : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hn2
      obtain ⟨m, hm⟩ : ∃ m:ℕ, ⌈x⌉₊ = m+1 := ⟨⌈x⌉₊-1, by omega⟩
      have hgam_eq : Real.Gamma (⌈x⌉₊:ℝ) = (Nat.factorial m : ℝ) := by
        rw [hm]; push_cast; exact Real.Gamma_nat_eq_factorial m
      have hfact_m : (Nat.factorial m : ℝ) ≤ (m:ℝ)^m := hfact m
      have hnx : (⌈x⌉₊:ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      have hm_le_2x : (m:ℝ) ≤ 2*x := by
        have hm_le_ceil : (m:ℝ) ≤ (⌈x⌉₊:ℝ) := by rw [hm]; push_cast; linarith
        linarith
      have hm_nonneg : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      have h2x_pos : (0:ℝ) < 2*x := by linarith
      have step1 : (m:ℝ)^m ≤ (2*x)^m := pow_le_pow_left₀ hm_nonneg hm_le_2x m
      have step2 : (2*x:ℝ)^m ≤ (2*x)^(2*x) := by
        rw [← Real.rpow_natCast (2*x) m]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith) hm_le_2x
      have hchain : Real.Gamma x ≤ (2*x)^(2*x) := by
        calc Real.Gamma x ≤ Real.Gamma (⌈x⌉₊:ℝ) := hmono
          _ = (Nat.factorial m :ℝ) := hgam_eq
          _ ≤ (m:ℝ)^m := hfact_m
          _ ≤ (2*x)^m := step1
          _ ≤ (2*x)^(2*x) := step2
      rw [Real.rpow_def_of_pos h2x_pos] at hchain
      have hlog2x : Real.log (2*x) = Real.log 2 + Real.log x :=
        Real.log_mul (by norm_num) (by linarith)
      have hlog2_le_logx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      calc Real.Gamma x ≤ Real.exp (Real.log (2*x) * (2*x)) := hchain
        _ ≤ Real.exp (4 * x * Real.log x) := by
            apply Real.exp_le_exp.mpr
            rw [hlog2x]
            nlinarith [hlog2_le_logx]
  -- Complex Gamma norm ≤ real Gamma of the real part, via Euler's integral (drops the phase).
  have hgammacplx : ∀ z : ℂ, 0 < z.re → ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
    intro z hz
    rw [Complex.Gamma_eq_integral hz]
    simp only [Complex.GammaIntegral]
    have hcong : ∀ x ∈ Set.Ioi (0:ℝ), ‖(↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖
        = Real.exp (-x) * x ^ (z.re - 1) := by
      intro x hx
      rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      congr 1
      exact abs_of_pos (Real.exp_pos _)
    calc ‖∫ x in Set.Ioi (0:ℝ), (↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖
        ≤ ∫ x in Set.Ioi (0:ℝ), ‖(↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * x ^ (z.re - 1) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcong
      _ = Real.Gamma z.re := (Real.Gamma_eq_integral hz).symm
  -- π^(-s/2) has norm ≤ 1 when Re s ≥ 0 (also drops the phase, depends only on Re s).
  have hpibound : ∀ s : ℂ, 0 ≤ s.re → ‖(Real.pi:ℂ)^(-s/2)‖ ≤ 1 := by
    intro s hs
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) Real.two_le_pi)
    simp
    linarith
  -- generic helpers for folding constants/sums into a single exponential
  have hK_le_exp : ∀ K : ℝ, K ≤ Real.exp K := fun K => by linarith [Real.add_one_le_exp K]
  have hexp_add : ∀ f K : ℝ, 0 ≤ f → 0 ≤ K → Real.exp f + Real.exp K ≤ Real.exp (f + K + 1) := by
    intro f K hf hK
    have h2e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h1 : Real.exp f ≤ Real.exp (f+K) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp K ≤ Real.exp (f+K) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp f + Real.exp K ≤ Real.exp (f+K) + Real.exp (f+K) := by linarith
      _ = 2 * Real.exp (f+K) := by ring
      _ ≤ Real.exp 1 * Real.exp (f+K) := by
            apply mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (f+K+1) := by rw [← Real.exp_add]; ring_nf
  -- riemannZeta bounded on Re s ≥ 2 by the (fixed) tail of the p = 2 Dirichlet series
  obtain ⟨Z, hZpos, hzetabound⟩ :
      ∃ Z : ℝ, 0 < Z ∧ ∀ s : ℂ, 2 ≤ s.re → ‖riemannZeta s‖ ≤ Z := by
    refine ⟨1 + ∑' n : ℕ, (1:ℝ)/(n:ℝ)^(2:ℝ), by positivity, fun s hs => ?_⟩
    have hs1 : (1:ℝ) < s.re := by linarith
    have hsne : s ≠ 0 := by
      intro h; rw [h] at hs1; norm_num at hs1
    rw [zeta_eq_tsum_one_div_nat_cpow hs1]
    have hsummable_bound : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^(2:ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hsummable_target : Summable (fun n : ℕ => ‖(1:ℂ)/(n:ℂ)^s‖) := by
      have hb : Summable (fun n : ℕ => (1:ℂ)/(n:ℂ)^s) := Complex.summable_one_div_nat_cpow.mpr hs1
      exact hb.norm
    have hnormtsum := norm_tsum_le_tsum_norm hsummable_target
    have hcompare : (∑' n : ℕ, ‖(1:ℂ)/(n:ℂ)^s‖) ≤ ∑' n : ℕ, (1:ℝ)/(n:ℝ)^(2:ℝ) := by
      apply Summable.tsum_le_tsum _ hsummable_target hsummable_bound
      intro n
      rcases eq_or_ne n 0 with hn0 | hn0
      · simp [hn0, hsne]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hnpos]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by
          have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnpos
          linarith) hs
    linarith [hnormtsum, hcompare]
  -- Region A: Re s ≥ 2, via Λ = π^(-s/2) Γ(s/2) ζ(s) and the bounds above
  obtain ⟨C_A, hC_Apos, hregionA⟩ :
      ∃ C_A : ℝ, 0 < C_A ∧ ∀ s : ℂ, 2 ≤ s.re →
        ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_A * s.re * Real.log s.re) := by
    refine ⟨2+(Z+5/2)/(2*Real.log 2), by positivity, fun s hs => ?_⟩
    have hs1 : (1:ℝ) < s.re := by linarith
    have hzeta_id : completedRiemannZeta s
        = (Real.pi:ℂ)^(-s/2) * Complex.Gamma (s/2) * riemannZeta s := by
      rw [completedZeta_eq_tsum_of_one_lt_re hs1, zeta_eq_tsum_one_div_nat_cpow hs1]
    have hpi_le : ‖(Real.pi:ℂ)^(-s/2)‖ ≤ 1 := hpibound s (by linarith)
    have hre_eq : (s/2).re = s.re/2 := by simp
    have hgam_le : ‖Complex.Gamma (s/2)‖ ≤ Real.Gamma (s.re/2) := by
      have h := hgammacplx (s/2) (by rw [hre_eq]; linarith)
      rwa [hre_eq] at h
    have hgam_le2 : Real.Gamma (s.re/2) ≤ Real.exp (4*(s.re/2)*Real.log (s.re/2)) :=
      hgammareal (s.re/2) (by linarith)
    have hzeta_le : ‖riemannZeta s‖ ≤ Z := hzetabound s hs
    have hcz_bound : ‖completedRiemannZeta s‖ ≤ 1 * Real.exp (4*(s.re/2)*Real.log (s.re/2)) * Z := by
      rw [hzeta_id, norm_mul, norm_mul]
      gcongr
      exact hgam_le.trans hgam_le2
    have hlog_mono : Real.log (s.re/2) ≤ Real.log s.re :=
      Real.log_le_log (by linarith) (by linarith)
    have hcz_bound2 : ‖completedRiemannZeta s‖ ≤ Z * Real.exp (2*s.re*Real.log s.re) := by
      calc ‖completedRiemannZeta s‖ ≤ 1 * Real.exp (4*(s.re/2)*Real.log (s.re/2)) * Z := hcz_bound
        _ = Z * Real.exp (2*s.re*Real.log (s.re/2)) := by rw [one_mul]; ring_nf
        _ ≤ Z * Real.exp (2*s.re*Real.log s.re) := by
            gcongr
    have hlam0' : completedRiemannZeta₀ s = completedRiemannZeta s + 1/s + 1/(1-s) := by
      have heq := completedRiemannZeta_eq s
      rw [heq]; ring
    have hs_norm_ge : (2:ℝ) ≤ ‖s‖ := le_trans hs (Complex.re_le_norm s)
    have h1s_norm_ge : (1:ℝ) ≤ ‖(1:ℂ) - s‖ := by
      have h := norm_sub_norm_le s (1:ℂ)
      rw [norm_one] at h
      rw [show (1:ℂ)-s = -(s-1) by ring, norm_neg]
      linarith
    have h1 : ‖(1:ℂ)/s‖ = 1/‖s‖ := by rw [norm_div, norm_one]
    have h2 : ‖(1:ℂ)/(1-s)‖ = 1/‖(1:ℂ)-s‖ := by rw [norm_div, norm_one]
    have hlam0_bound : ‖completedRiemannZeta₀ s‖
        ≤ ‖completedRiemannZeta s‖ + 1/‖s‖ + 1/‖(1:ℂ)-s‖ := by
      rw [hlam0', ← h1, ← h2]
      exact norm_add₃_le
    have hsmall1 : 1/‖s‖ ≤ (1:ℝ)/2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith) hs_norm_ge
    have hsmall2 : 1/‖(1:ℂ)-s‖ ≤ (1:ℝ) := by
      rw [div_le_one (by linarith)]; exact h1s_norm_ge
    have hfinal1 : ‖completedRiemannZeta₀ s‖ ≤ Z * Real.exp (2*s.re*Real.log s.re) + 3/2 := by
      calc ‖completedRiemannZeta₀ s‖
          ≤ ‖completedRiemannZeta s‖ + 1/‖s‖ + 1/‖(1:ℂ)-s‖ := hlam0_bound
        _ ≤ Z * Real.exp (2*s.re*Real.log s.re) + 1/2 + 1 := by
            gcongr
        _ = Z * Real.exp (2*s.re*Real.log s.re) + 3/2 := by ring
    have hZexp : Z * Real.exp (2*s.re*Real.log s.re) ≤ Real.exp (Z + 2*s.re*Real.log s.re) := by
      calc Z * Real.exp (2*s.re*Real.log s.re)
          ≤ Real.exp Z * Real.exp (2*s.re*Real.log s.re) := by
            gcongr
            exact hK_le_exp Z
        _ = Real.exp (Z + 2*s.re*Real.log s.re) := (Real.exp_add _ _).symm
    have hfinal2 : ‖completedRiemannZeta₀ s‖
        ≤ Real.exp (Z + 2*s.re*Real.log s.re) + Real.exp (3/2) := by
      calc ‖completedRiemannZeta₀ s‖ ≤ Z * Real.exp (2*s.re*Real.log s.re) + 3/2 := hfinal1
        _ ≤ Real.exp (Z + 2*s.re*Real.log s.re) + Real.exp (3/2) := by
            gcongr
            exact hK_le_exp (3/2)
    have hlogsre_nonneg : (0:ℝ) ≤ Real.log s.re := Real.log_nonneg (by linarith)
    have hfinal3 : ‖completedRiemannZeta₀ s‖
        ≤ Real.exp ((Z + 2*s.re*Real.log s.re) + (3/2) + 1) := by
      apply hfinal2.trans
      apply hexp_add
      · nlinarith [hZpos.le]
      · norm_num
    have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hsre_log_ge : 2 * Real.log 2 ≤ s.re * Real.log s.re := by
      have h1' : (2:ℝ) ≤ s.re := hs
      have h2' : Real.log 2 ≤ Real.log s.re := Real.log_le_log (by norm_num) hs
      have h3' : (0:ℝ) ≤ Real.log 2 := hlog2pos.le
      nlinarith
    have hZ52_bound : Z + 5/2 ≤ (Z+5/2)/(2*Real.log 2) * (s.re * Real.log s.re) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [hsre_log_ge, hZpos]
    calc ‖completedRiemannZeta₀ s‖
        ≤ Real.exp ((Z + 2*s.re*Real.log s.re) + (3/2) + 1) := hfinal3
      _ = Real.exp (2*s.re*Real.log s.re + (Z + 5/2)) := by ring_nf
      _ ≤ Real.exp ((2+(Z+5/2)/(2*Real.log 2)) * s.re * Real.log s.re) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hZ52_bound]
  -- Drop the machinery used only to build region A: keeps later `linarith`/`nlinarith`/`simp`
  -- calls from choking on an ever-growing local context (this is a large flat proof).
  clear hfact hgamma12 hgammareal hgammacplx hpibound hzetabound hZpos Z
  -- Region B: Re s ≤ -1, via the functional equation Λ₀(s) = Λ₀(1-s) reducing to region A
  have hregionB : ∀ s : ℂ, s.re ≤ -1 → 2 ≤ ‖s‖ →
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp ((4*C_A) * ‖s‖ * Real.log ‖s‖) := by
    intro s hsre hsnorm
    have hrefl : completedRiemannZeta₀ s = completedRiemannZeta₀ (1 - s) := by
      have h := completedRiemannZeta₀_one_sub (1 - s)
      simpa using h
    have hre1s : (2:ℝ) ≤ (1-s).re := by simp; linarith
    have hbound1 : ‖completedRiemannZeta₀ (1-s)‖
        ≤ Real.exp (C_A * (1-s).re * Real.log (1-s).re) := hregionA (1-s) hre1s
    rw [hrefl]
    have hX_le : (1-s).re ≤ 2 * ‖s‖ := by
      have h1 : (1-s).re ≤ ‖(1:ℂ)-s‖ := Complex.re_le_norm _
      have h2 : ‖(1:ℂ)-s‖ ≤ 1 + ‖s‖ := by
        calc ‖(1:ℂ)-s‖ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_sub_le _ _
          _ = 1 + ‖s‖ := by rw [norm_one]
      linarith
    have hXpos : (2:ℝ) ≤ (1-s).re := hre1s
    have hYpos : (2:ℝ) ≤ ‖s‖ := hsnorm
    have hlogX_le : Real.log (1-s).re ≤ Real.log (2 * ‖s‖) :=
      Real.log_le_log (by linarith) hX_le
    have hlog2Y : Real.log (2*‖s‖) = Real.log 2 + Real.log ‖s‖ :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog2_le : Real.log 2 ≤ Real.log ‖s‖ := Real.log_le_log (by norm_num) hYpos
    have hlogY_nonneg : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
    have hXlogX_le : (1-s).re * Real.log (1-s).re ≤ 4 * ‖s‖ * Real.log ‖s‖ := by
      have step1 : (1-s).re * Real.log (1-s).re ≤ (2*‖s‖) * Real.log (2*‖s‖) := by
        apply mul_le_mul hX_le hlogX_le (Real.log_nonneg (by linarith)) (by linarith)
      have step2 : (2*‖s‖) * Real.log (2*‖s‖) ≤ 4 * ‖s‖ * Real.log ‖s‖ := by
        rw [hlog2Y]
        nlinarith
      linarith
    calc ‖completedRiemannZeta₀ (1-s)‖ ≤ Real.exp (C_A * (1-s).re * Real.log (1-s).re) := hbound1
      _ ≤ Real.exp (C_A * (4 * ‖s‖ * Real.log ‖s‖)) := by
          apply Real.exp_le_exp.mpr
          have hmm := mul_le_mul_of_nonneg_left hXlogX_le hC_Apos.le
          nlinarith [hmm]
      _ = Real.exp (4*C_A * ‖s‖ * Real.log ‖s‖) := by ring_nf
  -- Region C — the bounded strip −1 < Re s < 2 (‖s‖ ≥ 2, so |Im s| is what's large here).
  -- Neither tool above reaches it: the Dirichlet series for ζ needs Re s > 1, and the
  -- reflection in region B only ever lands back at Re ≥ 2, never closing this middle band.
  -- What's needed is a genuine vertical-growth bound for Λ (or ζ) on a fixed strip — the
  -- classical route is a convexity/Phragmén–Lindelöf bound, or unfolding
  -- `WeakFEPair.Λ₀ = mellin f_modif` (`Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean`)
  -- directly against the kernel decay (`isBigO_atTop_evenKernel_sub` /
  -- `isBigO_atTop_cosKernel_sub` in `HurwitzZetaEven.lean`); Mathlib has no packaged lemma
  -- for either — so it is proved above as `completedRiemannZeta₀_growth_on_strip`
  -- (Λ₀ = mellin f_modif against the kernel decay, two-band majorization; agent
  -- steps 1–3 at f99a015, steps 2/4/5 by hand from the ledger recipe @ 680b0f0).
  have hstrip : ∃ C_C : ℝ, 0 < C_C ∧ ∀ s : ℂ, -1 < s.re → s.re < 2 → 2 ≤ ‖s‖ →
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_C * ‖s‖ * Real.log ‖s‖) :=
    completedRiemannZeta₀_growth_on_strip
  obtain ⟨C_C, hC_Cpos, hstripbound⟩ := hstrip
  -- Combine regions A, B, C into one bound for Λ₀ valid for every s with ‖s‖ ≥ 2
  obtain ⟨C_L, hC_Lpos, hLam0bound⟩ :
      ∃ C_L : ℝ, 0 < C_L ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
        ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_L * ‖s‖ * Real.log ‖s‖) := by
    refine ⟨max C_A (max (4*C_A) C_C), by positivity, fun s hs => ?_⟩
    by_cases h2 : 2 ≤ s.re
    · have hb1 := hregionA s h2
      have hsre_le : s.re ≤ ‖s‖ := Complex.re_le_norm s
      have hlogmono : Real.log s.re ≤ Real.log ‖s‖ := Real.log_le_log (by linarith) hsre_le
      have hlognn : (0:ℝ) ≤ Real.log s.re := Real.log_nonneg (by linarith)
      have hstep : s.re * Real.log s.re ≤ ‖s‖ * Real.log ‖s‖ :=
        mul_le_mul hsre_le hlogmono hlognn (by linarith)
      calc ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_A * s.re * Real.log s.re) := hb1
        _ ≤ Real.exp (max C_A (max (4*C_A) C_C) * ‖s‖ * Real.log ‖s‖) := by
            apply Real.exp_le_exp.mpr
            have h1 : C_A ≤ max C_A (max (4*C_A) C_C) := le_max_left _ _
            have h2' : (0:ℝ) ≤ s.re * Real.log s.re := by positivity
            nlinarith [mul_le_mul h1 hstep h2' (le_trans hC_Apos.le h1)]
    · push_neg at h2
      by_cases hm1 : s.re ≤ -1
      · have hb2 := hregionB s hm1 hs
        calc ‖completedRiemannZeta₀ s‖ ≤ Real.exp ((4*C_A) * ‖s‖ * Real.log ‖s‖) := hb2
          _ ≤ Real.exp (max C_A (max (4*C_A) C_C) * ‖s‖ * Real.log ‖s‖) := by
              apply Real.exp_le_exp.mpr
              have h1 : (4*C_A) ≤ max C_A (max (4*C_A) C_C) :=
                le_trans (le_max_left _ _) (le_max_right _ _)
              have hlogY_nonneg : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
              nlinarith [mul_le_mul_of_nonneg_right h1
                (mul_nonneg (by linarith : (0:ℝ) ≤ ‖s‖) hlogY_nonneg)]
      · push_neg at hm1
        have hb3 := hstripbound s hm1 h2 hs
        calc ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_C * ‖s‖ * Real.log ‖s‖) := hb3
          _ ≤ Real.exp (max C_A (max (4*C_A) C_C) * ‖s‖ * Real.log ‖s‖) := by
              apply Real.exp_le_exp.mpr
              have h1 : C_C ≤ max C_A (max (4*C_A) C_C) :=
                le_trans (le_max_right _ _) (le_max_right _ _)
              have hlogY_nonneg : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
              nlinarith [mul_le_mul_of_nonneg_right h1
                (mul_nonneg (by linarith : (0:ℝ) ≤ ‖s‖) hlogY_nonneg)]
  -- Drop the region A/B/C machinery now that it is baked into `hLam0bound`; same reason
  -- as the earlier `clear` — keep the local context small for the automation below.
  clear hregionA hregionB hstripbound hC_Apos hC_Cpos C_A C_C
  -- Final step: unwind xi = s(s-1)/2 · Λ₀ + 1/2 into the claimed bound
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + C_L) + (5/2)/(2*Real.log 2), by positivity, fun s hs => ?_⟩
  have hxpos : (0:ℝ) < ‖s‖ := by linarith only [hs]
  have hlogY_nonneg : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith only [hs])
  have hYlogY_nonneg : (0:ℝ) ≤ ‖s‖ * Real.log ‖s‖ := mul_nonneg hxpos.le hlogY_nonneg
  have hs1_le : ‖s - 1‖ ≤ 2 * ‖s‖ := by
    calc ‖s-1‖ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by rw [norm_one]
      _ ≤ 2 * ‖s‖ := by linarith only [hs]
  have hpoly : ‖s‖ * ‖s-1‖ / 2 ≤ Real.exp (‖s‖ * Real.log ‖s‖) := by
    calc ‖s‖ * ‖s-1‖ / 2 ≤ ‖s‖ * (2*‖s‖) / 2 := by gcongr
      _ = Real.exp (2 * Real.log ‖s‖) := by
          rw [show (2:ℝ) * Real.log ‖s‖ = Real.log ‖s‖ + Real.log ‖s‖ by ring,
              Real.exp_add, Real.exp_log hxpos]
          ring
      _ ≤ Real.exp (‖s‖ * Real.log ‖s‖) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right hs hlogY_nonneg
  have hxi_le : ‖xi s‖ ≤ ‖s‖ * ‖s-1‖ / 2 * ‖completedRiemannZeta₀ s‖ + 1/2 := by
    unfold xi
    calc ‖s * (s-1)/2 * completedRiemannZeta₀ s + 1/2‖
        ≤ ‖s*(s-1)/2 * completedRiemannZeta₀ s‖ + ‖(1:ℂ)/2‖ := norm_add_le _ _
      _ = ‖s‖ * ‖s-1‖ / 2 * ‖completedRiemannZeta₀ s‖ + 1/2 := by
          rw [norm_mul, norm_div, norm_mul, norm_div, norm_one]
          norm_num
  have hLam0s := hLam0bound s hs
  have hcomb1 : ‖s‖ * ‖s-1‖ / 2 * ‖completedRiemannZeta₀ s‖
      ≤ Real.exp (‖s‖ * Real.log ‖s‖) * Real.exp (C_L * ‖s‖ * Real.log ‖s‖) := by
    apply mul_le_mul hpoly hLam0s (norm_nonneg _) (Real.exp_pos _).le
  have hcomb2 : Real.exp (‖s‖ * Real.log ‖s‖) * Real.exp (C_L * ‖s‖ * Real.log ‖s‖)
      = Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖) := by
    rw [← Real.exp_add]; ring_nf
  have hfinal1 : ‖xi s‖ ≤ Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖) + 1/2 := by
    calc ‖xi s‖ ≤ ‖s‖ * ‖s-1‖ / 2 * ‖completedRiemannZeta₀ s‖ + 1/2 := hxi_le
      _ ≤ Real.exp (‖s‖ * Real.log ‖s‖) * Real.exp (C_L * ‖s‖ * Real.log ‖s‖) + 1/2 := by
          linarith only [hcomb1]
      _ = Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖) + 1/2 := by rw [hcomb2]
  clear hxi_le hcomb1 hcomb2 hLam0s hpoly hs1_le
  have hfinal2 : ‖xi s‖ ≤ Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖) + Real.exp (3/2) := by
    have h32 : (1:ℝ)/2 ≤ Real.exp (3/2) := by
      linarith only [hK_le_exp (3/2 : ℝ)]
    linarith only [hfinal1, h32]
  have hfinal3 : ‖xi s‖ ≤ Real.exp (((1+C_L) * ‖s‖ * Real.log ‖s‖) + (3/2) + 1) := by
    apply hfinal2.trans
    apply hexp_add
    · positivity
    · norm_num
  clear hfinal1 hfinal2
  have hsre_log_ge : 2 * Real.log 2 ≤ ‖s‖ * Real.log ‖s‖ := by
    have h2' : Real.log 2 ≤ Real.log ‖s‖ := Real.log_le_log (by norm_num) hs
    exact mul_le_mul hs h2' hlog2pos.le hxpos.le
  have hscale : (5/2 : ℝ) ≤ (5/2)/(2*Real.log 2) * (‖s‖ * Real.log ‖s‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hsre_log_ge (by norm_num)
  calc ‖xi s‖ ≤ Real.exp (((1+C_L) * ‖s‖ * Real.log ‖s‖) + (3/2) + 1) := hfinal3
    _ = Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖ + 5/2) := by ring_nf
    _ ≤ Real.exp (((1+C_L) + (5/2)/(2*Real.log 2)) * ‖s‖ * Real.log ‖s‖) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hscale]

/-- **Step 2 — the zero count from Jensen**: given the growth bound,
the divisor of ξ on the ball of radius R sums to `O(R log R)`.
Stated hypothesis-form so it composes with `xi_growth_vendored` and is provable
now from `MeromorphicOn.circleAverage_log_norm` alone: Jensen turns the
circle average of `log ‖ξ‖` (≤ C·2R·log(2R) by growth at radius 2R)
against `ξ(0) = ½` into the divisor sum weighted by `log(2R/‖u‖) ≥ log 2`
on `‖u‖ ≤ R`. -/
theorem xi_zeroCount_of_growth_vendored
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖xi s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := hgrowth
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 * C₀ + 1/2) / Real.log 2, div_pos (by linarith) hlog2, fun R hR => ?_⟩
  have hRpos : (0:ℝ) < R := by linarith
  have hR2pos : (0:ℝ) < 2 * R := by linarith
  have hR2ne : (2 * R : ℝ) ≠ 0 := ne_of_gt hR2pos
  have habs2R : |(2 * R : ℝ)| = 2 * R := abs_of_pos hR2pos
  -- `xi` is entire, hence analytic (and meromorphic) on every set whatsoever.
  have hxiAnalyticAll : ∀ s : Set ℂ, AnalyticOnNhd ℂ xi s :=
    fun s z _ => xi_differentiable_vendored.analyticAt z
  -- Jensen's formula at center `0`, radius `2R`.
  have hJensen := MeromorphicOn.circleAverage_log_norm hR2ne
    (hxiAnalyticAll (Metric.closedBall (0:ℂ) |2 * R|)).meromorphicOn
  rw [habs2R] at hJensen
  -- The trailing coefficient of `xi` at `0` is `xi 0 = 1/2`.
  have hxi0ne : xi 0 ≠ 0 := by rw [xi_zero]; norm_num
  have htrailing : meromorphicTrailingCoeffAt xi 0 = xi 0 :=
    (xi_differentiable_vendored.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero hxi0ne
  rw [htrailing, xi_zero] at hJensen
  have hlog_half : Real.log ‖(1/2 : ℂ)‖ = -Real.log 2 := by
    have hxi0norm : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
    rw [hxi0norm, one_div, Real.log_inv]
  rw [hlog_half] at hJensen
  -- Fold the two "removed point" terms of Jensen's formula into one finsum, matching
  -- `countingFunction_finsum_eq_finsum_add` run backwards.
  set D : ℂ → ℤ := ⇑(MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) (2 * R))) with hDdef
  have hDfin : (Function.support D).Finite :=
    (MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) (2 * R))).finiteSupport
      (isCompact_closedBall 0 (2 * R))
  have hCount := countingFunction_finsum_eq_finsum_add (c := (0:ℂ)) (R := 2 * R) (D := D)
    hR2ne hDfin
  simp only [zero_sub, norm_neg] at hJensen hCount
  rw [← hCount] at hJensen
  -- hJensen : Real.circleAverage (fun x => Real.log ‖xi x‖) 0 (2 * R)
  --   = (∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖)) + (-Real.log 2)
  -- The growth bound, transported to the circle of radius `2R`.
  have hgrowthCircle : Real.circleAverage (fun x => Real.log ‖xi x‖) 0 (2 * R)
      ≤ C₀ * (2 * R) * Real.log (2 * R) := by
    apply Real.circleAverage_mono_on_of_le_circle
    · exact circleIntegrable_log_norm_meromorphicOn
        (hxiAnalyticAll (Metric.sphere (0:ℂ) |2 * R|)).meromorphicOn
    · intro x hx
      simp only [Metric.mem_sphere, Complex.dist_eq, sub_zero, habs2R] at hx
      have hxnorm : (2:ℝ) ≤ ‖x‖ := by rw [hx]; linarith
      have hbound := hC₀ x hxnorm
      rw [hx] at hbound
      rcases eq_or_lt_of_le (norm_nonneg (xi x)) with heq | hpos
      · rw [← heq, Real.log_zero]
        have hlog2Rnn : (0:ℝ) ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
        exact mul_nonneg (mul_nonneg hC₀pos.le hR2pos.le) hlog2Rnn
      · calc Real.log ‖xi x‖
            ≤ Real.log (Real.exp (C₀ * (2 * R) * Real.log (2 * R))) :=
              Real.log_le_log hpos hbound
          _ = C₀ * (2 * R) * Real.log (2 * R) := Real.log_exp _
  have hSumBound : (∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖))
      ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := by
    linarith [hJensen, hgrowthCircle]
  -- `D` is nonnegative: `xi` is entire, so its divisor never dips negative.
  have hDnonneg : ∀ u : ℂ, (0:ℤ) ≤ D u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (hxiAnalyticAll (Metric.closedBall (0:ℂ) (2 * R))) u
  -- The divisor on the small ball is the restriction of the divisor on the big ball.
  have hrestrict : (MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) (2 * R))).restrict
      (Metric.closedBall_subset_closedBall (show R ≤ 2 * R by linarith))
        = MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R) :=
    MeromorphicOn.divisor_restrict (hxiAnalyticAll (Metric.closedBall (0:ℂ) (2 * R))).meromorphicOn
      (Metric.closedBall_subset_closedBall (show R ≤ 2 * R by linarith))
  -- Pointwise domination: each zero at `‖u‖ ≤ R` contributes at least `log 2` per unit of
  -- multiplicity to the Jensen sum on the `2R`-ball; zeros further out contribute `≥ 0`.
  have hpointwise : ∀ u : ℂ,
      Real.log 2 * ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ)
        ≤ (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) := by
    intro u
    have hDu_nonneg : (0:ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDnonneg u
    by_cases hu : ‖u‖ ≤ R
    · have huR : u ∈ Metric.closedBall (0:ℂ) R := by simpa using hu
      have heqD : ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ) = (D u : ℝ) := by
        rw [← hrestrict, Function.locallyFinsuppWithin.restrict_apply]
        simp [huR, hDdef]
      rw [heqD]
      have hloguleR : Real.log ‖u‖ ≤ Real.log R := by
        rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
        · rw [← h0, Real.log_zero]
          linarith [Real.log_nonneg (show (1:ℝ) ≤ R by linarith)]
        · exact Real.log_le_log h0 hu
      have hsplit : Real.log (2 * R) = Real.log 2 + Real.log R :=
        Real.log_mul (by norm_num) (by linarith)
      have hge : Real.log 2 ≤ Real.log (2 * R) - Real.log ‖u‖ := by
        rw [hsplit]; linarith [hloguleR]
      calc Real.log 2 * (D u : ℝ)
          ≤ (Real.log (2 * R) - Real.log ‖u‖) * (D u : ℝ) :=
            mul_le_mul_of_nonneg_right hge hDu_nonneg
        _ = (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) := mul_comm _ _
    · push_neg at hu
      have huR : u ∉ Metric.closedBall (0:ℂ) R := by simpa using hu
      have heq0 : ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ) = 0 := by
        rw [(MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)).apply_eq_zero_of_notMem huR]
        norm_num
      rw [heq0, mul_zero]
      by_cases hu2 : u ∈ Metric.closedBall (0:ℂ) (2 * R)
      · have hnorm2R : ‖u‖ ≤ 2 * R := by simpa using hu2
        have hloguleR2 : Real.log ‖u‖ ≤ Real.log (2 * R) := by
          rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
          · rw [← h0, Real.log_zero]
            linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 * R by linarith)]
          · exact Real.log_le_log h0 hnorm2R
        exact mul_nonneg hDu_nonneg (by linarith)
      · have hD0 : D u = 0 :=
          (MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) (2 * R))).apply_eq_zero_of_notMem hu2
        have hD0' : (D u : ℝ) = 0 := by exact_mod_cast hD0
        simp [hD0']
  -- Finiteness of the relevant supports, for `finsum_le_finsum'`.
  have hsupp2 : (Function.support
      (fun u => (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖))).Finite := by
    apply hDfin.subset
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro hcon
    apply hu
    rw [hcon]
    simp
  have hsupp1 : (Function.support (fun u => Real.log 2 *
      ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ))).Finite := by
    apply hsupp2.subset
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro hcon
    apply hu
    have hfnonneg : (0:ℝ) ≤ Real.log 2 *
        ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ) :=
      mul_nonneg hlog2.le (by exact_mod_cast
        (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hxiAnalyticAll _) u))
    have hle := hpointwise u
    rw [hcon] at hle
    exact le_antisymm hle hfnonneg
  -- Assemble: `log 2 * T ≤ ∑ᶠ (Jensen terms) ≤ growth bound`.
  have hlog2T_le0 : Real.log 2 *
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ))
      ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := by
    calc Real.log 2 * (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ))
        = ∑ᶠ u, Real.log 2 * ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ) :=
          mul_finsum _ _
      _ ≤ ∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) :=
          finsum_le_finsum' hsupp1 hsupp2 hpointwise
      _ ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := hSumBound
  have hab : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hstep1 : 2 * C₀ * R * Real.log 2 ≤ 2 * C₀ * R * Real.log R :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  have hRlogRge : 2 * Real.log 2 ≤ R * Real.log R :=
    mul_le_mul hR hab hlog2.le hRpos.le
  have hsplit2R : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) (by linarith)
  rw [hsplit2R] at hlog2T_le0
  have hfin : Real.log 2 * (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ))
      ≤ (4 * C₀ + 1/2) * (R * Real.log R) := by
    nlinarith [hlog2T_le0, hstep1, hRlogRge]
  have hringeq : (4 * C₀ + 1/2) / Real.log 2 * R * Real.log R
      = (4 * C₀ + 1/2) * (R * Real.log R) / Real.log 2 := by ring
  rw [hringeq]
  exact (le_div_iff₀ hlog2).mpr (by nlinarith [hfin])

/-- Step 2, closed form (fires once `xi_growth_vendored` lands). -/
theorem xi_zeroCount_vendored :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R :=
  xi_zeroCount_of_growth_vendored xi_growth_vendored

end RH.Thesis.Xi
