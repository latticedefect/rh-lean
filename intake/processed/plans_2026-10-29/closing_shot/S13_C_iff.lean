import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.LinearAlgebra.Lagrange
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire

open Complex RH.ArgumentPrinciple ComplexConjugate

namespace RH.ShotScratch
open RH.Shot

lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj]
  congr 1
  · rw [show -(conj s) / 2 = conj (-s / 2) by simp [map_div₀, map_ofNat]]
    rw [cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)]
    simp
  · simp [map_div₀, map_ofNat]

lemma xi_eq_of_re_pos (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  ring

lemma xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ conj (xi (conj z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (xi_differentiable _)).differentiableWithinAt)
      isOpen_univ
  have hxi_an : AnalyticOnNhd ℂ xi Set.univ :=
    xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hgz (z : ℂ) (hz : 1 < z.re) : conj (xi (conj z)) = xi z := by
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have hcz0 : conj z ≠ 0 := by simpa using hz0
    have hcz1 : conj z ≠ 1 := fun h => hz1 (by simpa using congrArg conj h)
    have hzre : 0 < z.re := by linarith
    have hczre : 0 < (conj z).re := by simpa using hzre
    rw [xi_eq_of_re_pos _ hcz0 hcz1, xi_eq_of_re_pos _ hz0 hz1]
    have hΛ : ∀ u : ℂ, 0 < u.re → completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
      intro u hu
      have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu
      rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hu)]
    rw [hΛ _ hczre, hΛ _ hzre, Gammaℝ_conj, riemannZeta_conj]
    simp [map_mul, map_sub, map_one]
  have heq : Set.EqOn (fun z ↦ conj (xi (conj z))) xi Set.univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hxi_an isPreconnected_univ
      (Set.mem_univ (2 : ℂ))
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) hgz)
  simpa using congrArg conj (heq (Set.mem_univ s))

/-- The zero symmetry `ρ ↦ 1 − conj ρ` of ξ. -/
lemma xi_one_sub_conj (s : ℂ) : xi (1 - conj s) = conj (xi s) := by
  rw [show 1 - conj s = conj (1 - s) by simp, xi_conj, xi_one_sub]

/-- `hsym` of `weil_rect` holds for any rectangle symmetric about `Re s = 1/2`. -/
lemma hsym_of_symm {z w : ℂ} (hzw : z.re + w.re = 1) :
    ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0 := by
  intro ρ hρ hz
  refine ⟨?_, by rw [xi_one_sub_conj, hz, map_zero]⟩
  simp only [rect, Complex.mem_reProdIm] at hρ ⊢
  obtain ⟨h1, h2⟩ := hρ
  refine ⟨?_, by simpa using h2⟩
  simp only [sub_re, one_re, conj_re]
  rw [Set.mem_uIcc] at h1 ⊢
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
  · left; constructor <;> linarith
  · right; constructor <;> linarith


lemma xi_zero : xi 0 = 1 := by simp [xi]

theorem zeta_explicit_formula_rect {h : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => h s * logDeriv xi s) z w =
      ∑ ρ ∈ (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset,
        (analyticOrderNatAt xi ρ : ℂ) * h ρ :=
  two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ hre him hbd hh

lemma testH_apply (p : Polynomial ℂ) (s : ℂ) :
    testH p s = p.eval s * starRingEnd ℂ (p.eval (1 - starRingEnd ℂ s)) := by
  unfold testH
  congr 1
  rw [Polynomial.eval_map, show (1 - s) = starRingEnd ℂ (1 - starRingEnd ℂ s) by simp,
    Polynomial.eval₂_at_apply]

/-- **Converse of `weil_rect`.** If every zero of ξ in the rectangle is on the line, the pairing is ≥ 0 for every
polynomial (each term is `ord_ρ · |p(ρ)|²`). -/
theorem hpos_of_onLine {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hline : ∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) (p : Polynomial ℂ) :
    0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re := by
  rw [zeta_explicit_formula_rect hre him hbd (fun x _ => by unfold testH; fun_prop), Complex.re_sum]
  refine Finset.sum_nonneg fun u hu => ?_
  simp only [Set.Finite.mem_toFinset] at hu
  have hl := hline u hu.1 hu.2
  have hfix : 1 - starRingEnd ℂ u = u := by
    apply Complex.ext <;> simp [hl] <;> norm_num
  rw [testH_apply, hfix, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

lemma xi_ne_top (u : ℂ) : analyticOrderAt xi u ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ xi Set.univ := xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) ?_
  rw [(hA 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.mpr (by rw [xi_zero]; exact one_ne_zero)]
  exact ENat.zero_ne_top

/-- **Weil's criterion for ζ on a rectangle.** If the rectangle is closed under `ρ ↦ 1 − conj ρ` on the zeros of ξ, its
boundary avoids them, and the explicit-formula pairing `Re (2πi)⁻¹ ∮ H_p · ξ'/ξ ≥ 0` for every polynomial `p`, then every
zero of ξ in the rectangle has real part `1/2`. -/
theorem weil_rect {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hsym : ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0)
    (hpos : ∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    {ρ : ℂ} (hρ : ρ ∈ rect z w) (hz : xi ρ = 0) : ρ.re = 1 / 2 := by
  by_contra hne
  set σρ := 1 - starRingEnd ℂ ρ with hσ
  have hσne : σρ ≠ ρ := by
    intro h; apply hne
    have := congrArg Complex.re h; simp [hσ] at this; linarith
  set Z := (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset with hZ
  have hmem : ∀ u, u ∈ Z ↔ u ∈ rect z w ∧ xi u = 0 := fun u => by simp [hZ]
  have hρZ : ρ ∈ Z := (hmem ρ).2 ⟨hρ, hz⟩
  have hσZ : σρ ∈ Z := (hmem σρ).2 (hsym ρ hρ hz)
  -- Lagrange: p(ρ) = 1, p(σρ) = −1, p = 0 on the other zeros
  set v : ℂ → ℂ := fun u => if u = ρ then 1 else if u = σρ then -1 else 0 with hv
  set p : Polynomial ℂ := Lagrange.interpolate Z id v with hp
  have hpZ : ∀ u ∈ Z, p.eval u = v u := fun u hu => by
    show Polynomial.eval u (Lagrange.interpolate Z id v) = v u
    exact Lagrange.eval_interpolate_at_node v (Set.injOn_id _) hu
  have hσσ : ∀ u : ℂ, 1 - starRingEnd ℂ (1 - starRingEnd ℂ u) = u := fun u => by simp
  have hHZ : ∀ u ∈ Z, testH p u = if u = ρ ∨ u = σρ then -1 else 0 := by
    intro u hu
    have hu' := (hmem u).1 hu
    have hsu : (1 - starRingEnd ℂ u) ∈ Z := (hmem _).2 (hsym u hu'.1 hu'.2)
    rw [testH_apply, hpZ u hu, hpZ _ hsu]
    have hsσ : 1 - starRingEnd ℂ σρ = ρ := by rw [hσ]; exact hσσ ρ
    by_cases h1 : u = ρ
    · rw [h1, ← hσ]; simp only [hv, if_pos rfl, if_neg hσne, if_pos rfl]; simp
    · by_cases h2 : u = σρ
      · rw [h2, hsσ]; simp only [hv, if_neg hσne, if_pos rfl]; simp
      · have h3 : 1 - starRingEnd ℂ u ≠ ρ := fun h => h2 (by rw [hσ, ← h, hσσ])
        simp only [hv, if_neg h1, if_neg h2]; simp [h1, h2]
  have hEF := zeta_explicit_formula_rect (h := testH p) hre him hbd (fun x _ => by
    unfold testH; fun_prop)
  have hsum : ∑ u ∈ Z, (analyticOrderNatAt xi u : ℂ) * testH p u
      = -((analyticOrderNatAt xi ρ : ℂ) + (analyticOrderNatAt xi σρ : ℂ)) := by
    rw [Finset.sum_eq_add_of_mem ρ σρ hρZ hσZ hσne.symm (fun u hu hne' => by
      rw [hHZ u hu, if_neg (by push Not; exact hne')]; simp)]
    rw [hHZ ρ hρZ, hHZ σρ hσZ]; simp; ring
  have hord : ∀ u ∈ Z, 1 ≤ analyticOrderNatAt xi u := fun u hu => by
    have hu' := (hmem u).1 hu
    have := (divisor_ne_zero_of_zero (V := Set.univ)
      (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ) (Set.mem_univ u) (xi_ne_top u) hu'.2).2
    omega
  have := hpos p
  rw [hEF, hsum] at this
  have h1 := hord ρ hρZ; have h2 := hord σρ hσZ
  simp at this
  have : (1 : ℝ) ≤ analyticOrderNatAt xi ρ := by exact_mod_cast h1
  have : (1 : ℝ) ≤ analyticOrderNatAt xi σρ := by exact_mod_cast h2
  linarith

/-- **The positivity hypothesis is exactly local RH.** For a rectangle symmetric about `Re s = 1/2` with zero-free
boundary, `hpos` (for all polynomials) holds iff every zero of ξ in the rectangle lies on the line. -/
theorem hpos_iff_onLine {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hzw : z.re + w.re = 1)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) :
    (∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re) ↔
    (∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) :=
  ⟨fun hpos _ hρ hz => weil_rect hre him hbd (hsym_of_symm hzw) hpos hρ hz,
   fun hline p => hpos_of_onLine hre him hbd hline p⟩

end RH.ShotScratch

#print axioms RH.ShotScratch.weil_rect
#print axioms RH.ShotScratch.hpos_iff_onLine
