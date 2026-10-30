lemma xi_ne_top (u : ℂ) : analyticOrderAt xi u ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ xi Set.univ := xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) ?_
  rw [(hA 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.mpr (by rw [xi_zero]; exact one_ne_zero)]
  exact ENat.zero_ne_top

/-- The test function built from a polynomial `p`: `H(s) = p(s) · p♯(1 − s)`, `p♯ = p` with conjugated coefficients,
so `H(ρ) = p(ρ) · conj(p(1 − conj ρ))`. -/
noncomputable def testH (p : Polynomial ℂ) (s : ℂ) : ℂ :=
  p.eval s * (p.map (starRingEnd ℂ)).eval (1 - s)

lemma testH_apply (p : Polynomial ℂ) (s : ℂ) :
    testH p s = p.eval s * starRingEnd ℂ (p.eval (1 - starRingEnd ℂ s)) := by
  unfold testH
  congr 1
  rw [Polynomial.eval_map, show (1 - s) = starRingEnd ℂ (1 - starRingEnd ℂ s) by simp,
    Polynomial.eval₂_at_apply]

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



/-- A zero of ζ in the strip is a zero of ξ. -/
lemma xi_zero_of_zeta_zero {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) : xi s = 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
  rw [xi_eq s hs0 hs1]
  have hΓ := Complex.Gammaℝ_ne_zero_of_re_pos h0
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
  rcases hz with h | h
  · rw [h, mul_zero]
  · exact absurd h hΓ

/-- **Weil positivity on rectangles gives the root's leaf.** If every zero of ξ right of the line lies in some rectangle
with zero-free boundary, closed under `ρ ↦ 1 − conj ρ` on the zeros of ξ (the functional equation and reflection),
on which the explicit-formula pairing is nonnegative for every polynomial test function, then `ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem zeta_ne_zero_of_weil_positivity
    (hW : ∀ s : ℂ, xi s = 0 → 1 / 2 < s.re → ∃ z w : ℂ, z.re ≤ w.re ∧ z.im ≤ w.im ∧ s ∈ rect z w ∧
      (∀ u ∈ bdry z w, xi u ≠ 0) ∧
      (∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0) ∧
      ∀ p : Polynomial ℂ,
        0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  push Not at h1
  have hx := xi_zero_of_zeta_zero hz (by linarith) h1
  obtain ⟨z, w, hre, him, hsR, hbd, hsym, hpos⟩ := hW s hx hs
  have := weil_rect hre him hbd hsym hpos hsR hx
  linarith

end RH.Shot
