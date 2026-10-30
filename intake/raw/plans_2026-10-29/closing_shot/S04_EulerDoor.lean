noncomputable def eulerPartial (N : ℕ) (s : ℂ) : ℂ := ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))

lemma eulerPartial_differentiable (N : ℕ) : Differentiable ℂ (eulerPartial N) := by
  have he : eulerPartial N = ∏ p ∈ N.primesBelow, (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) := by
    funext s; simp [eulerPartial, Finset.prod_apply]
  rw [he]
  intro s
  apply DifferentiableAt.finset_prod
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Nat.prime_of_mem_primesBelow hp).pos; exact_mod_cast this.ne'
  exact ((differentiableAt_id.neg).const_cpow (Or.inl hp0)).const_sub 1

lemma eulerPartial_tendsto_inv {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => eulerPartial N s) atTop (𝓝 (riemannZeta s)⁻¹) := by
  have h := (riemannZeta_eulerProduct hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  refine h.congr (fun N => ?_)
  unfold eulerPartial
  rw [Finset.prod_inv_distrib, inv_inv]

/-- On a preconnected open set inside `Re s > 1/2` that avoids `1` and meets `Re s > 1`, the limit `g` of
the partial Euler products satisfies `g · ζ = 1`. -/
lemma mul_zeta_eq_one_on {g : ℂ → ℂ} {V : Set ℂ}
    (hconv : TendstoLocallyUniformlyOn eulerPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVU : V ⊆ {s : ℂ | 1 / 2 < s.re}) (hV1 : (1 : ℂ) ∉ V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hz₀re : 1 < z₀.re) : Set.EqOn (fun s => g s * riemannZeta s) 1 V := by
  have hUo : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} :=
    hconv.differentiableOn (Eventually.of_forall fun N => (eulerPartial_differentiable N).differentiableOn) hUo
  have hζ : DifferentiableOn ℂ riemannZeta V := fun s hs =>
    (differentiableAt_riemannZeta (fun h => hV1 (h ▸ hs))).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (fun s => g s * riemannZeta s) V :=
    ((hg.mono hVU).mul hζ).analyticOnNhd hVo
  have hB : AnalyticOnNhd ℂ (1 : ℂ → ℂ) V := analyticOnNhd_const
  refine hA.eqOn_of_preconnected_of_eventuallyEq hB hVc hz₀ ?_
  have hW : IsOpen ({s : ℂ | 1 < s.re} ∩ V) := (isOpen_lt continuous_const Complex.continuous_re).inter hVo
  filter_upwards [hW.mem_nhds ⟨hz₀re, hz₀⟩] with s hs
  have hsU : s ∈ {s : ℂ | 1 / 2 < s.re} := hVU hs.2
  have hlim := hconv.tendsto_at hsU
  have hgs : g s = (riemannZeta s)⁻¹ := tendsto_nhds_unique hlim (eulerPartial_tendsto_inv hs.1)
  simp only [Pi.one_apply, hgs]
  exact inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs.1)

/-- **The Euler-product door.** If the partial Euler products `∏_{p<N}(1 − p^{−s})` converge locally uniformly
on `Re s > 1/2`, then `ζ(s) ≠ 0` for every `Re s > 1/2`. -/
theorem zeta_ne_zero_of_eulerProduct_converges {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn eulerPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  rcases lt_trichotomy s.im 0 with him | him | him
  · -- lower quadrant
    have hV := mul_zeta_eq_one_on (V := {s : ℂ | 1 / 2 < s.re ∧ s.im < 0}) hconv
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const))
      (Convex.isPreconnected ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _)))
      (fun s hs => hs.1) (fun h => by simp at h) (z₀ := 2 - Complex.I) (by simp <;> norm_num) (by simp)
    have := hV ⟨hs, him⟩
    intro hz; simp [hz] at this
  · -- the real axis
    have hsr : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · rw [hsr]; exact riemannZeta_ne_zero_of_real s.re (by linarith) (by linarith)
  · -- upper quadrant
    have hV := mul_zeta_eq_one_on (V := {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}) hconv
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im))
      (Convex.isPreconnected ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)))
      (fun s hs => hs.1) (fun h => by simp at h) (z₀ := 2 + Complex.I) (by simp <;> norm_num) (by simp)
    have := hV ⟨hs, him⟩
    intro hz; simp [hz] at this

end RH.Shot
