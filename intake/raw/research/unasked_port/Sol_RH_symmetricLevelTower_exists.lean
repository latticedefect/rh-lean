-- Reduction: RH.kappaOne_tower_exists → RH.symmetricLevelTower_exists,
--   through RH.rect_logDeriv_zero_sum (argument principle) and RH.visible_on_line_of_noNegPlane (Sylvester).
-- The window form `QΞf` of a level is, by the argument principle, the sum over its visible zeros paired `s ↔ 1 − s̄`
-- (`hPairHalf_partner`); with the ghost functional subtracted it is a `LevelZeroSum` with zero tail. No negative
-- plane then puts every visible zero on the line, and adding that field to the pre-tower gives a symmetric tower.
-- From `openai-math/lean/OAI/Bridge/{PhotonLevelExplicit,KappaRH}.lean` (2026-10-24); proofs unchanged.
import Definitions.Def_RH_Kappa
import Theorems.Thm_RH_rect_logDeriv_zero_sum
import Theorems.Thm_RH_visible_on_line_of_noNegPlane
import Theorems.Thm_RH_kappaOne_tower_exists

namespace RH

open Complex Filter Topology Set

universe u

private lemma openRect_eq {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    openRect z w = Ioo z.re w.re ×ℂ Ioo z.im w.im := by
  simp [openRect, min_eq_left hre, max_eq_right hre, min_eq_left him, max_eq_right him]

private lemma reflectFn_differentiable {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) :
    Differentiable ℂ (reflectFn Φ) := by
  intro w
  have h1 := (hΦ (starRingEnd ℂ w)).conj_conj
  rw [Complex.conj_conj] at h1
  exact h1

private lemma hPairHalf_differentiable {Φ Ψ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Differentiable ℂ (hPairHalf Φ Ψ) := by
  have hw : Differentiable ℂ (fun s : ℂ => (s - 1 / 2) / I) := by fun_prop
  exact ((reflectFn_differentiable hΦ).comp hw).mul (hΨ.comp hw)

private lemma conj_gamma (s : ℂ) :
    starRingEnd ℂ ((s - 1 / 2) / I) = ((1 - starRingEnd ℂ s) - 1 / 2) / I := by
  simp only [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]
  field_simp
  ring

/-- The partner identity: the term of the zero `s` is `conj (evAt Φ (1 − s̄)) · evAt Ψ s`. -/
private lemma hPairHalf_partner (Φ Ψ : ℂ → ℂ) (s : ℂ) :
    hPairHalf Φ Ψ s = starRingEnd ℂ (evAt Φ (1 - starRingEnd ℂ s)) * evAt Ψ s := by
  simp only [hPairHalf, reflectFn, evAt, conj_gamma]

section Bare
variable (f : ℂ → ℂ)

private lemma mem_zerosΞf {hent : Differentiable ℂ f} {hne : ∃ s, f s ≠ 0} {a b T₀ : ℝ} {ρ : ℂ} :
    ρ ∈ zerosΞf f hent hne a b T₀ ↔ ρ ∈ rect (llc a T₀) (urc b T₀) ∧ f ρ = 0 := by
  simp [zerosΞf]

private lemma mem_zerosΞf_iff {hent : Differentiable ℂ f} {hne : ∃ s, f s ≠ 0} {a b T₀ : ℝ}
    (hab : a ≤ b) (hT₀ : 0 ≤ T₀) {ρ : ℂ} :
    ρ ∈ zerosΞf f hent hne a b T₀ ↔ (a ≤ ρ.re ∧ ρ.re ≤ b ∧ |ρ.im| ≤ T₀) ∧ f ρ = 0 := by
  rw [mem_zerosΞf]
  simp only [rect, Complex.mem_reProdIm, llc_re, llc_im, urc_re, urc_im,
    Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -T₀ ≤ T₀), Set.mem_Icc, abs_le]
  tauto

/-- `QΞf` is the zero sum (argument principle, node `RH.rect_logDeriv_zero_sum`). -/
private theorem QΞf_eq_zero_sum_partner (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QΞf f a b T₀ Φ Ψ =
      ∑ ρ ∈ zerosΞf f hent hne a b T₀, (analyticOrderNatAt f ρ : ℂ) *
        (starRingEnd ℂ (evAt Φ (1 - starRingEnd ℂ ρ)) * evAt Ψ ρ) := by
  have h : QΞf f a b T₀ Φ Ψ =
      ∑ ρ ∈ zerosΞf f hent hne a b T₀, (analyticOrderNatAt f ρ : ℂ) *
        (starRingEnd ℂ (Φ (starRingEnd ℂ ((ρ - 1 / 2) / I))) * Ψ ((ρ - 1 / 2) / I)) := by
    unfold QΞf zerosΞf
    exact RH.rect_logDeriv_zero_sum hent hne (by simpa using hab)
      (by simpa using (by linarith : -T₀ ≤ T₀)) hbd (fun x _ => (hPairHalf_differentiable hΦ hΨ) x)
  rw [h]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← hPairHalf_partner]
  rfl

section Span
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

private lemma comb_differentiable (hΦ : ∀ i, Differentiable ℂ (Φ i)) (u : Fin m → ℂ) :
    Differentiable ℂ (comb Φ u) := by
  unfold comb
  exact Differentiable.fun_sum fun i _ => (differentiable_const _).mul (hΦ i)

private theorem QΞVf_eq_zero_sum (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞf f hent hne a b T₀, analyticOrderNatAt f ρ = 1)
    (u v : Fin m → ℂ) :
    QΞf f a b T₀ (comb Φ u) (comb Φ v) =
      ∑ ρ ∈ zerosΞf f hent hne a b T₀,
        starRingEnd ℂ (evLin Φ (1 - starRingEnd ℂ ρ) u) * evLin Φ ρ v := by
  rw [QΞf_eq_zero_sum_partner f hent hne hab hT₀ hbd (comb_differentiable Φ hΦ u)
    (comb_differentiable Φ hΦ v)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [hsimple ρ hρ]
  simp

/-- The level's window form, ghost removed, as a `LevelZeroSum` with zero tail. -/
private noncomputable def levelZeroSumΞf (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞf f hent hne a b T₀, analyticOrderNatAt f ρ = 1)
    (hstrip : ∀ s : ℂ, |s.im| < T₀ → f s = 0 → a ≤ s.re ∧ s.re ≤ b)
    (P : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hres : LinearIndependent ℂ
      (Sum.elim (fun s : {x // x ∈ zerosΞf f hent hne a b T₀} => evLin Φ s.1)
        (fun _ : Unit => P))) :
    LevelZeroSum f T₀ (Fin m → ℂ) where
  Q u v := QΞf f a b T₀ (comb Φ u) (comb Φ v) - starRingEnd ℂ (P u) * P v
  vis := zerosΞf f hent hne a b T₀
  vis_zero := by
    intro s hs
    have hs' := (mem_zerosΞf f).1 hs
    refine ⟨hs'.2, ?_⟩
    have hmem := hs'.1
    have hno : s ∉ bdry (llc a T₀) (urc b T₀) := fun hb => hbd s hb hs'.2
    have hopen : s ∈ openRect (llc a T₀) (urc b T₀) := by
      by_contra h
      exact hno ⟨hmem, h⟩
    rw [openRect_eq (by simpa using hab) (by simpa using (by linarith : -T₀ ≤ T₀))] at hopen
    simp only [llc_im, urc_im, Complex.mem_reProdIm, Set.mem_Ioo] at hopen
    exact abs_lt.2 hopen.2
  vis_complete := by
    intro s hs hz
    obtain ⟨h1, h2⟩ := hstrip s hs hz
    exact (mem_zerosΞf_iff f hab hT₀).2 ⟨⟨h1, h2, hs.le⟩, hz⟩
  ev := evLin Φ
  pole := P
  tail := fun _ _ => 0
  ε := 0
  ε_lt := zero_lt_one
  tail_le := by
    intro v
    simp
  resolves := hres
  explicit := by
    intro u v
    rw [QΞVf_eq_zero_sum f Φ hent hne hab hT₀ hbd hΦ hsimple u v]
    simp

/-- `visible_on_line_of_noNegPlane` for a bare level with the partner property. -/
private theorem visible_on_line_of_κf (hpartner : ∀ s, f s = 0 → f (1 - starRingEnd ℂ s) = 0)
    (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞf f hent hne a b T₀, analyticOrderNatAt f ρ = 1)
    (hstrip : ∀ s : ℂ, |s.im| < T₀ → f s = 0 → a ≤ s.re ∧ s.re ≤ b)
    (P : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hres : LinearIndependent ℂ
      (Sum.elim (fun s : {x // x ∈ zerosΞf f hent hne a b T₀} => evLin Φ s.1)
        (fun _ : Unit => P)))
    (hκ : ∀ u v : Fin m → ℂ, ¬ NegPlaneG
      (fun u v => QΞf f a b T₀ (comb Φ u) (comb Φ v) - starRingEnd ℂ (P u) * P v) u v) :
    ∀ s : ℂ, |s.im| < T₀ → f s = 0 → s.re = 1 / 2 :=
  RH.visible_on_line_of_noNegPlane hpartner
    (levelZeroSumΞf f Φ hent hne hab hT₀ hbd hΦ hsimple hstrip P hres) hκ

end Span
end Bare

namespace PreTower

/-- Adding the located zeros turns a `PreTower` into a `SymmetricLevelTower`. -/
private def toSymmetricLevelTower (P : PreTower)
    (hvis : ∀ k s, |s.im| < P.H k → P.Ξ k s = 0 → s.re = 1 / 2) : SymmetricLevelTower where
  Ξ := P.Ξ
  analytic := P.analytic
  sym := P.sym
  real_coeffs := P.real_coeffs
  g := P.g
  g_analytic := P.g_analytic
  g_ne := P.g_ne
  converges := P.converges
  H := P.H
  H_tendsto := P.H_tendsto
  visible_on_line := hvis

/-- A zero of a level has its reflection `1 − s̄` as a zero. -/
private lemma partner (P : PreTower) (k : ℕ) {s : ℂ} (hs : P.Ξ k s = 0) :
    P.Ξ k (1 - starRingEnd ℂ s) = 0 := by
  have h2 : P.Ξ k (starRingEnd ℂ s) = 0 := by rw [P.real_coeffs, hs, map_zero]
  rw [P.sym, h2]

end PreTower

/-- A level with the κ certificate has its visible zeros on the line. -/
private theorem visible_on_line_of_kappaOne (P : PreTower) (k : ℕ) (h : KappaOne P k) :
    ∀ s : ℂ, |s.im| < P.H k → P.Ξ k s = 0 → s.re = 1 / 2 := by
  intro s hs hz
  by_cases hH : 0 ≤ P.H k
  · obtain ⟨a, b, m, Φ, G, hab, hbd, hΦ, hsimple, hstrip, hres, hκ⟩ := h
    exact visible_on_line_of_κf (P.Ξ k) Φ (fun _ hs => P.partner k hs) (P.entire k) (P.nonzero k)
      hab hH hbd hΦ hsimple hstrip G hres hκ s hs hz
  · exact absurd hs (not_lt.2 ((not_le.1 hH).le.trans (abs_nonneg _)))

end RH

open RH in
theorem solution : Nonempty RH.SymmetricLevelTower := by
  obtain ⟨P, hκ⟩ := RH.kappaOne_tower_exists
  exact ⟨P.toSymmetricLevelTower fun k => RH.visible_on_line_of_kappaOne P k (hκ k)⟩
