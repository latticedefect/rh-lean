import OAI.Bridge.PhotonFrontAny
import OAI.NumberTheory.DirichletL.Nonvanishing

/-!
# Connecting OpenAI's theorem to the photon tower (2026-10-20)

Two proved pieces, joined:

* OpenAI's unconditional theorem (`riemannZeta_ne_zero_of_seven_eighths_lt_re`,
  `DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`): `ζ` and the Dirichlet L-functions are zero-free on
  `Re s > 41999/48000`. So `L(η₀) = ζ·L(χ₋₃)` is zero-free there too.
* Our front (`PhotonFrontAny.photon_zero_pinned_eta0`): every zero of a renormalized photon level over the `ℤ[ω]`
  target is pinned to a zero of `L(η₀)` within `‖1/Γ‖·ε_k`.

`photonLevels_eventually_zeroFree` (**proved**): if `ε_k → 0`, the levels are eventually zero-free on every compact
`K` where `L(η₀) ≠ 0` (with `0 < Re < 2`, `s ≠ 1` on `K`).

`photonLevels_zeroFree_openai` (**proved**): this holds unconditionally on every compact part of OpenAI's region
`41999/48000 < Re s < 2`, `s ≠ 1`. OpenAI's zero-free region is carried onto the photon tower.
-/

namespace OAI

noncomputable section
open Filter Topology Complex

namespace Bridge.ConnectPhoton
open SevenEighths SevenEighths.HeckeFamily Bridge.CMStrip Bridge.PhotonLevels Bridge.PhotonLevelBound
open Bridge.PhotonEta0 Bridge.PhotonFrontAny Bridge.Hurwitz

/-- The level error `ε` of `photon_zero_pinned_eta0`. -/
def err (P : PhotonLevel photonTargetEta0) : ℝ :=
  2 * (160 * P.C * scale P.q ^ 3 * Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) / 6 +
    2 * (P.q / photonTargetEta0.Q) * (tailKA photonTargetEta0 *
      Real.exp (-(Real.sqrt (P.q / photonTargetEta0.Q) / scale photonTargetEta0.Q)))

/-- **The levels are eventually zero-free wherever `L(η₀)` is.** -/
theorem photonLevels_eventually_zeroFree (levels : ℕ → PhotonLevel photonTargetEta0)
    (hXq : ∀ k, 1 ≤ scale (levels k).q) (hC : ∀ k, 0 ≤ (levels k).C)
    (hy : ∀ k, scale (levels k).q ≤ (levels k).N)
    (herr : Tendsto (fun k => err (levels k)) atTop (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) (hKs : ∀ z ∈ K, 0 < z.re ∧ z.re < 2 ∧ z ≠ 1)
    (hL : ∀ z ∈ K, LFunction η₀ z ≠ 0) :
    ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).R z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact Eventually.of_forall fun k z hz => by simp [hK0] at hz
  -- continuity of `L(η₀)` and `1/Γ` on `K`
  have hLc : ContinuousOn (LFunction η₀) K := by
    intro z hz
    have h0 : z ≠ 0 := by intro h; have := (hKs z hz).1; rw [h] at this; simp at this
    have hd : DifferentiableAt ℂ (LFunction η₀) z := by
      unfold LFunction
      exact (continuedLattice_differentiableAt η₀ h0 (Or.inl (hKs z hz).2.2)).div_const 6
    exact hd.continuousAt.continuousWithinAt
  have hΓc : ContinuousOn (fun z => ‖(Complex.Gamma z)⁻¹‖) K := by
    intro z hz
    have hre := (hKs z hz).1
    have hΓ : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
    have hd : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z (fun m hm => by
      have := congrArg Complex.re hm; simp at this; linarith)
    exact ((hd.continuousAt.inv₀ hΓ).norm).continuousWithinAt
  -- a positive lower bound for `‖L‖` and an upper bound for `‖1/Γ‖` on `K`
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hLc.norm
  set m := ‖LFunction η₀ z₀‖ with hm
  have hm0 : 0 < m := norm_pos_iff.mpr (hL z₀ hz₀)
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn (f := fun z => ‖(Complex.Gamma z)⁻¹‖) hΓc
  set G' := max G 1 with hG'
  have hG'0 : 0 < G' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev : ∀ᶠ k in atTop, err (levels k) < m / G' :=
    herr.eventually (gt_mem_nhds (div_pos hm0 hG'0))
  filter_upwards [hev] with k hk z hz hzero
  have hGz : ‖(Complex.Gamma z)⁻¹‖ ≤ G' := by
    have := hG z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hpin := photon_zero_pinned_eta0 (levels k) (hXq k) (hC k) (hy k) (hKs z hz).1 (hKs z hz).2.1
    (hKs z hz).2.2 hGz hzero
  have hmz : m ≤ ‖LFunction η₀ z‖ := hmin hz
  have : G' * err (levels k) < m := by
    rw [lt_div_iff₀ hG'0] at hk; linarith
  unfold err at this
  linarith

/-- `L(η₀) ≠ 0` on OpenAI's region (from OpenAI's unconditional theorem, `L(η₀) = ζ·L(χ₋₃)`). -/
theorem eta0_ne_zero_openai {s : ℂ} (hs : (41999 / 48000 : ℝ) < s.re) (h1 : s ≠ 1) :
    LFunction η₀ s ≠ 0 := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  rw [HeckeDirichlet.LFunction_eq_dirichlet_product (1 : DirichletCharacter ℂ 1) h0 h1]
  refine mul_ne_zero ?_ ?_
  · rw [DirichletCharacter.LFunction_modOne_eq]
    exact OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs
  · exact OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re _ hs
      (fun h => by
        exact absurd h.1 (ShortDraftHeckeBridge.baseChangeChar_ne_one_of_one (1 : DirichletCharacter ℂ 1) rfl))

/-- **OpenAI's zero-free region, carried onto the photon tower (unconditional).** -/
theorem photonLevels_zeroFree_openai (levels : ℕ → PhotonLevel photonTargetEta0)
    (hXq : ∀ k, 1 ≤ scale (levels k).q) (hC : ∀ k, 0 ≤ (levels k).C)
    (hy : ∀ k, scale (levels k).q ≤ (levels k).N)
    (herr : Tendsto (fun k => err (levels k)) atTop (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K)
    (hKs : ∀ z ∈ K, (41999 / 48000 : ℝ) < z.re ∧ z.re < 2 ∧ z ≠ 1) :
    ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).R z ≠ 0 :=
  photonLevels_eventually_zeroFree levels hXq hC hy herr hK
    (fun z hz => ⟨by linarith [(hKs z hz).1], (hKs z hz).2.1, (hKs z hz).2.2⟩)
    (fun z hz => eta0_ne_zero_openai (hKs z hz).1 (hKs z hz).2.2)

end Bridge.ConnectPhoton

end

end OAI

#print axioms OAI.Bridge.ConnectPhoton.photonLevels_eventually_zeroFree
#print axioms OAI.Bridge.ConnectPhoton.photonLevels_zeroFree_openai
