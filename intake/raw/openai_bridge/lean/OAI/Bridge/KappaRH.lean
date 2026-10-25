import OAI.Bridge.PhotonLevelExplicit
import OAI.Bridge.SymmetricLevels

/-!
# RH from the per-level κ certificate (terminal assembly, 2026-10-24)

**The chain.** `ArgumentPrinciple` (argument principle on a rectangle for an entire `f ≢ 0`, zero-free on the
boundary) → `LevelExplicit` → `PhotonLevelExplicit.visible_on_line_of_κ` (a level whose finite-height window form,
ghost removed, has no negative plane has all its zeros of height `< T₀` on `Re s = ½`) → **this file**
(`KappaOne`, `visible_on_line_of_kappaOne`, `toTower_of_kappa`) → `SymmetricLevels.riemannHypothesis_of_symmetricLevels`
(Hurwitz plus `PhotonSector.riemannHypothesis_of_photonTower`).

**The statement in words.** *RH follows from: at every level, the level's own finite-height window form with its ghost
removed has at most one negative square on a resolving span.*

**What is proved here** (standard axioms, no `sorry`): the whole chain above, as
`riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) : RiemannHypothesis`.

**What is the input.**
1. `KappaOne P k` for every `k`: per level, a finite Gram-signature statement (a window `[a,b] × [−H_k,H_k]` with
   `Ξ_k` zero-free on its boundary, simple zeros, all visible zeros in the strip, a family of entire transforms and a
   ghost functional `G` resolving the zeros, and the ghosted Gram form `QΞ − G*G` having no negative plane).
2. The `PreTower` data: the symmetric levels `Ξ_k`, their normalisation `g`, the locally uniform limit, the height
   `H_k → ∞`, and entireness and nonvanishing of each `Ξ_k`.

**The honest status of the input.** Per level, `KappaOne` is a finite Gram-signature check; the Sage data at
`p = 5003, 20021, 50021` passes below the front. For all levels it is the Riemann hypothesis itself: this file
reduces RH to a statement about signatures, it does not prove it.

**The ζ-tower instance (item 5).** The Bridge does not construct a concrete symmetric tower: `PhotonLevelCM`'s
`photonLevels` are `PhotonLevel`s, not symmetric `Ξ`, and `SymmetricLevels.symmetricLevelTower_exists` is a `sorry`.
So no concrete `PreTower` is built here and none is faked. `PreTower`'s data is the one structure input: the
symmetrised renormalised photon levels `Ξ_p = ½[Λ_R(s) + Λ_R(1 − s)]` of `photon_xi_count.sage`, with the pole at
`s = 0, 1` handled as in §7.12.14 finding (ii) (the field `Ξ k` is the regularised level, analytic on `U`, entire).
The `[STRUCT]` input the wiring report will show for `riemannHypothesis_of_kappaOne` is exactly `PreTower`.

**A necessary deviation (read this).** `PhotonLevelExplicit.QΞ T k`, `zerosΞ T k` and `visible_on_line_of_κ` take a
`T : SymmetricLevelTower`, which carries the field `visible_on_line`. A `PreTower` has no such field, so these
cannot be applied to it without circularity. They use `T` only through `T.Ξ k`, `T.zero_quadruple`. This file
therefore restates them for a bare function `f` (`QΞf`, `zerosΞf`, `levelZeroSumΞf`, `visible_on_line_of_κf`), with
proofs copied from `PhotonLevelExplicit`, and proves `QΞf_eq` / `zerosΞf_eq` (by `rfl`) that for any
`T : SymmetricLevelTower` they agree with the originals at `f = T.Ξ k`. So `KappaOne` is, definitionally, the
hypothesis list of `visible_on_line_of_κ` at `T₀ := H k`.
-/

namespace OAI

noncomputable section
open Filter Topology Complex
open scoped Real

namespace Bridge.KappaRH
open SevenEighths SevenEighths.HeckeFamily Bridge.Hurwitz Bridge.PhotonSector Bridge.PhotonRenorm
open OAI.Bridge.ArgumentPrinciple OAI.Bridge.CMStrip.StripLevel OAI.Bridge.VisibleZeros
  OAI.Bridge.BrandtTower OAI.Bridge.SymmetricLevels

/-! ### 1. A tower without the `visible_on_line` field -/

/-- **A symmetric tower before its zeros are located.** Exactly the fields of `SymmetricLevelTower` except
`visible_on_line`, plus the two facts `visible_on_line_of_κ` needs: every level is entire and not identically zero.
This is the one structure input (see the module docstring). -/
structure PreTower where
  Ξ : ℕ → ℂ → ℂ
  analytic : ∀ k, DifferentiableOn ℂ (Ξ k) U
  sym : ∀ k s, Ξ k (1 - s) = Ξ k s
  real_coeffs : ∀ k s, Ξ k (starRingEnd ℂ s) = starRingEnd ℂ (Ξ k s)
  g : ℂ → ℂ
  g_analytic : DifferentiableOn ℂ g U
  g_ne : ∀ s ∈ U, g s ≠ 0
  converges : TendstoLocallyUniformlyOn Ξ
    (fun s => g s * (HeckeReciprocal.regularizedL η₀ s * E s)) atTop U
  H : ℕ → ℝ
  H_tendsto : Tendsto H atTop atTop
  /-- Each level is entire (the regularised level; `analytic` only gives `U`, `sym` gives `Re s < ½`). -/
  entire : ∀ k, Differentiable ℂ (Ξ k)
  /-- Each level is not identically zero. -/
  nonzero : ∀ k, ∃ s, Ξ k s ≠ 0

namespace PreTower

/-- **Adding the located zeros turns a `PreTower` into a `SymmetricLevelTower`.** -/
def toSymmetricLevelTower (P : PreTower)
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
lemma partner (P : PreTower) (k : ℕ) {s : ℂ} (hs : P.Ξ k s = 0) :
    P.Ξ k (1 - starRingEnd ℂ s) = 0 := by
  have h2 : P.Ξ k (starRingEnd ℂ s) = 0 := by rw [P.real_coeffs, hs, map_zero]
  rw [P.sym, h2]

end PreTower

/-! ### 2. The window form for a bare function `f` (copies of `PhotonLevelExplicit` without the tower) -/

section Bare
variable (f : ℂ → ℂ)

/-- `PhotonLevelExplicit.QΞ` for a bare level `f`. -/
def QΞf (a b T₀ : ℝ) (Φ Ψ : ℂ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ *
    rectIntegral (fun s => hPairHalf Φ Ψ s * logDeriv f s) (llc a T₀) (urc b T₀)

/-- `PhotonLevelExplicit.zerosΞ` for a bare level `f`. -/
def zerosΞf (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0) (a b T₀ : ℝ) : Finset ℂ :=
  (finite_zeros_rect hent hne (llc a T₀) (urc b T₀)).toFinset

lemma mem_zerosΞf {hent : Differentiable ℂ f} {hne : ∃ s, f s ≠ 0} {a b T₀ : ℝ} {ρ : ℂ} :
    ρ ∈ zerosΞf f hent hne a b T₀ ↔ ρ ∈ rect (llc a T₀) (urc b T₀) ∧ f ρ = 0 := by
  simp [zerosΞf]

lemma mem_zerosΞf_iff {hent : Differentiable ℂ f} {hne : ∃ s, f s ≠ 0} {a b T₀ : ℝ}
    (hab : a ≤ b) (hT₀ : 0 ≤ T₀) {ρ : ℂ} :
    ρ ∈ zerosΞf f hent hne a b T₀ ↔ (a ≤ ρ.re ∧ ρ.re ≤ b ∧ |ρ.im| ≤ T₀) ∧ f ρ = 0 := by
  rw [mem_zerosΞf]
  simp only [rect, Complex.mem_reProdIm, llc_re, llc_im, urc_re, urc_im,
    Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -T₀ ≤ T₀), Set.mem_Icc, abs_le]
  tauto

/-- **`QΞf` is the zero sum** (argument principle). -/
theorem QΞf_eq_zero_sum_partner (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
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
    exact two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire hent hne (by simpa using hab)
      (by simpa using (by linarith : -T₀ ≤ T₀)) hbd (fun x _ => (hPairHalf_differentiable hΦ hΨ) x)
  rw [h]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← hPairHalf_partner]
  rfl

section Span
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- The window form of `f` on the coefficient space. -/
def QΞVf (a b T₀ : ℝ) (u v : Fin m → ℂ) : ℂ :=
  QΞf f a b T₀ (comb Φ u) (comb Φ v)

theorem QΞVf_eq_zero_sum (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞf f hent hne a b T₀, analyticOrderNatAt f ρ = 1)
    (u v : Fin m → ℂ) :
    QΞVf f Φ a b T₀ u v =
      ∑ ρ ∈ zerosΞf f hent hne a b T₀,
        starRingEnd ℂ (evLin Φ (1 - starRingEnd ℂ ρ) u) * evLin Φ ρ v := by
  unfold QΞVf
  rw [QΞf_eq_zero_sum_partner f hent hne hab hT₀ hbd (comb_differentiable Φ hΦ u)
    (comb_differentiable Φ hΦ v)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [hsimple ρ hρ]
  simp

/-- `PhotonLevelExplicit.levelZeroSumΞ` for a bare level `f`. -/
def levelZeroSumΞf (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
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
  Q u v := QΞVf f Φ a b T₀ u v - starRingEnd ℂ (P u) * P v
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

/-- `visible_on_line_of_κ` for a bare level `f` with the partner property
`f s = 0 → f (1 − s̄) = 0` (from `sym` and `real_coeffs`). -/
theorem visible_on_line_of_κf (hpartner : ∀ s, f s = 0 → f (1 - starRingEnd ℂ s) = 0)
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
  visible_on_line_of_noNegPlane hpartner
    (levelZeroSumΞf f Φ hent hne hab hT₀ hbd hΦ hsimple hstrip P hres) hκ

end Span
end Bare

/-- Agreement with `PhotonLevelExplicit.QΞ` at `f = T.Ξ k` (by `rfl`). -/
lemma QΞf_eq (T : SymmetricLevelTower) (k : ℕ) (a b T₀ : ℝ) (Φ Ψ : ℂ → ℂ) :
    QΞf (T.Ξ k) a b T₀ Φ Ψ = QΞ T k a b T₀ Φ Ψ := rfl

/-- Agreement with `PhotonLevelExplicit.zerosΞ` at `f = T.Ξ k` (by `rfl`). -/
lemma zerosΞf_eq (T : SymmetricLevelTower) (k : ℕ) (hent : Differentiable ℂ (T.Ξ k))
    (hne : ∃ s, T.Ξ k s ≠ 0) (a b T₀ : ℝ) :
    zerosΞf (T.Ξ k) hent hne a b T₀ = zerosΞ T k hent hne a b T₀ := rfl

/-! ### 3. The per-level κ certificate -/

/-- **The per-level κ certificate (`KappaOne`).** The level's finite-height window form, ghost removed, has no
negative plane on a resolving span: at most one negative square. Per level a finite Gram-signature statement; for
all levels, RH.

Concretely, at height `T₀ := P.H k`: a window `[a,b]` with `Ξ_k ≠ 0` on the boundary of `[a,b] × [−T₀,T₀]`, a finite
family `Φ : Fin m → ℂ → ℂ` of entire transforms, all zeros with `|Im| < T₀` simple and in the strip `a ≤ Re ≤ b`, a
ghost functional `G` such that `(ev ρ)_{ρ zero} ∪ {G}` is linearly independent (the span resolves the zeros), and the
ghosted form `QΞ − conj(G u) G v` has no negative plane. These are exactly the hypotheses of
`PhotonLevelExplicit.visible_on_line_of_κ` (with `QΞf`, `zerosΞf` in place of `QΞ`, `zerosΞ`: same terms at
`f = Ξ_k`, `QΞf_eq`, `zerosΞf_eq`). -/
def KappaOne (P : PreTower) (k : ℕ) : Prop :=
  ∃ (a b : ℝ) (m : ℕ) (Φ : Fin m → ℂ → ℂ) (G : (Fin m → ℂ) →ₗ[ℂ] ℂ),
    a ≤ b ∧
    (∀ s ∈ bdry (llc a (P.H k)) (urc b (P.H k)), P.Ξ k s ≠ 0) ∧
    (∀ i, Differentiable ℂ (Φ i)) ∧
    (∀ ρ ∈ zerosΞf (P.Ξ k) (P.entire k) (P.nonzero k) a b (P.H k), analyticOrderNatAt (P.Ξ k) ρ = 1) ∧
    (∀ s : ℂ, |s.im| < P.H k → P.Ξ k s = 0 → a ≤ s.re ∧ s.re ≤ b) ∧
    LinearIndependent ℂ
      (Sum.elim
        (fun s : {x // x ∈ zerosΞf (P.Ξ k) (P.entire k) (P.nonzero k) a b (P.H k)} => evLin Φ s.1)
        (fun _ : Unit => G)) ∧
    (∀ u v : Fin m → ℂ, ¬ NegPlaneG
      (fun u v => QΞf (P.Ξ k) a b (P.H k) (comb Φ u) (comb Φ v) - starRingEnd ℂ (G u) * G v) u v)

/-- **A level with the κ certificate has its visible zeros on the line.** -/
theorem visible_on_line_of_kappaOne (P : PreTower) (k : ℕ) (h : KappaOne P k) :
    ∀ s : ℂ, |s.im| < P.H k → P.Ξ k s = 0 → s.re = 1 / 2 := by
  intro s hs hz
  by_cases hH : 0 ≤ P.H k
  · obtain ⟨a, b, m, Φ, G, hab, hbd, hΦ, hsimple, hstrip, hres, hκ⟩ := h
    exact visible_on_line_of_κf (P.Ξ k) Φ (fun _ hs => P.partner k hs) (P.entire k) (P.nonzero k)
      hab hH hbd hΦ hsimple hstrip G hres hκ s hs hz
  · exact absurd hs (not_lt.2 ((not_le.1 hH).le.trans (abs_nonneg _)))

/-! ### 4. The terminal theorem -/

/-- **The symmetric tower from the κ certificates.** -/
def toTower_of_kappa (P : PreTower) (hκ : ∀ k, KappaOne P k) : SymmetricLevelTower :=
  P.toSymmetricLevelTower fun k => visible_on_line_of_kappaOne P k (hκ k)

/-- The tower from the κ certificates has the levels of `P`. -/
lemma toTower_of_kappa_Ξ (P : PreTower) (hκ : ∀ k, KappaOne P k) :
    (toTower_of_kappa P hκ).Ξ = P.Ξ := rfl

/-- **RH from the per-level κ certificates.** If at every level the finite-height window form with its ghost removed
has no negative plane on a resolving span (`KappaOne P k` for all `k`), on a `PreTower`, then the Riemann hypothesis
holds. The hypotheses are exactly: the `PreTower` data `P` and `hκ : ∀ k, KappaOne P k`. -/
theorem riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) : RiemannHypothesis :=
  riemannHypothesis_of_symmetricLevels (toTower_of_kappa P hκ)

end Bridge.KappaRH

end

end OAI

#print axioms OAI.Bridge.KappaRH.PreTower.toSymmetricLevelTower
#print axioms OAI.Bridge.KappaRH.PreTower.partner
#print axioms OAI.Bridge.KappaRH.QΞf_eq_zero_sum_partner
#print axioms OAI.Bridge.KappaRH.QΞVf_eq_zero_sum
#print axioms OAI.Bridge.KappaRH.levelZeroSumΞf
#print axioms OAI.Bridge.KappaRH.visible_on_line_of_κf
#print axioms OAI.Bridge.KappaRH.visible_on_line_of_kappaOne
#print axioms OAI.Bridge.KappaRH.toTower_of_kappa
#print axioms OAI.Bridge.KappaRH.riemannHypothesis_of_kappaOne
