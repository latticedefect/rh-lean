/-
Ported from Tom Blackburn's OpenAI bridge (Tom, 2026-11-01: "I made the bridge", "so pull that stuff in").
Sources (intake copies, byte-identical to new-physics/openai-math/lean/OAI/Bridge/ @ 1929cbe2b, Lean v4.34.1):
* `llc`, `urc`, `reflectFn`: intake/raw/openai_bridge/lean/OAI/Bridge/BrandtProbe/LevelExplicit.lean §1, §3
  (namespace `OAI.Bridge.CMStrip.StripLevel` -> `RH.Bridge.CMStrip.StripLevel`);
* `evAt`, `hPairHalf`, `comb`, `evLin` and their lemmas: intake/raw/openai_bridge/lean/OAI/Bridge/PhotonLevelExplicit.lean
  §1, §3 (namespace `OAI.Bridge.SymmetricLevels` -> `RH.Bridge.SymmetricLevels`);
* the bare-level chain `QΞf` ... `visible_on_line_of_κf`: intake/raw/openai_bridge/lean/OAI/Bridge/KappaRH.lean §2
  (namespace `OAI.Bridge.KappaRH` -> `RH.Bridge.KappaRH`). This is Tom's own restatement of
  `PhotonLevelExplicit.visible_on_line_of_κ` for a bare level `f` (proofs copied there; `QΞf_eq`, `zerosΞf_eq` say it is
  the same object at `f = T.Ξ k` by `rfl`).
Not ported (statement needs `SymmetricLevelTower` / `PreTower`, i.e. OpenAI's `HeckeReciprocal.regularizedL η₀`):
`visible_on_line_of_κ` in its tower form, `KappaOne`, `riemannHypothesis_of_kappaOne`. See NOTES.md.
Statements verbatim; drift fixes in NOTES.md. Intake file: not a lake target; checked with `lake env lean` at rh-lean's pin
(v4.33.1, Mathlib 0df444a), importing the sibling ports compiled to .lake/bridge_scratch.
-/
import Mathlib
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Theorems.Thm_RH_ArgumentPrinciple_openRect_eq
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
import Definitions.Def_RH_DoorsMisc_BridgeVisibleZeros
import Theorems.Thm_RH_Bridge_VisibleZeros_visible_on_line_of_noNegPlane

namespace RH.Bridge.ArgumentPrinciple
export RH.ArgumentPrinciple (rect openRect bdry rectIntegral finite_zeros_rect openRect_eq
  two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire)
end RH.Bridge.ArgumentPrinciple

noncomputable section
open Filter Topology Complex
open scoped Real

namespace RH.Bridge.CMStrip.StripLevel
open RH.Bridge.ArgumentPrinciple

/-- Lower-left corner `a − T·I` of the rectangle `[a,b] × [−T,T]`. -/
def llc (a T : ℝ) : ℂ := (a : ℂ) - (T : ℂ) * I

/-- Upper-right corner `b + T·I`. -/
def urc (b T : ℝ) : ℂ := (b : ℂ) + (T : ℂ) * I

@[simp] lemma llc_re (a T : ℝ) : (llc a T).re = a := by simp [llc]
@[simp] lemma llc_im (a T : ℝ) : (llc a T).im = -T := by simp [llc]
@[simp] lemma urc_re (b T : ℝ) : (urc b T).re = b := by simp [urc]
@[simp] lemma urc_im (b T : ℝ) : (urc b T).im = T := by simp [urc]

/-- The reflected transform `Φ^*(w) = conj (Φ (conj w))`; entire if `Φ` is. -/
def reflectFn (Φ : ℂ → ℂ) : ℂ → ℂ := fun w => starRingEnd ℂ (Φ (starRingEnd ℂ w))

lemma reflectFn_differentiable {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) : Differentiable ℂ (reflectFn Φ) := by
  intro w
  have h1 := (hΦ (starRingEnd ℂ w)).conj_conj
  rw [Complex.conj_conj] at h1
  exact h1

end RH.Bridge.CMStrip.StripLevel

namespace RH.Bridge.SymmetricLevels
open RH.Bridge.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.VisibleZeros RH.Bridge.BrandtTower

/-! ### 1. The pairing centred at `½` -/

/-- Evaluation of a transform at the zero `s`: `evAt Φ s = Φ((s − ½)/i)` (`ev s φ = φ̂((s − ½)/i)`). -/
def evAt (Φ : ℂ → ℂ) (s : ℂ) : ℂ := Φ ((s - 1 / 2) / I)

/-- **The pairing `h_{Φ,Ψ}` centred at `Re s = ½`:** with `γ = (s − ½)/i`,
`hPairHalf Φ Ψ s = conj (Φ (conj γ)) · Ψ γ`. -/
def hPairHalf (Φ Ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  reflectFn Φ ((s - 1 / 2) / I) * Ψ ((s - 1 / 2) / I)

lemma hPairHalf_differentiable {Φ Ψ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Differentiable ℂ (hPairHalf Φ Ψ) := by
  have hw : Differentiable ℂ (fun s : ℂ => (s - 1 / 2) / I) := by fun_prop
  exact ((reflectFn_differentiable hΦ).comp hw).mul (hΨ.comp hw)

/-- On the line `s = ½ + iγ`, `γ` real, the pairing is `conj (Φ γ) · Ψ γ`. -/
lemma hPairHalf_line (Φ Ψ : ℂ → ℂ) (γ : ℝ) :
    hPairHalf Φ Ψ (1 / 2 + (γ : ℂ) * I) = starRingEnd ℂ (Φ γ) * Ψ γ := by
  have h1 : ((1 / 2 + (γ : ℂ) * I) - 1 / 2) / I = (γ : ℂ) := by
    field_simp; ring
  simp [hPairHalf, reflectFn, Complex.conj_ofReal]

/-- At a point of the critical line the pairing is `conj (Φ (Im ρ)) Ψ (Im ρ)`. -/
lemma hPairHalf_of_re_eq_half (Φ Ψ : ℂ → ℂ) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    hPairHalf Φ Ψ ρ = starRingEnd ℂ (Φ ρ.im) * Ψ ρ.im := by
  have : ρ = 1 / 2 + (ρ.im : ℂ) * I := by
    apply Complex.ext <;> simp [hρ]
  conv_lhs => rw [this]
  exact hPairHalf_line Φ Ψ ρ.im

/-- The conjugate of `γ_s = (s − ½)/i` is `γ_{1 − s̄}`. -/
lemma conj_gamma (s : ℂ) :
    starRingEnd ℂ ((s - 1 / 2) / I) = ((1 - starRingEnd ℂ s) - 1 / 2) / I := by
  simp only [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]
  field_simp
  ring

/-- **The partner identity.** `hPairHalf Φ Ψ s = conj (evAt Φ (1 − s̄)) · evAt Ψ s`: the term of the zero `s` in
`VisibleZeros.LevelZeroSum.explicit` (`conj (ev (1 − s̄) u) * ev s v`). -/
lemma hPairHalf_partner (Φ Ψ : ℂ → ℂ) (s : ℂ) :
    hPairHalf Φ Ψ s = starRingEnd ℂ (evAt Φ (1 - starRingEnd ℂ s)) * evAt Ψ s := by
  simp only [hPairHalf, reflectFn, evAt, conj_gamma]

section Span
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- The transform `Σ uᵢ Φᵢ` of the coefficient vector `u`. -/
def comb (u : Fin m → ℂ) : ℂ → ℂ := fun z => ∑ i, u i * Φ i z

lemma comb_differentiable (hΦ : ∀ i, Differentiable ℂ (Φ i)) (u : Fin m → ℂ) :
    Differentiable ℂ (comb Φ u) := by
  unfold comb
  exact Differentiable.fun_sum fun i _ => (differentiable_const _).mul (hΦ i)

/-- **`ev s`:** `u ↦ (Σ uᵢ Φᵢ)((s − ½)/i)`, as a linear functional on the coefficient space. -/
def evLin (s : ℂ) : (Fin m → ℂ) →ₗ[ℂ] ℂ where
  toFun u := evAt (comb Φ u) s
  map_add' u v := by
    simp only [evAt, comb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [evAt, comb, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] lemma evLin_apply (s : ℂ) (u : Fin m → ℂ) : evLin Φ s u = evAt (comb Φ u) s := rfl

end Span

end RH.Bridge.SymmetricLevels

namespace RH.Bridge.KappaRH
open RH.Bridge.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.VisibleZeros
  RH.Bridge.BrandtTower RH.Bridge.SymmetricLevels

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

end RH.Bridge.KappaRH

end

#print axioms RH.Bridge.SymmetricLevels.hPairHalf_partner
#print axioms RH.Bridge.KappaRH.QΞf_eq_zero_sum_partner
#print axioms RH.Bridge.KappaRH.QΞVf_eq_zero_sum
#print axioms RH.Bridge.KappaRH.levelZeroSumΞf
#print axioms RH.Bridge.KappaRH.visible_on_line_of_κf

#print axioms RH.Bridge.CMStrip.StripLevel.llc_re
#print axioms RH.Bridge.CMStrip.StripLevel.llc_im
#print axioms RH.Bridge.CMStrip.StripLevel.urc_re
#print axioms RH.Bridge.CMStrip.StripLevel.urc_im
#print axioms RH.Bridge.CMStrip.StripLevel.reflectFn_differentiable
#print axioms RH.Bridge.SymmetricLevels.hPairHalf_differentiable
#print axioms RH.Bridge.SymmetricLevels.hPairHalf_line
#print axioms RH.Bridge.SymmetricLevels.hPairHalf_of_re_eq_half
#print axioms RH.Bridge.SymmetricLevels.conj_gamma
#print axioms RH.Bridge.SymmetricLevels.hPairHalf_partner
#print axioms RH.Bridge.SymmetricLevels.comb_differentiable
#print axioms RH.Bridge.SymmetricLevels.evLin_apply
#print axioms RH.Bridge.KappaRH.mem_zerosΞf
#print axioms RH.Bridge.KappaRH.mem_zerosΞf_iff
#print axioms RH.Bridge.KappaRH.QΞf_eq_zero_sum_partner
#print axioms RH.Bridge.KappaRH.QΞVf_eq_zero_sum
#print axioms RH.Bridge.KappaRH.visible_on_line_of_κf
#print axioms RH.Bridge.KappaRH.levelZeroSumΞf
