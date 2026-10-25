-- Definitions for the per-level κ certificate: negative planes, the zero-sum shape of a symmetric level
-- (`LevelZeroSum`), the pairing centred at ½, the finite-height window form of a bare level, the tower before its
-- zeros are located (`PreTower`), and the certificate `KappaOne`.
-- From `openai-math/lean/OAI/Bridge/{PontryaginPencil,VisibleZeros,PhotonLevelExplicit,KappaRH}.lean` (2026-10-24),
-- with `HeckeReciprocal.regularizedL η₀` replaced by `RH.regularizedL = (s−1)·ζ(s)·L(χ₋₃,s)`.
import Mathlib
import Definitions.Def_RH_Rect
import Definitions.Def_RH_Renorm

namespace RH

open Complex Filter Topology

universe u

/-- A negative-definite plane for `f` spanned by `u, v` in a `ℂ`-module. -/
def NegPlaneG {V : Type u} [AddCommGroup V] [Module ℂ V] (f : V → V → ℂ) (u v : V) : Prop :=
  LinearIndependent ℂ ![u, v] ∧ ∀ a b : ℂ, (a, b) ≠ 0 → (f (a • u + b • v) (a • u + b • v)).re < 0

/-- **The explicit-formula shape of one symmetric level on a span `V`:** the window form `Q` is the sum over the
visible zeros (paired `s ↔ 1 − s̄`) minus the pole square plus a tail dominated by `ε < 1` times the energy of the
resolved functionals; the visible-zero functionals and the pole are linearly independent. -/
structure LevelZeroSum (Ξ : ℂ → ℂ) (H : ℝ) (V : Type u) [AddCommGroup V] [Module ℂ V] where
  Q : V → V → ℂ
  vis : Finset ℂ
  vis_zero : ∀ s ∈ vis, Ξ s = 0 ∧ |s.im| < H
  vis_complete : ∀ s, |s.im| < H → Ξ s = 0 → s ∈ vis
  ev : ℂ → V →ₗ[ℂ] ℂ
  pole : V →ₗ[ℂ] ℂ
  tail : V → V → ℂ
  ε : ℝ
  ε_lt : ε < 1
  tail_le : ∀ v, (tail v v).re ≤ ε * (∑ s ∈ vis, Complex.normSq (ev s v) + Complex.normSq (pole v))
  resolves : LinearIndependent ℂ
    (Sum.elim (fun s : {x // x ∈ vis} => ev s.1) (fun _ : Unit => pole))
  explicit : ∀ u v, Q u v =
    (∑ s ∈ vis, (starRingEnd ℂ) (ev (1 - (starRingEnd ℂ) s) u) * ev s v)
      - (starRingEnd ℂ) (pole u) * pole v + tail u v

/-- `w ↦ conj (Φ (conj w))`. -/
def reflectFn (Φ : ℂ → ℂ) : ℂ → ℂ := fun w => starRingEnd ℂ (Φ (starRingEnd ℂ w))

/-- Evaluation of a transform at the zero `s`: `Φ((s − ½)/i)`. -/
def evAt (Φ : ℂ → ℂ) (s : ℂ) : ℂ := Φ ((s - 1 / 2) / I)

/-- The pairing centred at `Re s = ½`: with `γ = (s − ½)/i`, `conj (Φ (conj γ)) · Ψ γ`. -/
def hPairHalf (Φ Ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  reflectFn Φ ((s - 1 / 2) / I) * Ψ ((s - 1 / 2) / I)

/-- The transform `Σ uᵢ Φᵢ` of the coefficient vector `u`. -/
def comb {m : ℕ} (Φ : Fin m → ℂ → ℂ) (u : Fin m → ℂ) : ℂ → ℂ := fun z => ∑ i, u i * Φ i z

/-- `ev s : u ↦ (Σ uᵢ Φᵢ)((s − ½)/i)` as a linear functional on the coefficient space. -/
def evLin {m : ℕ} (Φ : Fin m → ℂ → ℂ) (s : ℂ) : (Fin m → ℂ) →ₗ[ℂ] ℂ where
  toFun u := evAt (comb Φ u) s
  map_add' u v := by
    simp only [evAt, comb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [evAt, comb, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] lemma evLin_apply {m : ℕ} (Φ : Fin m → ℂ → ℂ) (s : ℂ) (u : Fin m → ℂ) :
    evLin Φ s u = evAt (comb Φ u) s := rfl

/-- The finite-height window form of a bare level `f` on a pair of transforms:
`(2πi)⁻¹ ∮_{∂([a,b]×[−T₀,T₀])} hPairHalf Φ Ψ · f'/f`. -/
noncomputable def QΞf (f : ℂ → ℂ) (a b T₀ : ℝ) (Φ Ψ : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ *
    rectIntegral (fun s => hPairHalf Φ Ψ s * logDeriv f s) (llc a T₀) (urc b T₀)

/-- The finite set of zeros of the entire `f ≢ 0` in the closed rectangle `[a,b] × [−T₀,T₀]`. -/
noncomputable def zerosΞf (f : ℂ → ℂ) (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0) (a b T₀ : ℝ) :
    Finset ℂ :=
  (finite_zeros_rect hent hne (llc a T₀) (urc b T₀)).toFinset

/-- **A symmetric tower before its zeros are located:** the fields of `SymmetricLevelTower` except
`visible_on_line`, plus entireness and nonvanishing of each level. -/
structure PreTower where
  Ξ : ℕ → ℂ → ℂ
  analytic : ∀ k, DifferentiableOn ℂ (Ξ k) U
  sym : ∀ k s, Ξ k (1 - s) = Ξ k s
  real_coeffs : ∀ k s, Ξ k (starRingEnd ℂ s) = starRingEnd ℂ (Ξ k s)
  g : ℂ → ℂ
  g_analytic : DifferentiableOn ℂ g U
  g_ne : ∀ s ∈ U, g s ≠ 0
  converges : TendstoLocallyUniformlyOn Ξ (fun s => g s * (regularizedL s * E s)) atTop U
  H : ℕ → ℝ
  H_tendsto : Tendsto H atTop atTop
  entire : ∀ k, Differentiable ℂ (Ξ k)
  nonzero : ∀ k, ∃ s, Ξ k s ≠ 0

/-- **The per-level κ certificate.** At height `T₀ := P.H k`: a window `[a,b]` with `Ξ_k ≠ 0` on the boundary of
`[a,b] × [−T₀,T₀]`, a finite family `Φ` of entire transforms, all zeros with `|Im| < T₀` simple and in the strip,
a ghost functional `G` with `(ev ρ)_{ρ} ∪ {G}` linearly independent, and the ghosted form `QΞ − conj(G u) G v`
with no negative plane: at most one negative square, the photon's. -/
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

end RH
