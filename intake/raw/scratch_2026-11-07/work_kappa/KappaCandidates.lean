/-
SCRATCH (work_kappa, not a unit file). Candidate statements for the pieces of the kappa route missing from
bridge_port/KappaRH.lean, against this repository's sealed definitions.
Imports the re-pointed KappaRH (work_kappa/KappaRHr.lean, compiled to work_kappa/out).
Status marks:  PROVED = no sorry in the declaration; its axioms are reported separately;
               OPEN   = `by sorry`, a statement only, scratch only.
`riemannHypothesis_of_kappaOne` is PROVED here but rests on the sealed OPEN statement
`RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`, so `#print axioms` shows sorryAx.
-/
import Mathlib
import KappaRHr
import Definitions.Def_RH_SymmetricLevels_SymmetricLevelTower
import Theorems.Thm_RH_SymmetricLevels_riemannHypothesis_of_symmetricLevels

noncomputable section
open Filter Topology Complex
open scoped Real

/-! ## A. Tower form: `PreTower`, `KappaOne`, `riemannHypothesis_of_kappaOne` -/

namespace RH.Bridge.KappaRH
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.VisibleZeros
  RH.Bridge.BrandtTower RH.Bridge.SymmetricLevels
open RH.PhotonSector RH.PhotonRenorm

/-- PROVED. A symmetric tower before its zeros are located: `SymmetricLevelTower` minus `visible_on_line`,
plus entireness and non-vanishing of each level. (Sealed `RH.SymmetricLevels.SymmetricLevelTower`, with
`regularizedL` in place of OpenAI's `HeckeReciprocal.regularizedL η₀`.) -/
structure PreTower where
  Ξ : ℕ → ℂ → ℂ
  analytic : ∀ k, DifferentiableOn ℂ (Ξ k) U
  sym : ∀ k s, Ξ k (1 - s) = Ξ k s
  real_coeffs : ∀ k s, Ξ k (starRingEnd ℂ s) = starRingEnd ℂ (Ξ k s)
  g : ℂ → ℂ
  g_analytic : DifferentiableOn ℂ g U
  g_ne : ∀ s ∈ U, g s ≠ 0
  converges : TendstoLocallyUniformlyOn Ξ
    (fun s => g s * (regularizedL s * E s)) atTop U
  H : ℕ → ℝ
  H_tendsto : Tendsto H atTop atTop
  entire : ∀ k, Differentiable ℂ (Ξ k)
  nonzero : ∀ k, ∃ s, Ξ k s ≠ 0

def PreTower.toSymmetricLevelTower (P : PreTower)
    (hvis : ∀ k s, |s.im| < P.H k → P.Ξ k s = 0 → s.re = 1 / 2) :
    RH.SymmetricLevels.SymmetricLevelTower where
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

lemma PreTower.partner (P : PreTower) (k : ℕ) {s : ℂ} (hs : P.Ξ k s = 0) :
    P.Ξ k (1 - starRingEnd ℂ s) = 0 := by
  have h2 : P.Ξ k (starRingEnd ℂ s) = 0 := by rw [P.real_coeffs, hs, map_zero]
  rw [P.sym, h2]

/-- PROVED (statement).  The per-level kappa certificate. RH-strength level by level: see the report. -/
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

/-- PROVED. -/
theorem visible_on_line_of_kappaOne (P : PreTower) (k : ℕ) (h : KappaOne P k) :
    ∀ s : ℂ, |s.im| < P.H k → P.Ξ k s = 0 → s.re = 1 / 2 := by
  intro s hs hz
  by_cases hH : 0 ≤ P.H k
  · obtain ⟨a, b, m, Φ, G, hab, hbd, hΦ, hsimple, hstrip, hres, hκ⟩ := h
    exact visible_on_line_of_κf (P.Ξ k) Φ (fun _ hs => P.partner k hs) (P.entire k) (P.nonzero k)
      hab hH hbd hΦ hsimple hstrip G hres hκ s hs hz
  · exact absurd hs (not_lt.2 ((not_le.1 hH).le.trans (abs_nonneg _)))

def toTower_of_kappa (P : PreTower) (hκ : ∀ k, KappaOne P k) :
    RH.SymmetricLevels.SymmetricLevelTower :=
  P.toSymmetricLevelTower fun k => visible_on_line_of_kappaOne P k (hκ k)

/-- PROVED from the sealed OPEN statement `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`
(axioms: that statement's `sorryAx`). -/
theorem riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) : RiemannHypothesis :=
  RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels (toTower_of_kappa P hκ)

end RH.Bridge.KappaRH

/-! ## B. A level for Mathlib's zeta: the completed `ξ`, and what `LevelZeroSum ξ` needs -/

namespace RH.Bridge.KappaRH
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.VisibleZeros
  RH.Bridge.BrandtTower RH.Bridge.SymmetricLevels

/-- PROVED (def). Riemann's entire `ξ(s) = ½ s (s − 1) Λ(s)`, written via the entire `Λ₀` so it is total:
`ξ s = ½ s (s-1) Λ₀ s + ½` (Λ = Λ₀ − 1/s − 1/(1−s)). -/
def xi (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2

/-- PROVED. -/
theorem xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  have := differentiable_completedZeta₀
  fun_prop

/-- PROVED. -/
theorem xi_nonzero : ∃ s, xi s ≠ 0 := ⟨0, by simp [xi]⟩

/-- PROVED. `ξ(1 − s) = ξ(s)`. -/
theorem xi_symm (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]; ring

/-- OPEN (scratch). `ξ(s̄) = conj ξ(s)`: Λ₀ has real Dirichlet-type coefficients; not in Mathlib at the pin
as a named lemma (checked below by `exact?`-free search only: unverified absence). -/
theorem xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by sorry

/-- PROVED from `xi_symm`, `xi_conj`. The partner property `visible_on_line_of_κf` needs. -/
theorem xi_hpartner : ∀ s, xi s = 0 → xi (1 - starRingEnd ℂ s) = 0 := by
  intro s hs
  have h2 : xi (starRingEnd ℂ s) = 0 := by rw [xi_conj, hs, map_zero]
  rw [xi_symm, h2]

/-- OPEN (scratch). `ξ` has the zeros of `ζ` that are nontrivial: the dictionary to Mathlib's statement. -/
theorem riemannHypothesis_iff_xi :
    RiemannHypothesis ↔ ∀ s : ℂ, xi s = 0 → s.re = 1 / 2 := by sorry

/-- The `LevelZeroSum ξ` / κ hypothesis block at height `T₀` (this is `KappaOne` for the constant level `ξ`). -/
def KappaXi (T₀ : ℝ) : Prop :=
  ∃ (a b : ℝ) (m : ℕ) (Φ : Fin m → ℂ → ℂ) (G : (Fin m → ℂ) →ₗ[ℂ] ℂ),
    a ≤ b ∧
    (∀ s ∈ bdry (llc a T₀) (urc b T₀), xi s ≠ 0) ∧
    (∀ i, Differentiable ℂ (Φ i)) ∧
    (∀ ρ ∈ zerosΞf xi xi_differentiable xi_nonzero a b T₀, analyticOrderNatAt xi ρ = 1) ∧
    (∀ s : ℂ, |s.im| < T₀ → xi s = 0 → a ≤ s.re ∧ s.re ≤ b) ∧
    LinearIndependent ℂ
      (Sum.elim
        (fun s : {x // x ∈ zerosΞf xi xi_differentiable xi_nonzero a b T₀} => evLin Φ s.1)
        (fun _ : Unit => G)) ∧
    (∀ u v : Fin m → ℂ, ¬ NegPlaneG
      (fun u v => QΞf xi a b T₀ (comb Φ u) (comb Φ v) - starRingEnd ℂ (G u) * G v) u v)

/-- PROVED (modulo `xi_conj`). `LevelZeroSum ξ` is `levelZeroSumΞf xi ...`; with it, κ at height `T₀`
puts the zeros of `ξ` of height `< T₀` on the line. -/
theorem visible_on_line_of_kappaXi {T₀ : ℝ} (h : KappaXi T₀) :
    ∀ s : ℂ, |s.im| < T₀ → xi s = 0 → s.re = 1 / 2 := by
  intro s hs hz
  by_cases hH : 0 ≤ T₀
  · obtain ⟨a, b, m, Φ, G, hab, hbd, hΦ, hsimple, hstrip, hres, hκ⟩ := h
    exact visible_on_line_of_κf xi Φ xi_hpartner xi_differentiable xi_nonzero
      hab hH hbd hΦ hsimple hstrip G hres hκ s hs hz
  · exact absurd hs (not_lt.2 ((not_le.1 hH).le.trans (abs_nonneg _)))

/-- OPEN, RH-STRENGTH (and simple-zero strength, `hsimple`): κ at every height gives Mathlib's RH.
Follows from `visible_on_line_of_kappaXi` + `riemannHypothesis_iff_xi` (zero at any height lies below some `T₀`). -/
theorem riemannHypothesis_of_kappaXi (h : ∀ T₀ : ℝ, KappaXi T₀) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_xi]
  intro s hz
  exact visible_on_line_of_kappaXi (h (|s.im| + 1)) s (by linarith [abs_nonneg s.im]) hz

/-- OPEN, RH-STRENGTH: the converse (the `⇐` of the 2026-10-25 assessment §1). RH plus simplicity of the zeros
(the latter not known unconditionally for ζ) gives `KappaXi T₀` at every `T₀` off a zero height. -/
theorem kappaXi_of_riemannHypothesis_simple (hRH : RiemannHypothesis)
    (hsimple : ∀ ρ : ℂ, xi ρ = 0 → analyticOrderNatAt xi ρ = 1) (T₀ : ℝ)
    (hT : ∀ s : ℂ, xi s = 0 → |s.im| ≠ T₀) : KappaXi T₀ := by sorry

end RH.Bridge.KappaRH

#print axioms RH.Bridge.KappaRH.visible_on_line_of_kappaOne
#print axioms RH.Bridge.KappaRH.riemannHypothesis_of_kappaOne
#print axioms RH.Bridge.KappaRH.xi_symm
#print axioms RH.Bridge.KappaRH.xi_differentiable
#print axioms RH.Bridge.KappaRH.visible_on_line_of_kappaXi
#print axioms RH.Bridge.KappaRH.riemannHypothesis_of_kappaXi
