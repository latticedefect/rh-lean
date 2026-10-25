/-
# GroundState — Stability as a ground-state bound, the band and the tower witness in
# those coordinates

2026-09-01 (`proof.md` 2026-09-01a/c/s; write-up `stability_band_1_to_299.md` §2).
With `LevyEnergy.weilForm_eq_ground_state`,

    W_x(g) = energy x g − κ(x)·‖g‖²,   energy = 2M₀² + E(g) + C_x(g) ≥ 0,   κ(x) = 2S_x − k(0),

Stability at level `x` is the spectral-gap statement `κ(x)‖g‖² ≤ energy x g` on every
window. This file names that Prop (`GroundStateBound`), proves it equivalent to Stability
level by level, composes with `TheSwing.stability_iff_rh` (so the ground-state bound at
every level is RH, in the kernel), restates the certified band
(`StabilityBand.stability_band_of_certificate'`) in these coordinates, and restates the
physics route's `TowerLimit.TowerLimitIdentity`: the Brandt-tower witness must converge to
`energy − κ‖g‖²`, the ground-state value, window by window.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build,
derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL
names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims
require an exhaustive SHOWN search (terms listed).

**The search run.** In-house only — this file is composition: `LevyEnergy.lean`
(`weilForm_eq_ground_state`, `levyTerm_nonneg`, `combEnergy_nonneg`),
`StabilityBand.lean` (`stability_band_of_certificate'`), `TheSwing.lean`
(`stability_iff_rh`), `TowerLimit.lean` (`TowerLimitIdentity`). No corpus content
is used; nothing existing is touched.

## What is proved (pure trio)

* `weilForm_eq_energy_sub`, `energy_nonneg`.
* `groundStateBound_iff` — level by level, `GroundStateBound x ↔ (∀ window, 0 ≤ W_x)`.
* `stability_iff_groundState`, `groundState_iff_rh`.
* `groundStateBound_band_of_certificate'` — the certified band in these coordinates.
* `towerLimitIdentity_iff_energy` — the tower witness converges to the ground-state value.
-/
import RiemannHypothesis.LevyEnergy
import RiemannHypothesis.StabilityBand

namespace RiemannHypothesis.GroundState

open MeasureTheory Filter Topology
open RiemannHypothesis.LevyEnergy

/-- **The ground-state scalar** `κ(x) = 2S_x − k(0)` (≈ 2S_x + 5.372…). -/
noncomputable def kappa (x : ℝ) : ℝ := 2 * combMass x - archKernel 0

/-- **The energy** `2M₀(g)² + E(g) + C_x(g)`: pole square, archimedean jump energy,
prime jump energy — every term nonnegative. -/
noncomputable def energy (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + levyEnergy g + combEnergy x g

/-- **The ground-state bound at level `x`**: `κ(x)‖g‖² ≤ energy x g` on every window. -/
def GroundStateBound (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → kappa x * (∫ w, g w ^ 2) ≤ energy x g

theorem weilForm_eq_energy_sub {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = energy x g - kappa x * (∫ w, g w ^ 2) := by
  rw [weilForm_eq_ground_state x hx g hg]
  unfold energy kappa
  ring

theorem energy_nonneg {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    0 ≤ energy x g := by
  unfold energy
  have h1 : 0 ≤ levyEnergy g := tsum_nonneg fun n => levyTerm_nonneg x hx g hg n
  have h2 := combEnergy_nonneg x hx g hg
  linarith [sq_nonneg (poleMoment g)]

/-- Level by level, the ground-state bound is Stability. -/
theorem groundStateBound_iff {x : ℝ} (hx : 1 < x) :
    GroundStateBound x ↔ ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g := by
  constructor
  · intro h g hg
    rw [weilForm_eq_energy_sub hx hg]
    have := h g hg
    linarith
  · intro h g hg
    have := h g hg
    rw [weilForm_eq_energy_sub hx hg] at this
    linarith

/-- **Stability ⟺ the ground-state bound at every level.** -/
theorem stability_iff_groundState :
    StabilityHypothesis ↔ ∀ x : ℝ, 1 < x → GroundStateBound x := by
  constructor
  · intro h x hx
    exact (groundStateBound_iff hx).mpr (h x hx)
  · intro h x hx
    exact (groundStateBound_iff hx).mp (h x hx)

/-- **The ground-state bound at every level is RH** (composes `TheSwing.stability_iff_rh`). -/
theorem groundState_iff_rh :
    (∀ x : ℝ, 1 < x → GroundStateBound x) ↔ RiemannHypothesis :=
  stability_iff_groundState.symm.trans TheSwing.stability_iff_rh

/-- **The certified band, in ground-state coordinates.** -/
theorem groundStateBound_band_of_certificate' {x₁ T : ℝ} (hx₁ : 1 < x₁) (hT : 0 < T)
    (hcert : StabilityBand.HeadCertificate x₁ T) :
    ∀ x : ℝ, 1 < x → x ≤ x₁ → GroundStateBound x := by
  intro x hx hxx₁
  exact (groundStateBound_iff hx).mpr
    (StabilityBand.stability_band_of_certificate' hx₁ hT hcert x hx hxx₁)

/-- **The tower witness, restated**: the identity-shaped physics joint says the
Brandt-tower values converge, window by window, to the ground-state value
`energy − κ‖g‖²` — that is the object every Born–Krein witness is measured against. -/
theorem towerLimitIdentity_iff_energy {x : ℝ} (hx : 1 < x) :
    TowerLimit.TowerLimitIdentity x ↔
      ∀ g : ℝ → ℝ, IsWindow x g → ∃ Q : ℕ → ℝ, (∀ k, 0 ≤ Q k) ∧
        Tendsto Q atTop (nhds (energy x g - kappa x * ∫ w, g w ^ 2)) := by
  unfold TowerLimit.TowerLimitIdentity
  constructor
  · intro h g hg
    obtain ⟨Q, hQ, hlim⟩ := h g hg
    exact ⟨Q, hQ, by rwa [weilForm_eq_energy_sub hx hg] at hlim⟩
  · intro h g hg
    obtain ⟨Q, hQ, hlim⟩ := h g hg
    exact ⟨Q, hQ, by rwa [← weilForm_eq_energy_sub hx hg] at hlim⟩

end RiemannHypothesis.GroundState
