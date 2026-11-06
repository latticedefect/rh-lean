-- VENDORED from intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean@29e4718a (whole file; commit 29e4718a, weight-k cascade levels, the E8 and D16 rungs, and the Hecke-weight negatives): the module laid out at Gate A as Plans.Nov05.WLevel, minus the
-- declarations frozen in ['Def_RH_Tower_WLevel'], namespaces {'RH.Plans.FillM8': 'RH.FillM8'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit37. Do not edit; regenerate.
import Definitions.Def_RH_CascadeBridge
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_CascadeBridge_window_rank_bound
import Theorems.Thm_RH_E8Hodge_lattice_hodgeHyp
import Theorems.Thm_RH_E8Hodge_e8_posDef
import Definitions.Def_RH_Tower_WLevel

/-!
# The weight-`k` cascade level, and the `E₈` rung (2026-11-05)

Tom: "Generalise the level". The frozen `CascadeLevel` is the weight-2 Brandt shape: a prime level and photon Hecke
eigenvalue `p + 1 = σ₁(p)`. The `E₈` rung is level 1 (unimodular) and weight 4 (theta series `E₄`, `r_{E₈} = 240 σ₃`),
so it does not fit. `WLevel` keeps every Hodge/Fricke/Hecke field and frees two: the level is any `N ≥ 1` (Hecke primes
are those not dividing it) and the photon eigenvalue is `σ_{k−1}(p) = 1 + p^{k−1}` at weight `k`.

* `CascadeLevel.toW`: every frozen level is a weight-2 `WLevel` (so `level167` is one: `level167W`).
* `e8Rung`: the `E₈` rung as a weight-4, level-1 `WLevel`. `V = ℝ^{U ⊕ E₈}`, `B = U ⊕ E₈(−1)` (the sealed rank-10 model
  `latB`), photon `H = e + f` with `B(H, H) = 2`; the Hodge hypothesis is the sealed `lattice_hodgeHyp` (signature
  `(1, 9)`), not assumed. Fricke is the identity (level 1). Hecke: `T p = σ₃(p) · id` for every prime `p`.
* `WCascade`: `DimCascade` over `WLevel`s, with the `E₈` model at rung 0 (`d = 8`) and the level-167 model at rung 3
  (`d = 32`). `rh_of_wCascade_vendored` (it gives Mathlib RH through the hub), `wRung_rank_bound_vendored`.

Straight: `T p = σ₃(p) · id` is the whole Hecke datum of the `E₈` rung. The `E₈` genus is a single class, so its Hecke
module is one line on which `T_p` is `σ₃(p)`; the scalar on all of `V` is a choice and puts no constraint on `B`. In
`WCascade` the window side keeps the weight-2 `heckeW` (as in `CascadeBridge`), so at the `E₈` rung `U_T` asks
`U(heckeW p g) = σ₃(p) U g`; whether a weight-2 Weil window can be intertwined with a weight-4 eigenvalue is not settled
here.

* `d16Rung` (added same day, Tom: "D16⁺ rung"): weight 8, level 1, `B16 = U ⊕ (E₈ ⊕ E₈)(−1)` (`dim = 18`, the real form of
  `U ⊕ D16⁺(−1)`: one genus, same real form, same theta series `E₈`), photon `(e + f, 0)`, Hodge hypothesis `B16_hodge` from
  the sealed `lattice_hodgeHyp` and `e8_posDef`; `T p = σ₇(p) · id`. `e8_to_d16_vendored`: `x ↦ (x, 0)` is a photon-preserving,
  Fricke-compatible isometry (the rung 0 → 1 transition map). `WCascade` now fixes rung 1 to the D16⁺ form (`eqD16`).
* **Hecke compatibility fixes the weight** (`weight_eq_of_hecke_vendored`): a photon-preserving map intertwining `T p` at a common
  prime forces `σ_{k−1}(p) = σ_{k'−1}(p)`, i.e. equal weights. So `e8_d16_not_hecke_vendored` (`σ₃(2) = 9 ≠ 129 = σ₇(2)`) and
  `e8_level167_not_hecke_vendored` (weight 4 vs 2 at `p = 2`): with these rungs `e_T` cannot hold on a shared prime. A Hecke-compatible
  cascade through rungs of weights `4, 8, 12, 16` and the weight-2 level 167 needs disjoint Hecke primes, or a weight
  normalisation of `T` (e.g. `p^{−(k−2)/2}`-scaled), which is not decided here.

Open: rung 2 (Leech), the weight normalisation of Hecke across rungs, and the linear window maps `U`.
Intake (not built). Pure trio.
-/

set_option linter.dupNamespace false

namespace RH.WLevel

open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis




attribute [instance] WLevel.acg WLevel.mod


































/-- **`E₈ ↪ D16⁺`**: `x ↦ (x, 0)` is a `B`-isometry carrying the photon to the photon and commuting with Fricke: the
transition map from rung 0 to rung 1 (`e_B`, `e_H`, `e_F`). -/
theorem e8_to_d16_vendored :
    (∀ a b : e8Rung.V, d16Rung.B (LinearMap.inl ℝ _ _ a) (LinearMap.inl ℝ _ _ b) = e8Rung.B a b) ∧
    LinearMap.inl ℝ _ (Fin 8 → ℝ) e8Rung.H = d16Rung.H ∧
    ∀ a : e8Rung.V, LinearMap.inl ℝ _ (Fin 8 → ℝ) (e8Rung.F a) = d16Rung.F (LinearMap.inl ℝ _ _ a) := by
  refine ⟨fun a b => ?_, rfl, fun _ => rfl⟩
  show B16 (a, 0) (b, 0) = RH.E8Hodge.latB a b
  rw [B16_apply]; simp

/-- **Hecke compatibility fixes the weight.** If a photon-preserving map `e : V → V'` intertwines `T p` at a prime `p`
common to two levels, their photon eigenvalues agree: `σ_{k−1}(p) = σ_{k'−1}(p)`, so `k − 1 = k' − 1`. -/
theorem weight_eq_of_hecke_vendored (L L' : WLevel) (e : L.V →ₗ[ℝ] L'.V) (he : e L.H = L'.H) {p : ℕ}
    (hp : p ∈ L.primes) (hp' : p ∈ L'.primes) (hT : e (L.T p L.H) = L'.T p (e L.H)) :
    L.weight - 1 = L'.weight - 1 := by
  rw [L.T_H p hp, map_smul, he, L'.T_H p hp'] at hT
  have hH : L'.H ≠ 0 := fun h => by have := L'.pos; simp [h] at this
  have hc := smul_left_injective ℝ hH hT
  have hp2 : 2 ≤ p := (L.primes_prime p hp).1.two_le
  have : (p : ℝ) ^ (L.weight - 1) = (p : ℝ) ^ (L'.weight - 1) := by linarith
  exact_mod_cast Nat.pow_right_injective hp2 (by exact_mod_cast this)

/-- **The E₈ and D16⁺ rungs cannot be joined Hecke-compatibly.** No photon-preserving map from the `E₈` rung to the
D16⁺ rung intertwines `T₂` (`σ₃(2) = 9 ≠ 129 = σ₇(2)`). The same holds for any two rungs of different weights sharing
a prime, e.g. `E₈` (weight 4) and level 167 (weight 2) at `p = 2`. -/
theorem e8_d16_not_hecke_vendored (e : e8Rung.V →ₗ[ℝ] d16Rung.V) (he : e e8Rung.H = d16Rung.H) :
    e (e8Rung.T 2 e8Rung.H) ≠ d16Rung.T 2 (e e8Rung.H) := fun hT => by
  have := weight_eq_of_hecke_vendored e8Rung d16Rung e he Nat.prime_two Nat.prime_two hT
  simp [e8Rung, d16Rung] at this

theorem e8_level167_not_hecke_vendored (e : e8Rung.V →ₗ[ℝ] level167W.V) (he : e e8Rung.H = level167W.H) :
    e (e8Rung.T 2 e8Rung.H) ≠ level167W.T 2 (e e8Rung.H) := fun hT => by
  have := weight_eq_of_hecke_vendored e8Rung level167W e he Nat.prime_two (Set.mem_singleton 2) hT
  simp [e8Rung, level167W, CascadeLevel.toW] at this




/-- **The weight-`k` cascade proves Mathlib's Riemann Hypothesis** (the Hodge hypothesis at the rung where the window
is visible gives `weilForm ≥ 0`, the photon-free positivity, equivalent through the hub to RH). -/
theorem rh_of_wCascade_vendored (C : WCascade) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  obtain ⟨k, hk⟩ := C.vis_exhaust x hx g hg hM
  have h := C.U_weil k x hx ⟨g, hk⟩
  have h2 := (C.L k).hodge (C.U k x ⟨g, hk⟩) (C.U_orth k x hx ⟨g, hk⟩)
  have h3 : weilForm x g = -((C.L k).B (C.U k x ⟨g, hk⟩) (C.U k x ⟨g, hk⟩)) := h
  linarith

/-- **A finite rung of dimension `n` sees at most `n − 1` independent Weil-positive photon-free windows.** At the
`E₈` rung (`dim = 10`): at most 9. -/
theorem wRung_rank_bound_vendored (C : WCascade) (k : ℕ) [FiniteDimensional ℝ (C.L k).V] {x : ℝ} (hx : 1 < x) {m : ℕ}
    (g : Fin m → ℝ → ℝ) (hg : ∀ i, g i ∈ C.vis k x)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (∑ i, v i • g i)) :
    m + 1 ≤ Module.finrank ℝ (C.L k).V :=
  window_rank_bound (C.L k).B (C.L k).H (C.L k).pos (C.vis k x) (C.U k x) (C.U_weil k x hx) g hg hpd

end RH.WLevel
