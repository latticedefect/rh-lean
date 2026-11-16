-- VENDORED from intake/raw/plans_2026-11-05/dimension_collapse/DimCascade.lean@e40c33bb (whole file, sealed as it is; source sha256 fd5fc63e69b77a508e5dca7376134b40ca9e7cf6b1a5274be150a784db4d27ab): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Definitions.Def_RH_CascadeBridge
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_CascadeBridge_window_rank_bound

/-!
# The dimensional cascade as the bridge, in Tom's order (2026-11-05)

Tom: "its not the first level". In the theory (header of `Vendor/Nov02/CascadeBridge.lean`) the Myers–Perry cascade runs
`d = 8k`: `d = 8, 16, 24, 32` ↔ `E₈, D16⁺, Leech, BW32`, spin counts `3, 7, 11, 15`, and at `d = 32` the count
`15 = H(167) = dim B₂(167)` is the level-167 Brandt model. The frozen `CascadeBridge` puts level 167 at `first` (the bottom
of the tower). Here the rungs are indexed by `k : ℕ` with `d = 8(k + 1)`, and level 167 is rung `k = 3` (`d = 32`), not
the first. The bridge fields (`vis`, `U`, `U_weil`, `U_orth`, Fricke/Hecke/transition compatibility) are those of
`CascadeBridge`, re-indexed.

Proved: `rh_of_dimCascade` (a cascade gives `RiemannHypothesis`, through the sealed hub, by the Hodge hypothesis at the
rung where the window is visible); `rung_rank_bound` (a finite rung of dimension `n` sees at most `n − 1` Weil-positive
windows); `cascade_continues` (if the Weil form has infinite rank on photon-free windows at one support, the rung
dimensions are unbounded, so the cascade cannot stop at `d = 32`, whose dimension is 15).

Straight: the cascade is the hypothesis; nothing here constructs a rung `k ≠ 3` as a `CascadeLevel`, nor `U`. The sealed
lattice rungs (`mellin_P8reg_eq_zero_iff_zeta`, `mellin_P16reg_eq_zero_iff_zeta`) are Mellin spectra, not bilinear forms
with a photon; turning the `E₈` / `D16⁺` / Leech rungs into `CascadeLevel`s is the open construction. Intake (not built).
-/

set_option linter.dupNamespace false

namespace RH.DimCascade

open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- Rung `k` of the cascade sits in dimension `d = 8(k + 1)`: `d = 8, 16, 24, 32` for `k = 0, 1, 2, 3`. -/
def dim (k : ℕ) : ℕ := 8 * (k + 1)

/-- The rung carrying the level-167 Brandt model: `d = 32`. -/
def rung167 : ℕ := 3

theorem dim_rung167 : dim rung167 = 32 := rfl

/-- **The dimensional cascade.** Rungs `L k` (`d = 8(k + 1)`), each a finite natural Hodge model (photon `H`, Hodge
hypothesis, Fricke, Hecke), with isometric transition maps up the cascade compatible with `B`, `H`, `F`, `T`; the
`d = 32` rung is the level-167 Brandt model; and for each support `x > 1` an exhausting family `vis k x` of photon-free
windows with LINEAR maps `U k x : vis k x → V_k`, `weilForm x g = −B_k(U g, U g)`, `U g ⟂ H_k`, Fricke-fixed,
intertwining `heckeW` with `T p`, compatible with the transition maps. -/
structure DimCascade where
  L : ℕ → CascadeLevel
  e : ∀ {k j : ℕ}, k ≤ j → (L k).V →ₗ[ℝ] (L j).V
  e_id : ∀ {k : ℕ} (h : k ≤ k) (v : (L k).V), e h v = v
  e_comp : ∀ {k j l : ℕ} (h₁ : k ≤ j) (h₂ : j ≤ l) (v : (L k).V), e h₂ (e h₁ v) = e (h₁.trans h₂) v
  e_B : ∀ {k j : ℕ} (h : k ≤ j) (a b : (L k).V), (L j).B (e h a) (e h b) = (L k).B a b
  e_H : ∀ {k j : ℕ} (h : k ≤ j), e h (L k).H = (L j).H
  e_F : ∀ {k j : ℕ} (h : k ≤ j) (v : (L k).V), e h ((L k).F v) = (L j).F (e h v)
  e_T : ∀ {k j : ℕ} (h : k ≤ j) (p : ℕ), p ∈ (L k).primes → p ∈ (L j).primes →
    ∀ v : (L k).V, e h ((L k).T p v) = (L j).T p (e h v)
  eq167 : ∃ φ : (L rung167).V ≃ₗ[ℝ] (Fin 15 → ℝ),
    (∀ a b, (L rung167).B a b = L167.BH (φ a) (φ b)) ∧ φ (L rung167).H = L167.massR
  vis : ℕ → ℝ → Submodule ℝ (ℝ → ℝ)
  vis_window : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g ∈ vis k x, IsWindow x g ∧ poleMoment g = 0
  vis_mono : ∀ {k j : ℕ}, k ≤ j → ∀ x, vis k x ≤ vis j x
  vis_exhaust : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ∃ k, g ∈ vis k x
  U : ∀ (k : ℕ) (x : ℝ), vis k x →ₗ[ℝ] (L k).V
  U_orth : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, (L k).B (U k x g) (L k).H = 0
  U_weil : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, weilForm x g = -((L k).B (U k x g) (U k x g))
  U_F : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, (L k).F (U k x g) = U k x g
  U_T : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ p ∈ (L k).primes, ∀ g h : vis k x,
    (h : ℝ → ℝ) = heckeW p g → U k x h = (L k).T p (U k x g)
  U_compat : ∀ {k j : ℕ} (h : k ≤ j) (x : ℝ) (g : vis k x),
    e h (U k x g) = U j x (Submodule.inclusion (vis_mono h x) g)

/-- **The dimensional cascade proves Mathlib's Riemann Hypothesis.** A photon-free window `g` at support `x` is visible
at some rung `k`; there `weilForm x g = −B_k(U g, U g)` with `U g ⟂ H_k`, and the Hodge hypothesis of rung `k` gives
`B_k(U g, U g) ≤ 0`; so `weilForm x g ≥ 0`, the photon-free positivity, equivalent through the hub to RH. -/
theorem rh_of_dimCascade (C : DimCascade) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  obtain ⟨k, hk⟩ := C.vis_exhaust x hx g hg hM
  have h := C.U_weil k x hx ⟨g, hk⟩
  have h2 := (C.L k).hodge (C.U k x ⟨g, hk⟩) (C.U_orth k x hx ⟨g, hk⟩)
  have h3 : weilForm x g = -((C.L k).B (C.U k x ⟨g, hk⟩) (C.U k x ⟨g, hk⟩)) := h
  linarith

/-- **A finite rung of dimension `n` sees at most `n − 1` independent Weil-positive photon-free windows.** -/
theorem rung_rank_bound (C : DimCascade) (k : ℕ) [FiniteDimensional ℝ (C.L k).V] {x : ℝ} (hx : 1 < x) {m : ℕ}
    (g : Fin m → ℝ → ℝ) (hg : ∀ i, g i ∈ C.vis k x)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (∑ i, v i • g i)) :
    m + 1 ≤ Module.finrank ℝ (C.L k).V :=
  window_rank_bound (C.L k).B (C.L k).H (C.L k).pos (C.vis k x) (C.U k x) (C.U_weil k x hx) g hg hpd

/-- **The cascade does not stop.** If the rungs are finite-dimensional and the Weil form has infinite rank on photon-free
windows at a support `x > 1`, then for every `m` some rung has dimension at least `m + 1`. In particular the cascade
cannot end at the `d = 32` rung (dimension 15). -/
theorem cascade_continues (C : DimCascade) [∀ k, FiniteDimensional ℝ (C.L k).V] {x : ℝ} (hx : 1 < x)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, IsWindow x (g i)) (hM : ∀ i, poleMoment (g i) = 0)
    (hpd : ∀ (m : ℕ) (v : Fin m → ℝ), v ≠ 0 → 0 < weilForm x (∑ i, v i • g i.val)) (m : ℕ) :
    ∃ k, m + 1 ≤ Module.finrank ℝ (C.L k).V := by
  have hex : ∀ i, ∃ k, g i ∈ C.vis k x := fun i => C.vis_exhaust x hx (g i) (hg i) (hM i)
  choose idx hidx using hex
  refine ⟨(Finset.univ : Finset (Fin m)).sup (fun i => idx i.val), ?_⟩
  refine rung_rank_bound C _ hx (fun i : Fin m => g i.val) (fun i => ?_) (hpd m)
  exact C.vis_mono (Finset.le_sup (f := fun i : Fin m => idx i.val) (Finset.mem_univ i)) x (hidx i.val)

end RH.DimCascade
