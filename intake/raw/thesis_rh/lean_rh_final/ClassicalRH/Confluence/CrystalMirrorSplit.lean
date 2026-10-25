import ClassicalRH.Confluence.MirrorSplit
import ClassicalRH.Confluence.GoldenCycleWitness
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# `CrystalMirrorSplit` — the crystal's own Fricke `−1` pair instantiates the mirror split

`SplitSquareDictionary.lean`'s docstring names, in prose only, a "crystal twin" of
`MirrorSplit.mirror_split_negative`: `GoldenCycleWitness.v1 = e₄ − e₆` and
`v2 = e₇ − e₈`, the golden block's two Fricke-swap-difference eigenvectors (both at
Fricke eigenvalue `−1`, `GoldenCycleWitness.fricke_parity`). No Lean statement
connected them. This file writes that connection: `v1R, v2R` (the `ℝ`-cast of `v1, v2`
into `EuclideanSpace ℝ (Fin 15)`, the crystal's own coordinate space under the
standard inner product) are linearly independent (disjoint support: `v1` is
supported on `{4, 6}`, `v2` on `{7, 8}`), so `mirror_split_negative` instantiates
directly: the discrete two-leg form `x ↦ 2⟨v1R, x⟩⟨v2R, x⟩` on the crystal's own
space admits a strictly negative direction.

## Honest scope

This is a fact about the DISCRETE crystal's own 15-dimensional coordinate space,
under its OWN two `−1`-eigenvectors. It is not, by itself, a fact about `weilForm`
or about any continuous window function — `mirror_split_negative`'s abstract `a, b`
are elsewhere instantiated with the FE-mirror legs of a window `g : ℝ → ℝ`
(`w ↦ e^{-σw}`, `w ↦ e^{-(1-σ)w}`), a continuous object with a live analytic
connection to `ζ`; here they are instantiated with two fixed integer vectors in a
finite-dimensional space with no established bridge to that continuous side. The
crystal-side and window-side instantiations of the SAME abstract lemma sit next to
each other honestly, not composed into one.
-/

namespace ClassicalRH.Confluence.CrystalMirrorSplit

open Matrix ClassicalRH.Confluence

/-- `v1`, cast into the crystal's own Euclidean coordinate space. -/
noncomputable def v1R : EuclideanSpace ℝ (Fin 15) :=
  WithLp.toLp 2 (fun i => (GoldenCycleWitness.v1 i : ℝ))

/-- `v2`, cast into the crystal's own Euclidean coordinate space. -/
noncomputable def v2R : EuclideanSpace ℝ (Fin 15) :=
  WithLp.toLp 2 (fun i => (GoldenCycleWitness.v2 i : ℝ))

private theorem v1_at_4 : GoldenCycleWitness.v1 4 = 1 := by decide
private theorem v2_at_4 : GoldenCycleWitness.v2 4 = 0 := by decide
private theorem v1_at_7 : GoldenCycleWitness.v1 7 = 0 := by decide
private theorem v2_at_7 : GoldenCycleWitness.v2 7 = 1 := by decide

/-- **`v1R`, `v2R` are linearly independent** — disjoint support (`v1` is `1` at
index `4` where `v2` is `0`; `v2` is `1` at index `7` where `v1` is `0`, kernel-checked
on the integer data), so no nontrivial combination `s•v1R + t•v2R = 0` is possible. -/
theorem v1R_v2R_linearIndependent :
    LinearIndependent ℝ ![v1R, v2R] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h4 : (s • v1R + t • v2R) 4 = (0 : EuclideanSpace ℝ (Fin 15)) 4 := by rw [hst]
  have h7 : (s • v1R + t • v2R) 7 = (0 : EuclideanSpace ℝ (Fin 15)) 7 := by rw [hst]
  change s * v1R 4 + t * v2R 4 = 0 at h4
  change s * v1R 7 + t * v2R 7 = 0 at h7
  change s * (GoldenCycleWitness.v1 4 : ℝ) + t * (GoldenCycleWitness.v2 4 : ℝ) = 0 at h4
  change s * (GoldenCycleWitness.v1 7 : ℝ) + t * (GoldenCycleWitness.v2 7 : ℝ) = 0 at h7
  rw [v1_at_4, v2_at_4] at h4
  rw [v1_at_7, v2_at_7] at h7
  push_cast at h4 h7
  constructor
  · linarith
  · linarith

/-- **The crystal's own mirror split**: the discrete two-leg form built from the
golden block's Fricke `−1` pair `(v1, v2)` admits a strictly negative direction on
the crystal's 15-dimensional coordinate space — `MirrorSplit.mirror_split_negative`
instantiated at the crystal's own eigenvectors, closing the "crystal twin" the
`SplitSquareDictionary` docstring names but does not formalize. -/
theorem crystal_mirror_split_negative :
    ∃ x : EuclideanSpace ℝ (Fin 15), 2 * (inner ℝ v1R x : ℝ) * (inner ℝ v2R x : ℝ) < 0 :=
  MirrorSplit.mirror_split_negative v1R v2R v1R_v2R_linearIndependent

end ClassicalRH.Confluence.CrystalMirrorSplit
