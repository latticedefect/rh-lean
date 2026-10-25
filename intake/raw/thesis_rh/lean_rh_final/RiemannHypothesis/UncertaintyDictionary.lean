import RiemannHypothesis.PackingCell
import RiemannHypothesis.NodeStructure
import RiemannHypothesis.MagicSpecialValues

/-!
# `UncertaintyDictionary` — the Heisenberg cell, ratified to statements

Tom-ratified 2026-07-03 ("our uncertainty Heisenberg d24, d8 should be
ratified and strengthened"). The dictionary that lived in docstrings
(PackingUncertainty/PackingCell) becomes load-bearing bundled Props: the
sign-uncertainty CELL (normalized at the origin, spectrally positive
everywhere, spatially non-positive beyond the lattice radius) with the
d8 magic function as its certified inhabitant, the Fourier ± sector pair,
and the self-dual one-cell saturation. Everything here is COMPOSITION of
kernel theorems already imported — no new analysis; the point is the
named structure the keystone's formalization runs on ("we define Deligne
with this": per-level Ramanujan enters as certificates in TowerSystem;
this module is the packing face of the same ±). Statements fixed by the
ledger; fillers may not alter them.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/UncertaintyDictionary.lean`,
ported 2026-07-03, statements unchanged (the internal `ClassicalRH.
Confluence.{PackingCell,NodeStructure,MagicSpecialValues}` imports map to
their `RiemannHypothesis.*` counterparts ported alongside this file).
-/

namespace RiemannHypothesis.UncertaintyDictionary

noncomputable section

open SpherePacking
open scoped FourierTransform SchwartzMap

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)
local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- **The sign-uncertainty cell** at radius `r`: normalized at the
origin, spectrally nonnegative everywhere, spatially nonpositive beyond
`r` (real parts, the package's convention). The Heisenberg content: one
cell, pinned at the lattice radius — the spatial face of the one-cell
law. -/
def IsUncertaintyCell {d : ℕ} (r : ℝ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : Prop :=
  f 0 = 1 ∧
  (∀ x, 0 ≤ (𝓕 ⇑f x).re) ∧
  (∀ x, r ≤ ‖x‖ → (f x).re ≤ 0)

/-- **The Fourier parity pair**: a `+1` eigenfunction and a `−1`
eigenfunction — the packing world's even/odd sectors (the same ± as the
Fricke parity of receipt 138 and the Krein (8,7); the cycle's other
face). -/
def IsFourierParityPair {d : ℕ}
    (a b : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : Prop :=
  (𝓕 ⇑a = ⇑a) ∧ (𝓕 ⇑b = -⇑b)

/-- **The d8 magic function is an uncertainty cell at the E₈ radius
√2** — normalization, spectral wall, spatial wall, all from the
imported kernel theorems (PackingCell). -/
theorem d8_cell :
    IsUncertaintyCell (Real.sqrt 2) g := by
  refine ⟨PackingCell.cell_normalization, fun x => PackingCell.cell_spectral_wall x, ?_⟩
  intro x hx
  apply PackingCell.cell_spatial_wall x
  have h2 : Real.sqrt 2 * Real.sqrt 2 ≤ ‖x‖ * ‖x‖ :=
    mul_self_le_mul_self (Real.sqrt_nonneg 2) hx
  rwa [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), ← sq] at h2

/-- **The d8 eigenfunction pair (𝓕a = a, 𝓕b = −b)** — the packing ±
sectors as one named Prop (PackingCell's sector theorems, bundled). -/
theorem d8_parity_pair :
    IsFourierParityPair (MagicFunction.FourierEigenfunctions.a)
      (MagicFunction.FourierEigenfunctions.b) := by
  refine ⟨congrArg DFunLike.coe PackingCell.sector_plus,
    congrArg DFunLike.coe PackingCell.sector_minus⟩

/-- **The d24 spatial and spectral walls** (NodeStructure's imported
cell walls for the Leech magic function, bundled): beyond radius 2 the
function is nonpositive; the transform is nonnegative everywhere. -/
theorem d24_walls :
    (∀ x : ℝ²⁴, 2 ≤ ‖x‖ → (Dim24.f x).re ≤ 0) ∧
    (∀ x : ℝ²⁴, 0 ≤ (𝓕 ⇑(Dim24.f) x).re) := by
  exact ⟨fun x hx => NodeStructure.cell24_spatial_wall x hx,
    fun x => NodeStructure.cell24_spectral_wall x⟩

/-- **The one-cell saturation is SELF-DUAL**: at radius √2 the d24
radial profile and its transform take the SAME value `1/156 =
1/(Z_A·N₊)`, and at the origin both normalize to 1 — the cell touches
both walls at once, symmetrically (PackingCell's saturation +
MagicSpecialValues' normalizations, bundled). -/
theorem d24_self_dual_saturation :
    Dim24.fRadial (Real.sqrt 2) = ((1 : ℂ) / 156) ∧
    Dim24.fhatRadial (Real.sqrt 2) = ((1 : ℂ) / 156) ∧
    Dim24.fRadial 0 = 1 ∧ Dim24.fhatRadial 0 = 1 :=
  ⟨PackingCell.cell_saturation_self_dual.1, PackingCell.cell_saturation_self_dual.2,
    MagicSpecialValues.fRadial_zero, MagicSpecialValues.fhatRadial_zero⟩

end

end RiemannHypothesis.UncertaintyDictionary
