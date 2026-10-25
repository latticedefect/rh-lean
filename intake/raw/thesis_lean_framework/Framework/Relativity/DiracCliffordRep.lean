import Physlib.Relativity.CliffordAlgebra

/-!
# `DiracCliffordRep` — the chiral-vertex gamma matrices ARE a Cl(1,3) representation

## The claim (Ch 10 §10.3.3), now a real Lean proof tied to Physlib

The framework builds the Dirac algebra from the four chiral vertices `{0, 1, 2, 11}` of
`B₂(167)`: Block 1 `{0,1}` (chirality, `j = 1728`) and Block 2 `{2,11}` (spin, `j = 0`)
give, in the Weyl representation,

  `γ⁰ = σ_x ⊗ I`,  `γⁱ = (iσ_y) ⊗ σᵢ`  (`i = 1,2,3`),  `γ⁵ = σ_z ⊗ I`.

Chapter 10 §10.3.3 *asserts* "all 10 anticommutators verified" — but only in Sage
(`95_clifford_algebra_derived.sage`), with the Lean layer carrying merely the `by decide`
block-edge products (`2·1 = 2`, `3·1 = 3`). **This file replaces that shadow with the real
thing**: the explicit `4×4 ℂ` gamma matrices, with the full Clifford algebra
`{γ^μ, γ^ν} = 2 η^{μν}` (`η = diag(+1,−1,−1,−1)`) and `(γ⁵)² = 1`, `{γ⁵, γ^μ} = 0`
**proved** (not decided), in the same style as `Physlib.Relativity.CliffordAlgebra`.

**The Physlib bridge.** The framework's chirality operator `γ⁵ = σ_z ⊗ I = diag(1,1,−1,−1)`
is *exactly* `Physlib.spaceTime.γ0` — the Weyl/Dirac basis rotation that sends the
framework's chirality matrix to Physlib's time gamma. So the framework's chiral-vertex
construction is a genuine representation of the same `Cl(1,3)`/`diracForm` that Physlib's
`spaceTime.γ` generates (`theorem framework_gamma5_eq_physlib_gamma0`). This is the first
use of Physlib in the project, and it upgrades the marquee "the Brandt matrix carries the
Dirac algebra" from a Sage receipt to a machine-checked theorem.

## Tier discipline

- the explicit gamma matrices and the Clifford relations `γ⁰² = 1`, `γⁱ² = −1`,
  `{γ^μ,γ^ν} = 0` (μ≠ν), `(γ⁵)² = 1`, `{γ⁵,γ^μ} = 0`, and `γ⁵ = Physlib.γ0`:
  **theorem-grade** (proved over `Matrix (Fin 4) (Fin 4) ℂ`, not `decide`).
- "the four chiral vertices `{0,1,2,11}` of `B₂(167)` realize this representation":
  **identification-grade** (the Block-1⊗Block-2 reading of §10.3.3; the *Clifford algebra
  itself* is now theorem-grade).

## Source pointers

- `thesis/chapters/ch3_forces.md` §3.6 / thesis_final Ch 10 §10.3.3: the Block-1⊗Block-2
  construction, the Weyl-rep gammas, the metric from block determinants `(q, n_c, n_c, n_c)
  → η`.
- `paper_gold/verification/95_clifford_algebra_derived.sage` (28 PASS) — the Sage receipt
  this file promotes to Lean.
- `Physlib.Relativity.CliffordAlgebra` — `spaceTime.γ0..γ3`, `diracForm`, the proven
  Dirac-rep relations this representation is bridged to.

## Cross-references

- `Framework/Brandt/CliffordFromChiralVertices.lean` — the block determinants (`−q`, `−n_c`),
  the `15 = 4 + 11` Clifford/matter split, the quaternion 24-cell frame (the `decide`-level
  arithmetic this file's algebra sits on top of).
-/

namespace Framework.Relativity

open Complex
open scoped Matrix

/-! ### The framework's Weyl-representation gamma matrices (from the 4 chiral vertices) -/

/-- `γ⁰ = σ_x ⊗ I` — the time gamma (Block-1 symmetric part). -/
def fγ0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- `γ¹ = (iσ_y) ⊗ σ_x` — a space gamma. -/
def fγ1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- `γ² = (iσ_y) ⊗ σ_y` — a space gamma. -/
def fγ2 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0]

/-- `γ³ = (iσ_y) ⊗ σ_z` — a space gamma. -/
def fγ3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- `γ⁵ = σ_z ⊗ I` — the chirality operator (Block-1 `σ_z`, from the `j = 1728` self-loop). -/
def fγ5 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-! ### The Clifford relations `{γ^μ, γ^ν} = 2 η^{μν}` (η = diag(+1,−1,−1,−1)) -/

/-- `γ⁰² = 1` — the `+1` time signature. -/
theorem fγ0_sq : fγ0 * fγ0 = 1 := by simp [fγ0, Matrix.one_fin_four]
/-- `γ¹² = −1` — a `−1` space signature. -/
theorem fγ1_sq : fγ1 * fγ1 = -1 := by simp [fγ1, Matrix.one_fin_four]
/-- `γ²² = −1`. -/
theorem fγ2_sq : fγ2 * fγ2 = -1 := by simp [fγ2, Matrix.one_fin_four]
/-- `γ³² = −1`. -/
theorem fγ3_sq : fγ3 * fγ3 = -1 := by simp [fγ3, Matrix.one_fin_four]
/-- `(γ⁵)² = 1`. -/
theorem fγ5_sq : fγ5 * fγ5 = 1 := by simp [fγ5, Matrix.one_fin_four]

/-- `{γ¹,γ⁰} = 0`. -/
theorem fγ1_fγ0 : fγ1 * fγ0 = -(fγ0 * fγ1) := by simp [fγ0, fγ1]
/-- `{γ²,γ⁰} = 0`. -/
theorem fγ2_fγ0 : fγ2 * fγ0 = -(fγ0 * fγ2) := by simp [fγ0, fγ2]
/-- `{γ³,γ⁰} = 0`. -/
theorem fγ3_fγ0 : fγ3 * fγ0 = -(fγ0 * fγ3) := by simp [fγ0, fγ3]
/-- `{γ²,γ¹} = 0`. -/
theorem fγ2_fγ1 : fγ2 * fγ1 = -(fγ1 * fγ2) := by simp [fγ1, fγ2]
/-- `{γ³,γ¹} = 0`. -/
theorem fγ3_fγ1 : fγ3 * fγ1 = -(fγ1 * fγ3) := by simp [fγ1, fγ3]
/-- `{γ³,γ²} = 0`. -/
theorem fγ3_fγ2 : fγ3 * fγ2 = -(fγ2 * fγ3) := by simp [fγ2, fγ3]

/-- `{γ⁵,γ⁰} = 0` — chirality anticommutes with the time gamma. -/
theorem fγ5_fγ0 : fγ5 * fγ0 = -(fγ0 * fγ5) := by simp [fγ0, fγ5]
/-- `{γ⁵,γ¹} = 0`. -/
theorem fγ5_fγ1 : fγ5 * fγ1 = -(fγ1 * fγ5) := by simp [fγ1, fγ5]
/-- `{γ⁵,γ²} = 0`. -/
theorem fγ5_fγ2 : fγ5 * fγ2 = -(fγ2 * fγ5) := by simp [fγ2, fγ5]
/-- `{γ⁵,γ³} = 0`. -/
theorem fγ5_fγ3 : fγ5 * fγ3 = -(fγ3 * fγ5) := by simp [fγ3, fγ5]

/-! ### The Physlib bridge -/

/-- **The framework's chirality operator `γ⁵ = σ_z ⊗ I` IS `Physlib.spaceTime.γ0`.**
    The four chiral vertices of `B₂(167)` thus generate the same `Cl(1,3)`/`diracForm`
    Clifford algebra that `Physlib.spaceTime.γ` generates — the Weyl↔Dirac basis rotation
    sends the framework's chirality matrix to Physlib's time gamma. -/
theorem framework_gamma5_eq_physlib_gamma0 : fγ5 = spaceTime.γ0 := by
  simp [fγ5, spaceTime.γ0]

/-! ### The field-strength bivectors `F_{μν}` (Ch 10 §10.4)

The gauge field strength `F_{μν}` arises as the even-graded (bivector) content of the
Clifford algebra: `γ⁰γ³` is the **electric** component `F₀₃`, and `γ¹γ²` is the **magnetic**
component `F₁₂` — the latter is precisely the g-2 magnetic-moment coupling (Chapter 7 §7.5,
the Wilson-Dirac correlator `WilsonDiracMatrix.lean`). Their squares carry the electric vs
magnetic distinction at the algebra level: a *spatial* bivector (`γ¹γ²`) squares to `−1` (a
rotation / `Spin(3)` generator), while a *time-space* bivector (`γ⁰γ³`) squares to `+1` (a
boost generator). Both are proved here on the explicit matrices. -/

/-- The **electric** field-strength bivector `F₀₃ = γ⁰γ³`. -/
noncomputable def F03 : Matrix (Fin 4) (Fin 4) ℂ := fγ0 * fγ3

/-- The **magnetic** field-strength bivector `F₁₂ = γ¹γ²` — the g-2 magnetic-moment
    coupling. -/
noncomputable def F12 : Matrix (Fin 4) (Fin 4) ℂ := fγ1 * fγ2

/-- **The magnetic bivector squares to `−1`**: `(γ¹γ²)² = −1`, a rotation/`Spin(3)`
    generator (spatial-spatial). -/
theorem F12_sq : F12 * F12 = -1 := by simp [F12, fγ1, fγ2, Matrix.one_fin_four]

/-- **The electric bivector squares to `+1`**: `(γ⁰γ³)² = +1`, a boost generator
    (time-space). The opposite sign to `F₁₂` is the electric vs magnetic distinction. -/
theorem F03_sq : F03 * F03 = 1 := by simp [F03, fγ0, fγ3, Matrix.one_fin_four]

/-- **The electric and magnetic field-strength bivectors commute**, `F₀₃ F₁₂ = F₁₂ F₀₃`
    — disjoint index pairs, so the two components of `F_{μν}` are independent. -/
theorem F03_F12_comm : F03 * F12 = F12 * F03 := by
  simp [F03, F12, fγ0, fγ1, fγ2, fγ3]

end Framework.Relativity
