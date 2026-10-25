import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import ClassicalRH.BrandtData
import ClassicalRH.Confluence.GoldenCycleWitness
import ClassicalRH.Confluence.EichlerMetric

/-!
# `TowerSystem` — the tower as the formal object; 167 its first instance

Tom-ratified 2026-07-03 ("shouldn't we be getting rid of 167 and just be
using the towers" — demote, don't delete: the tower is the structure,
167 is where the cascade lands). A `BrandtSystem` bundles the
receipted-universal laws of the crystal tower — the Eichler relation
(70/70 levels), the Fricke involution commuting with the operator (every
scanned level, 137/138), the Ward row sums (the photon line) — as a
structure; theorems are proved ONCE for every level, and each level
enters by kernel certificate. `B167System` is the first certified
inhabitant, assembled from this tree's own literals. The muon (251), the
tau (1319), and any level join by one receipt each — the same pattern as
FrickeWitness. Later extension (registered): a per-level `ramanujan`
certificate field — Deligne defined by certificate ("we define Deligne
with this"). Statements fixed by the ledger; fillers may not alter them.
-/

namespace ClassicalRH.Confluence.TowerSystem

open Matrix

/-- **A Brandt system**: the crystal tower's universal laws at one
level, bundled — operator `B`, Fricke involution `W`, positive Eichler
weights `w`, with the Eichler relation `B·D = D·Bᵀ` (entrywise:
`B i j · w j = w i · B j i`), the involution law, the commutation, and
the Ward row sums (the photon line at q = 2). -/
structure BrandtSystem (n : ℕ) where
  /-- the Brandt operator (the crystal's flip at q = 2) -/
  B : Matrix (Fin n) (Fin n) ℤ
  /-- the Fricke involution (the functional-equation reflection) -/
  W : Matrix (Fin n) (Fin n) ℤ
  /-- the Eichler weights (the monodromy masses) -/
  w : Fin n → ℤ
  /-- weights are positive -/
  weights_pos : ∀ i, 0 < w i
  /-- the Eichler relation `B·diag(w) = diag(w)·Bᵀ` — self-adjointness
  in the weighted metric, entrywise -/
  eichler : ∀ i j, B i j * w j = w i * B j i
  /-- the Fricke matrix is an involution -/
  involution : W * W = 1
  /-- the Fricke involution commutes with the operator -/
  commutes : W * B = B * W
  /-- the Ward identity: every row sums to `3 = σ₁(2)` — the photon
  line -/
  rows : ∀ i, ∑ j, B i j = 3

/-- **The photon eigenvector, once for every level**: the all-ones
vector is a `3`-eigenvector of any Brandt system's operator — the Ward
identity in eigenvector form, proved from the structure alone. -/
theorem photon_eigen {n : ℕ} (S : BrandtSystem n) :
    S.B *ᵥ (fun _ => (1 : ℤ)) = fun _ => (3 : ℤ) := by
  funext i
  simp [Matrix.mulVec, dotProduct, mul_one]
  exact S.rows i

/-- **The Fricke involution fixes the photon direction, once for every
level**: `W·(B·1) = B·(W·1)` combined with the photon eigenvalue —
`W·1` is again a `3`-eigenvector of `B`. (The full `W·1 = 1` needs
per-level data; this is the structurally-forced half.) -/
theorem fricke_preserves_photon_eigenspace {n : ℕ} (S : BrandtSystem n) :
    S.B *ᵥ (S.W *ᵥ (fun _ => (1 : ℤ))) = (3 : ℤ) • (S.W *ᵥ (fun _ => (1 : ℤ))) := by
  rw [Matrix.mulVec_mulVec, ← S.commutes, ← Matrix.mulVec_mulVec, photon_eigen S]
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]

/-- The Eichler weights at level 167 (receipts 124/126/128: w₀ = 2,
w₁₁ = 3, all others 1 — the two CM classes carry the excess). -/
def w167 : Fin 15 → ℤ :=
  ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1]

/-- **Level 167 — the first certified inhabitant of the tower**: the
tree's own literals (`BrandtData.B167`, `GoldenCycleWitness.W`) with
every law a kernel certificate. -/
noncomputable def B167System : BrandtSystem 15 where
  B := ClassicalRH.BrandtData.B167
  W := ClassicalRH.Confluence.GoldenCycleWitness.W
  w := w167
  weights_pos := by decide
  eichler := by decide
  involution := by decide
  commutes := by decide
  rows := by decide

/-! ## The real-spectrum wrapper

`EichlerMetric.quasi_hermitian_real_spectrum` (`C1`) is proved for an abstract
Eichler relation `B * diagonal d = diagonal d * Bᵀ` with `d` strictly positive;
a `BrandtSystem`'s `eichler`/`weights_pos` fields supply exactly that data,
entrywise. This wraps the general theorem once for every level in the tower. -/

/-- **Every Brandt system in the tower has a real spectrum.** All eigenvalues
of `S.B` (cast to `ℝ`) are real, with multiplicity, witnessed by an explicit
Hermitian conjugate sharing its characteristic polynomial — the quasi-Hermitian
argument of `EichlerMetric.quasi_hermitian_real_spectrum`, instantiated at
`S.eichler` and `S.weights_pos`, once for any level. -/
theorem BrandtSystem.forced_real_spectrum {n : ℕ} (S : BrandtSystem n) :
    ∃ (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsHermitian),
      (S.B.map (Int.cast : ℤ → ℝ)).charpoly = C.charpoly ∧
      (S.B.map (Int.cast : ℤ → ℝ)).charpoly.roots =
        Multiset.map (RCLike.ofReal ∘ hC.eigenvalues₀) Finset.univ.val := by
  apply ClassicalRH.Confluence.EichlerMetric.quasi_hermitian_real_spectrum
    (S.B.map (Int.cast : ℤ → ℝ)) (fun i => (S.w i : ℝ))
    (fun i => by show (0 : ℝ) < (S.w i : ℝ); exact_mod_cast S.weights_pos i)
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.transpose_apply]
  exact_mod_cast S.eichler i j

end ClassicalRH.Confluence.TowerSystem
