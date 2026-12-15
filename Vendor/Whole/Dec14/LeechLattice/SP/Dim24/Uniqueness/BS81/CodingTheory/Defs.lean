-- PORT: from the math.inc Sphere-Packing-Lean corpus, thesis copy `intake/raw/thesis_rh/lean_rh_final/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/Defs.lean`
-- (Lean v4.28.0 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-14: "copy it from sphere packing".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Data.Finset.Basic  -- PORT: was `public import Mathlib.Data.Finset.Basic`
import Mathlib.Data.ZMod.Basic  -- PORT: was `public import Mathlib.Data.ZMod.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with Mathlib or the tree)

/-!
# Coding theory primitives for BS81

We only formalize the minimal API BS81 use:
- binary words of length `n`,
- Hamming weight and distance,
- (linear) binary codes as subsets/subspaces,
- and a few counting bounds/uniqueness statements specialized to the Golay code / Witt designs.
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory
noncomputable section

/-!
## Binary words
-/

/-- A binary word of length `n`. -/
abbrev BinWord (n : ℕ) := Fin n → ZMod 2  -- PORT: dropped `public` (module visibility)

/-- Hamming weight of a binary word. -/
def weight {n : ℕ} (w : BinWord n) : ℕ :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  (Finset.univ.filter (fun i : Fin n => w i = 1)).card

/-- Hamming distance between binary words, computed as the weight of the pointwise sum. -/
def hammingDist {n : ℕ} (w₁ w₂ : BinWord n) : ℕ :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  weight (n := n) (fun i => w₁ i + w₂ i)

/-!
## Codes
-/

/-- A (binary) code of length `n`, as a set of words. -/
abbrev Code (n : ℕ) := Set (BinWord n)  -- PORT: dropped `public` (module visibility)

/-- Predicate asserting that a code is linear over `ZMod 2`. -/
def IsLinearCode {n : ℕ} (C : Code n) : Prop :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  (0 : BinWord n) ∈ C ∧
    (∀ x y : BinWord n, x ∈ C → y ∈ C → (fun i => x i + y i) ∈ C)

/-- The minimum distance of a code, defined as an infimum over distances between distinct
codewords. -/
def minDist {n : ℕ} (C : Code n) : ℕ :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  sInf {d : ℕ | ∃ x y : BinWord n, x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ hammingDist x y = d}

end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
