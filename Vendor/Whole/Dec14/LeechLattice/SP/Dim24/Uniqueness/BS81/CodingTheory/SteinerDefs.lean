-- PORT: from the math.inc Sphere-Packing-Lean corpus, thesis copy `intake/raw/thesis_rh/lean_rh_final/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/SteinerDefs.lean`
-- (Lean v4.28.0 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-14: "copy it from sphere packing".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Data.Finset.Card  -- PORT: was `public import Mathlib.Data.Finset.Card`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with Mathlib or the tree)

/-!
# Steiner systems (basic definitions)

We implement a minimal definition of Steiner systems, plus a notion of isomorphism via a coordinate
permutation of `Fin v`.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory
noncomputable section

/--
A Steiner system `S(t,k,v)` on `Fin v`, represented by its set of blocks as finsets.

We only record the block size and the unique-block covering property for `t`-subsets.
-/
structure SteinerSystem (v k t : ℕ) where  -- PORT: dropped `public` (module visibility)
  blocks : Set (Finset (Fin v))
  block_card : ∀ B : Finset (Fin v), B ∈ blocks → B.card = k
  cover_unique :
    ∀ S : Finset (Fin v), S.card = t →
      ∃! B : Finset (Fin v), B ∈ blocks ∧ S ⊆ B

/-- Two Steiner systems are isomorphic if their blocks are related by a permutation of `Fin v`. -/
def IsomorphicSteinerSystem (v k t : ℕ) (S₁ S₂ : SteinerSystem v k t) : Prop :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  ∃ σ : Equiv (Fin v) (Fin v),
    {B : Finset (Fin v) | B ∈ S₁.blocks} =
      {B : Finset (Fin v) | (Finset.map σ.toEmbedding B) ∈ S₂.blocks}

end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
