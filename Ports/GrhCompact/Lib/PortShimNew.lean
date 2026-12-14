import Mathlib

/-! PORT: not part of grh-compact. Like `Lib.PortShim`, for the files of the whole-proof port (2026-12-14: `New.*` and the
70 `Lib` modules added then): names of grh-compact's Mathlib (`56a00585`) that our pin (`0df444a`) spells differently,
stated as theirs and proved from ours. A separate module, so that the 503 modules already built against `Lib.PortShim` are
not rebuilt; a ported file that uses one imports this module (one `-- PORT:` line). -/

/-- Their `Finset.prod_le_one₀ (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1)`; ours `Finset.prod_le_one` (same statement,
`Algebra/Order/BigOperators/GroupWithZero/Finset.lean` at both pins). -/
-- PORT: stated exactly as `OAI.PortShim` states it, so that the two ports can be imported together (Lean merges identical
-- theorems on import); an `alias` would carry `Finset.prod_le_one`'s own statement and clash.
theorem Finset.prod_le_one₀ {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
    {f : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  Finset.prod_le_one h0 h1

/-- Their `Finset.one_le_prod₀ (hf : ∀ i ∈ s, 1 ≤ f i)`; ours `Finset.one_le_prod` (same statement,
`Algebra/Order/BigOperators/GroupWithZero/Finset.lean` at both pins). -/
-- PORT: stated exactly as `OAI.PortShim` states it (see `Finset.prod_le_one₀`).
theorem Finset.one_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
    {f : ι → R} {s : Finset ι} (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.one_le_prod hf

/-- Their `HasEnoughRootsOfUnity.exists_isPrimitiveRoot`, renamed at their pin on 2026-09-28 from
`HasEnoughRootsOfUnity.exists_primitiveRoot`, which is our name (`RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean`). -/
alias HasEnoughRootsOfUnity.exists_isPrimitiveRoot := HasEnoughRootsOfUnity.exists_primitiveRoot
