/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.BrandtTowerWitness

/-!
# `RHClose.ScaffoldTmRetired` — `scaffold_Tm167` is a one-line theorem

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus
(and Mathlib under it) almost always already contains or has REDUCED what you are about to build.
Search under MATHEMATICAL names; name the corpus file the work stands on; absence claims require an
exhaustive SHOWN search. THE THIRD CORPUS: `ClassicalRH/`, `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/` are corpora under the SAME rule.

## The axiom, and why it never needed to be one

`RiemannHypothesis/BrandtTowerWitness.lean:360` declares

    axiom scaffold_Tm167 :
      ∃ Tm : ℕ → Matrix (Fin 15) (Fin 15) ℝ, (∀ m, (Tm m).IsHermitian) ∧ Tm 2 = S2_167

and its docstring justifies it by a named gap — "the Brandt matrices at `m > 2`, present in no
corpus" (cited from `BornKreinWitness.lean`) — proposing to discharge it by computing `B_p(m)` for
every `m > 2`.

**No such computation is required.** The statement is an EXISTENTIAL over ALL functions
`ℕ → Matrix (Fin 15) (Fin 15) ℝ`, constrained only by Hermitian-ness at every index and by its value
at `m = 2`. The constant function `fun _ => S2_167` satisfies both clauses immediately:
`S2_167_isHermitian` is proved at `BrandtTowerWitness.lean:292`, and `Tm 2 = S2_167` is `rfl`. The
axiom's own docstring already says it "asserts EXISTENCE only, carrying no numeric content beyond
`m = 2`" — which is exactly why it is vacuous.

**Two false absence claims are attached to it and are recorded here.** `BornKreinWitness.lean:54`
("the Brandt matrices at `m > 2`, present in no corpus") and `BrandtTowerWitness.lean:90` ("absent
from every corpus") are both FALSE: `ClassicalRH/HeckeComposition.lean` declares
`B3, B4, B5, B6, B7, B9, B10, B15` as explicit `Matrix (Fin 15) (Fin 15) ℤ` literals in the same
ideal-class basis as `B167`, with `decide`-checked composition laws; `RHClose/HeckeLiterals167.lean`
adds `B11` and `B13`. Those matrices are genuinely useful — they would let `brandtLevel167` carry
CONCRETE Hecke operators for `m ≤ 15` rather than the constant extension below — but they were never
needed to retire the axiom.

**Scope.** This retires the axiom as stated. It does NOT supply Hecke content at `m ≠ 2`: the witness
is constant, so any downstream consumer that needs `Tm m` to be the actual `m`-th Hecke operator gets
nothing from it. That is a property of the axiom's statement, not of this proof.
-/

namespace RHClose.ScaffoldTmRetired

open RiemannHypothesis RiemannHypothesis.BrandtTowerWitness

/-- **`scaffold_Tm167`, proved.** The constant family `fun _ => S2_167` witnesses the existential. -/
theorem scaffold_Tm167_holds :
    ∃ Tm : ℕ → Matrix (Fin 15) (Fin 15) ℝ,
      (∀ m, (Tm m).IsHermitian) ∧ Tm 2 = S2_167 :=
  ⟨fun _ => S2_167, fun _ => S2_167_isHermitian, rfl⟩

end RHClose.ScaffoldTmRetired
