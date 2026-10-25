/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import ClassicalRH.HeckeComposition

/-!
# RHClose.HeckeLiterals167 — the Hecke matrices `B₁₁` and `B₁₃` at level 167, as Lean literals

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

Typed artifacts, not proofs: `BrandtModule(167).hecke_matrix(m)` for `m = 11, 13` in the same
ideal-class basis as `ClassicalRH.BrandtData.B167` and `ClassicalRH.HeckeComposition.B3 … B15`
(Sage receipt `sage/_out/291_hecke_literals_167.lean.txt`, 2026-09-03; the basis check re-emits
`B₂` and matches `B167`). Consumed by `RHClose/WidthWard.lean` for the Ward line along the width at
`q = 11` (the Ricci-flat prime, thesis Ch4 Weyl–Ricci: `a₁₁ = 0`) and `q = 13`.
-/

namespace RHClose.HeckeLiterals167

open Matrix

/-- `B(11)` — the Hecke T₁₁ Brandt matrix at level 167 (12-regular). Receipt 291. -/
def B11 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, 0],
    ![0, 1, 2, 2, 0, 2, 0, 1, 1, 1, 0, 0, 0, 2, 0],
    ![1, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 2, 2],
    ![0, 2, 0, 1, 2, 0, 2, 1, 1, 2, 0, 0, 1, 0, 0],
    ![1, 0, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 2, 0, 0],
    ![0, 2, 0, 0, 1, 2, 1, 1, 1, 0, 0, 1, 2, 1, 0],
    ![1, 0, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 2, 0, 0],
    ![1, 1, 0, 1, 1, 1, 1, 0, 0, 2, 1, 0, 1, 1, 1],
    ![1, 1, 0, 1, 1, 1, 1, 0, 0, 2, 1, 0, 1, 1, 1],
    ![0, 1, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 1],
    ![0, 0, 3, 0, 1, 0, 1, 1, 1, 2, 0, 0, 0, 2, 1],
    ![3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    ![0, 0, 0, 1, 2, 2, 2, 1, 1, 0, 0, 0, 2, 1, 0],
    ![0, 2, 2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2],
    ![0, 0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 2, 2]]

/-- `B(13)` — the Hecke T₁₃ Brandt matrix at level 167 (14-regular). Receipt 291. -/
def B13 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![2, 0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4],
    ![0, 4, 0, 0, 1, 2, 1, 1, 1, 0, 2, 0, 0, 2, 0],
    ![0, 0, 2, 2, 1, 2, 1, 2, 2, 0, 0, 0, 0, 2, 0],
    ![2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 3, 1, 0, 2, 1, 1, 1, 1, 1],
    ![0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2],
    ![1, 1, 1, 0, 3, 0, 0, 0, 1, 2, 1, 1, 1, 1, 1],
    ![0, 1, 2, 2, 1, 0, 0, 0, 2, 1, 1, 1, 2, 0, 1],
    ![0, 1, 2, 2, 0, 0, 1, 2, 0, 1, 1, 1, 2, 0, 1],
    ![0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 0, 0, 0, 2, 2],
    ![0, 2, 0, 2, 1, 0, 1, 1, 1, 0, 2, 0, 2, 0, 2],
    ![0, 0, 0, 0, 3, 0, 3, 3, 3, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 1, 2, 1, 2, 2, 0, 2, 0, 0, 2, 2],
    ![0, 2, 2, 0, 1, 2, 1, 0, 0, 2, 0, 0, 2, 2, 0],
    ![2, 0, 0, 0, 1, 2, 1, 1, 1, 2, 2, 0, 2, 0, 0]]

end RHClose.HeckeLiterals167
