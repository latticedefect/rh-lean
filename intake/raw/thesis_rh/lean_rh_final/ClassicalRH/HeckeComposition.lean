import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import ClassicalRH.BrandtData

/-!
# Hecke composition at level 167 — the Brandt matrices compose

Concrete, kernel-checked (`decide`, pure trio — no `axiom`, no `sorry`,
no `native_decide`) formalization of the **Hecke composition collapse**
verified numerically 2026-08-31 (proof.md entries `hh`, `ii`):

> "Hecke composition collapses the moment: T₂T₃ = T₆ (coprime,
>  multiplicative) CONFIRMED; T₂² = T₄ + 2·I (the T_{p²} recursion)
>  CONFIRMED. So Z² = Σ … T_m T_{m'} = Σ_k a_k T_k (a single Hecke
>  combination)."

The Hecke operators at level 167 are the Brandt matrices
`B(m) = BrandtModule(167).hecke_matrix(m)` (Sage 10.x), all in one common
basis of the 15 right-ideal classes. `B(2)` is `ClassicalRH.BrandtData.B167`
(reused here, not re-declared); `B(3), B(4), B(5), B(6), B(7), B(9), B(10),
B(15)` are added below. Every matrix was re-extracted from a single
`BrandtModule(167)` object and cross-checked against the hardcoded `B167`
(`sage/248_hecke_composition.sage`, receipt `_out/248_hecke_composition.json`,
`basis_match_hecke2_eq_lean_B167 = True`), so the products below are basis-
consistent.

## What is proved (each `by decide`, kernel-checked)

* **Coprime multiplicativity** `T_m · T_n = T_{mn}` for `gcd(m,n) = 1`:
  `B(2)·B(3) = B(6)`, `B(2)·B(5) = B(10)`, `B(3)·B(5) = B(15)`
  (and `B(3)·B(2) = B(6)`, giving commutativity of a coprime pair).
* **The T_{p²} recursion** (weight 2, trivial character)
  `T_p² = T_{p²} + p·I`:  `B(2)² = B(4) + 2·I`,  `B(3)² = B(9) + 3·I`.
* **The cascade pairing traces**:  `Tr(B(2)·B(7)) = Tr(B(3)·B(5)) = 22`
  and `Tr(B(2)·B(5)) = Tr(B(3)·B(7)) = 16`.

The last two theorems **prove the exact propositions** that
`ClassicalRH.CascadeHecke` currently carries as the axioms
`cascade_pairing_22` and `cascade_pairing_16` (there written on the opaque
`axiom brandt_167 : HeckeSystem 15`); here the same numbers are discharged
from the explicit integer matrices, kernel-checked. This does not touch or
weaken the existing file — it is additive and stands on the concrete data.

These are the finite-level, arithmetic facts of the Eichler / Brandt Hecke
algebra (Eichler 1955; Gross, *Heights and the special values of L-series*,
ch. 1; Butenuth §4). They are Deligne-independent and not RH-strength: the
composition algebra of the Hecke operators at one prime, made concrete.
-/

namespace ClassicalRH.HeckeComposition

open Matrix
open ClassicalRH.BrandtData (B167)

/-! ## The Brandt / Hecke matrices B(m) at level 167

`B(2) = ClassicalRH.BrandtData.B167` (reused). Source for all of the
following: `BrandtModule(167).hecke_matrix(m)` in SageMath, one common
ideal-class basis. -/

/-- `B(3)` — the Hecke T₃ Brandt matrix at level 167 (4-regular). -/
def B3 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

/-- `B(4)` — the Hecke T₄ Brandt matrix at level 167. -/
def B4 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0],
    ![1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 0, 1],
    ![0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1],
    ![0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1]]

/-- `B(5)` — the Hecke T₅ Brandt matrix at level 167 (6-regular). -/
def B5 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0],
    ![0, 0, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    ![0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1],
    ![0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1],
    ![1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0],
    ![1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 2],
    ![0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0],
    ![0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0]]

/-- `B(6)` — the Hecke T₆ Brandt matrix at level 167 (= T₂·T₃). -/
def B6 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 2],
    ![0, 0, 1, 2, 0, 2, 0, 1, 1, 0, 2, 0, 1, 1, 1],
    ![0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 3, 1],
    ![0, 2, 0, 0, 2, 0, 2, 1, 1, 1, 0, 0, 2, 0, 1],
    ![1, 0, 1, 2, 0, 1, 1, 1, 1, 1, 0, 0, 2, 1, 0],
    ![1, 2, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 2, 2, 0],
    ![1, 0, 1, 2, 1, 1, 0, 1, 1, 1, 0, 0, 2, 1, 0],
    ![0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 2, 1, 1, 0, 0],
    ![0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 2, 1, 1, 0, 0],
    ![1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 2, 1],
    ![1, 2, 1, 0, 0, 0, 0, 2, 2, 0, 1, 0, 1, 0, 2],
    ![0, 0, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 3],
    ![0, 1, 0, 2, 2, 2, 2, 1, 1, 0, 1, 0, 0, 0, 0],
    ![0, 1, 3, 0, 1, 2, 1, 0, 0, 2, 0, 0, 0, 0, 2],
    ![1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 2, 1, 0, 2, 2]]

/-- `B(7)` — the Hecke T₇ Brandt matrix at level 167 (8-regular). -/
def B7 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 0, 2, 0, 1],
    ![0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 1, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 2, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 1, 2, 0, 1, 0, 1, 0, 0, 1, 1],
    ![0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2],
    ![0, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 1, 1, 0, 0, 3, 0, 0, 0, 0, 0, 1, 1],
    ![0, 2, 1, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
    ![0, 1, 1, 2, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 3, 0, 0],
    ![2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0],
    ![1, 1, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0]]

/-- `B(9)` — the Hecke T₉ Brandt matrix at level 167 (= T₃² − 3·I). -/
def B9 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 4, 0],
    ![0, 1, 1, 0, 1, 0, 1, 2, 2, 0, 1, 0, 2, 0, 2],
    ![0, 1, 1, 0, 1, 2, 1, 1, 1, 2, 0, 0, 0, 0, 3],
    ![0, 0, 0, 3, 1, 1, 1, 0, 0, 0, 2, 1, 2, 2, 0],
    ![0, 1, 1, 1, 1, 2, 2, 0, 1, 2, 0, 0, 1, 0, 1],
    ![0, 0, 2, 1, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0],
    ![0, 1, 1, 1, 2, 2, 1, 1, 0, 2, 0, 0, 1, 0, 1],
    ![1, 2, 1, 0, 0, 0, 1, 1, 3, 0, 1, 0, 2, 0, 1],
    ![1, 2, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1],
    ![1, 0, 2, 0, 2, 2, 2, 0, 0, 1, 0, 0, 0, 2, 1],
    ![0, 1, 0, 2, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0],
    ![0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 6, 1, 0, 3, 0],
    ![1, 2, 0, 2, 1, 0, 1, 2, 2, 0, 0, 0, 1, 1, 0],
    ![2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1, 1, 5, 0],
    ![0, 2, 3, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 3]]

/-- `B(10)` — the Hecke T₁₀ Brandt matrix at level 167 (= T₂·T₅). -/
def B10 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![2, 4, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 4, 0],
    ![2, 0, 2, 4, 0, 2, 0, 3, 3, 0, 0, 0, 0, 0, 2],
    ![0, 2, 0, 0, 5, 0, 5, 1, 1, 0, 2, 0, 0, 2, 0],
    ![0, 4, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 2],
    ![1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 2, 0, 1, 1, 2],
    ![0, 2, 0, 0, 2, 2, 2, 0, 0, 4, 2, 2, 0, 0, 2],
    ![1, 0, 5, 2, 0, 2, 0, 0, 1, 1, 2, 0, 1, 1, 2],
    ![1, 3, 1, 0, 1, 0, 0, 2, 1, 2, 1, 1, 3, 1, 1],
    ![1, 3, 1, 0, 0, 0, 1, 1, 2, 2, 1, 1, 3, 1, 1],
    ![0, 0, 0, 2, 1, 4, 1, 2, 2, 2, 0, 0, 0, 2, 2],
    ![0, 0, 2, 2, 2, 2, 2, 1, 1, 0, 4, 0, 2, 0, 0],
    ![0, 0, 0, 6, 0, 6, 0, 3, 3, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 3, 3, 0, 2, 0, 0, 4, 4],
    ![2, 0, 2, 2, 1, 0, 1, 1, 1, 2, 0, 0, 4, 2, 0],
    ![0, 2, 0, 2, 2, 2, 2, 1, 1, 2, 0, 0, 4, 0, 0]]

/-- `B(15)` — the Hecke T₁₅ Brandt matrix at level 167 (= T₃·T₅). -/
def B15 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![0, 0, 4, 0, 2, 8, 2, 0, 0, 4, 4, 0, 0, 0, 0],
    ![0, 2, 0, 2, 3, 0, 3, 1, 1, 2, 4, 2, 2, 0, 2],
    ![2, 0, 2, 4, 1, 2, 1, 2, 2, 2, 0, 0, 4, 2, 0],
    ![0, 2, 4, 4, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 6],
    ![1, 3, 1, 0, 2, 0, 1, 1, 2, 2, 1, 1, 1, 5, 3],
    ![4, 0, 2, 0, 0, 0, 0, 4, 4, 2, 0, 0, 2, 4, 2],
    ![1, 3, 1, 0, 1, 0, 2, 2, 1, 2, 1, 1, 1, 5, 3],
    ![0, 1, 2, 2, 1, 4, 2, 2, 2, 1, 5, 1, 0, 0, 1],
    ![0, 1, 2, 2, 2, 4, 1, 2, 2, 1, 5, 1, 0, 0, 1],
    ![2, 2, 2, 0, 2, 2, 2, 1, 1, 4, 0, 0, 2, 4, 0],
    ![2, 4, 0, 0, 1, 0, 1, 5, 5, 0, 2, 0, 4, 0, 0],
    ![0, 6, 0, 0, 3, 0, 3, 3, 3, 0, 0, 0, 6, 0, 0],
    ![0, 2, 4, 2, 1, 2, 1, 0, 0, 2, 4, 2, 0, 0, 4],
    ![0, 0, 2, 2, 5, 4, 5, 0, 0, 4, 0, 0, 0, 0, 2],
    ![0, 2, 0, 6, 3, 2, 3, 1, 1, 0, 0, 0, 4, 2, 0]]

/-! ## Coprime multiplicativity: `T_m · T_n = T_{mn}` for `gcd(m,n) = 1` -/

/-- **`T₂ · T₃ = T₆`** — the coprime-multiplicativity witness of proof.md `hh`.
    `B(2)·B(3) = B(6)` on the explicit Brandt matrices at level 167. -/
theorem hecke_T2_T3_eq_T6 : B167 * B3 = B6 := by decide

/-- `T₃ · T₂ = T₆` — the same product the other way (gives commutativity of
    the coprime pair `{2,3}` when combined with `hecke_T2_T3_eq_T6`). -/
theorem hecke_T3_T2_eq_T6 : B3 * B167 = B6 := by decide

/-- **`T₂ · T₅ = T₁₀`** — coprime multiplicativity for `{2,5}`. -/
theorem hecke_T2_T5_eq_T10 : B167 * B5 = B10 := by decide

/-- **`T₃ · T₅ = T₁₅`** — coprime multiplicativity for `{3,5}`. -/
theorem hecke_T3_T5_eq_T15 : B3 * B5 = B15 := by decide

/-- Hecke operators at coprime indices commute: `T₂ · T₃ = T₃ · T₂`.
    Derived from the two-sided multiplicativity above (no new `decide`). -/
theorem hecke_comm_T2_T3 : B167 * B3 = B3 * B167 :=
  hecke_T2_T3_eq_T6.trans hecke_T3_T2_eq_T6.symm

/-! ## The `T_{p²}` recursion (weight 2, trivial character): `T_p² = T_{p²} + p·I` -/

/-- **`T₂² = T₄ + 2·I`** — the `T_{p²}` recursion at `p = 2`, the second half
    of proof.md `hh`. Here `2·I = (2 : ℤ) • (1 : Matrix _ _ ℤ)`. -/
theorem hecke_T2_sq : B167 ^ 2 = B4 + (2 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  decide

/-- **`T₃² = T₉ + 3·I`** — the `T_{p²}` recursion at `p = 3`. -/
theorem hecke_T3_sq : B3 ^ 2 = B9 + (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  decide

/-! ## The cascade pairing traces

These prove the exact propositions carried as `axiom cascade_pairing_22` and
`axiom cascade_pairing_16` in `ClassicalRH.CascadeHecke` (there stated on the
opaque `axiom brandt_167 : HeckeSystem 15`), here discharged from the explicit
integer matrices — kernel-checked, pure trio. -/

/-- **`Tr(T₂·T₇) = Tr(T₃·T₅) = 22`** — the golden-fold cross-condensate
    pairing (EM↔gravity = strong↔weak). Proves `CascadeHecke.cascade_pairing_22`
    on the concrete matrices. -/
theorem cascade_pairing_22_proved :
    (B167 * B7).trace = 22 ∧ (B3 * B5).trace = 22 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **`Tr(T₂·T₅) = Tr(T₃·T₇) = 16`** — the secondary cascade pairing
    (EM↔weak = strong↔gravity). Proves `CascadeHecke.cascade_pairing_16`
    on the concrete matrices. -/
theorem cascade_pairing_16_proved :
    (B167 * B5).trace = 16 ∧ (B3 * B7).trace = 16 := by
  refine ⟨?_, ?_⟩ <;> decide

end ClassicalRH.HeckeComposition
