-- VENDORED from intake/raw/plans_2026-11-07/brandt_joins/Joins.lean@f731d995 (whole file, sealed as it is; source sha256 d08afe1044a9a4a93ebcebc7146021cead7f6a75e161326b386d7391aac33e25): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Tower_FillM8

/-!
# Three more joins of the Brandt levels under `T₂`

A map from level `q` to level `q′` that commutes with `T₂` and with the Fricke involution (the shape of the sealed
`RH.FillM8.Map23.map23_67`) sends each `T₂`-eigenline of `q` to an eigenline of `q′` with the same eigenvalue and the same
Fricke parity. So every block of `q`'s `T₂`-polynomial, sector by sector, has to occur at `q′`.

The recorded list of such joins among the 58 prime levels of `RH.FillM8` is `23 → 67` and `23 → 199` (with level 13, which
is the photon alone). On the same integer data three more pass, and this file checks them by kernel computation:

* `17 → 113`. At 17 the Fricke involution fixes both classes and `B₂(17)` satisfies `(B − 3)(B + 1) = 0`: the photon and
  `λ = −1`. At 113 a nonzero Fricke-even integer vector is sent to its negative by `B₂(113)`.
* `19 → 37`. At 19 the Fricke involution fixes both classes and `(B − 3)B = 0`: the photon and `λ = 0`. At 37 a nonzero
  Fricke-even integer vector is killed by `B₂(37)`.
* `31 → 211`. At 31 the Fricke involution fixes all three classes and `(B − 3)(B² − B − 1) = 0`: the photon and the
  golden pair `(1 ± √5)/2`. At 211 a nonzero Fricke-even integer vector is killed by `B₂² − B₂ − 1`. As `x² − x − 1` has
  no rational root, that vector is not an eigenvector, and it spans with its image a plane in the Fricke-even sector on
  which `T₂` has polynomial `x² − x − 1`: both golden eigenvalues occur there.

Every vector here is orthogonal to the photon in the mass pairing, so each lies in the cusp part.

Only `T₂` enters. With every Hecke operator such maps between the new parts of distinct prime levels cannot exist (strong
multiplicity one, not proved here); the joins are coincidences of `T₂`-data.

All matrices act on columns, `v ↦ (∑ j, B i j * v j)ᵢ`, which is `(Matrix.of c.B).mulVec v` as in
`RH.FillM8.BrandtCert.ramanujan_abs`.
-/

set_option autoImplicit false

open Finset

namespace RH.BrandtJoins

open RH.FillM8

/-! ## The source levels: Fricke trivial, one block besides the photon -/

/-- At 17 the Fricke involution of the level data fixes every class.
Proof path: the Brandt tower route; a level with no Fricke-odd sector only needs its Fricke-even blocks to reappear. -/
theorem fr17_id : ∀ i, c17.fr i = i := by decide +kernel

/-- At 19 the Fricke involution of the level data fixes every class.
Proof path: the Brandt tower route; a level with no Fricke-odd sector only needs its Fricke-even blocks to reappear. -/
theorem fr19_id : ∀ i, c19.fr i = i := by decide +kernel

/-- At 31 the Fricke involution of the level data fixes every class.
Proof path: the Brandt tower route; a level with no Fricke-odd sector only needs its Fricke-even blocks to reappear. -/
theorem fr31_id : ∀ i, c31.fr i = i := by decide +kernel

/-- `B₂(17)² − 2·B₂(17) − 3 = 0`, i.e. `(B − 3)(B + 1) = 0`: the eigenvalues at 17 are the photon `3` and `−1`.
Proof path: the Brandt tower route; the one block of level 17 besides the photon is `λ = −1`. -/
theorem c17_poly : ∀ i k : Fin 2,
    ∑ j, c17.B i j * c17.B j k - 2 * c17.B i k - 3 * (if i = k then 1 else 0) = 0 := by decide +kernel

/-- `B₂(19)² − 3·B₂(19) = 0`, i.e. `(B − 3)B = 0`: the eigenvalues at 19 are the photon `3` and `0`.
Proof path: the Brandt tower route; the one block of level 19 besides the photon is `λ = 0`. -/
theorem c19_poly : ∀ i k : Fin 2, ∑ j, c19.B i j * c19.B j k - 3 * c19.B i k = 0 := by decide +kernel

/-- `B₂(31)³ − 4·B₂(31)² + 2·B₂(31) + 3 = 0`, i.e. `(B − 3)(B² − B − 1) = 0`: the eigenvalues at 31 are the photon `3`
and the golden pair `(1 ± √5)/2`.
Proof path: the Brandt tower route; the one block of level 31 besides the photon is `x² − x − 1`. -/
theorem c31_poly : ∀ i k : Fin 3,
    ∑ j, ∑ l, c31.B i j * c31.B j l * c31.B l k - 4 * ∑ j, c31.B i j * c31.B j k + 2 * c31.B i k
      + 3 * (if i = k then 1 else 0) = 0 := by decide +kernel

/-! ## The target levels: the same block, Fricke-even, in the cusp part -/

/-- The witness at 113. -/
def w113 : Fin 10 → ℤ := ![3, 1, 1, -1, -1, -1, 1, 1, -1, -1]

/-- The witness at 37. -/
def w37 : Fin 3 → ℤ := ![-2, 1, 1]

/-- The witness at 211. -/
def w211 : Fin 18 → ℤ := ![-2, 0, -2, 2, -2, 2, 0, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 0]

/-- `w113` is nonzero, Fricke-even, orthogonal to the photon in the mass pairing, and `B₂(113) w113 = −w113`.
Proof path: the Brandt tower route; level 17's block `λ = −1` occurs Fricke-even at 113, so `17 → 113` passes the
`T₂`- and Fricke-compatibility condition. -/
theorem join17_113 :
    w113 0 ≠ 0 ∧ (∀ i, w113 (c113.fr i) = w113 i) ∧ ∑ i, c113.mass i * w113 i = 0 ∧
      ∀ i, ∑ j, c113.B i j * w113 j = -w113 i := by decide +kernel

/-- `w37` is nonzero, Fricke-even, orthogonal to the photon in the mass pairing, and `B₂(37) w37 = 0`.
Proof path: the Brandt tower route; level 19's block `λ = 0` occurs Fricke-even at 37, so `19 → 37` passes the
`T₂`- and Fricke-compatibility condition. -/
theorem join19_37 :
    w37 0 ≠ 0 ∧ (∀ i, w37 (c37.fr i) = w37 i) ∧ ∑ i, c37.mass i * w37 i = 0 ∧
      ∀ i, ∑ j, c37.B i j * w37 j = 0 := by decide +kernel

/-- `w211` is nonzero, Fricke-even, orthogonal to the photon in the mass pairing, and `(B₂(211)² − B₂(211) − 1) w211 = 0`.
Proof path: the Brandt tower route; level 31's golden block `x² − x − 1` occurs Fricke-even at 211, so `31 → 211` passes
the `T₂`- and Fricke-compatibility condition. -/
theorem join31_211 :
    w211 0 ≠ 0 ∧ (∀ i, w211 (c211.fr i) = w211 i) ∧ ∑ i, c211.mass i * w211 i = 0 ∧
      ∀ i, ∑ j, c211.B i j * (∑ k, c211.B j k * w211 k) - ∑ j, c211.B i j * w211 j - w211 i = 0 := by
  decide +kernel

end RH.BrandtJoins
