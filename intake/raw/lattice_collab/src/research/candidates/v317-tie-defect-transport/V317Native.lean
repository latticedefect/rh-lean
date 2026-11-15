import V317Involution

/-!
# V317 (S6, S7): native tie-defect transport on lattice coefficients `VecZ`

Unchanged original objects: `latticeVec` (`OctavianLattice.lean:11`), `conjCoefficients`
(`OctavianLattice.lean:159`), `latticeN` and `latticeN_eval` (`LatticeIntegral.lean:7`),
`physicalVec` (`k/12`, `PhysicalLifts.lean:7`), and the accepted product bridge
`latticeProduct` / `physical_latticeProduct` (`LatticeClosure.lean:53,56`); the committed V228
native bridges `V228.octConj_phys`, `V228.latticeN_latticeProduct`,
`V228.latticeN_conjCoefficients`, `V228.conjCoefficients_involutive`, `V228.phys_injective`
(`ProductBlindness.lean`), reused, not re-proved.

For native `q c v : VecZ`, the transported source is
`latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c)`:
* its physical vector is the physical transport `(q̂ v̂̄)(v̂ ĉ)` (`phys_transport`);
* (S6) `latticeN` of it is `latticeN v ^ 2 * latticeN (latticeProduct q c)`, and its real
  coordinate (physical, and the integer `latticeVec` coordinate) is `latticeN v` times that of
  `latticeProduct q c`; for a unit `latticeN v = 1` both are equal;
* (S7) for a unit, transport by `conjCoefficients v` returns the native record `(q, c)`.
Structural only.
-/

noncomputable section

namespace DesertOctavian.V317

open DesertOctavian
open scoped BigOperators

/-! ### The native transported source -/

/-- The native transported source is the physical transport of the native record. -/
theorem phys_transport (q c v : VecZ) :
    physicalVec (latticeVec
        (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c))) =
      star (star (physicalVec (latticeVec q)) (octConj (physicalVec (latticeVec v))))
        (star (physicalVec (latticeVec v)) (physicalVec (latticeVec c))) := by
  rw [← physical_latticeProduct, ← physical_latticeProduct, ← physical_latticeProduct,
    V228.octConj_phys]

/-- (S6) Norm of the native transported source. -/
theorem latticeN_transport (q c v : VecZ) :
    latticeN (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c)) =
      latticeN v ^ 2 * latticeN (latticeProduct q c) := by
  simp only [V228.latticeN_latticeProduct, V228.latticeN_conjCoefficients]
  ring

/-- (S6) For a unit `v`, the transported source has the same `latticeN` as `latticeProduct q c`. -/
theorem latticeN_transport_unit {q c v : VecZ} (hv : latticeN v = 1) :
    latticeN (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c)) =
      latticeN (latticeProduct q c) := by
  rw [latticeN_transport, hv]
  ring

/-- (S6) Real coordinate of the native transported source (physical vector `k/12`). -/
theorem phys_transport_coord0 (q c v : VecZ) :
    physicalVec (latticeVec
        (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c))) 0 =
      (latticeN v : ℝ) * physicalVec (latticeVec (latticeProduct q c)) 0 := by
  rw [phys_transport, transport_trace, latticeN_eval, physical_latticeProduct]

/-- (S6) For a unit `v`, the transported source has the same real coordinate. -/
theorem phys_transport_coord0_unit {q c v : VecZ} (hv : latticeN v = 1) :
    physicalVec (latticeVec
        (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c))) 0 =
      physicalVec (latticeVec (latticeProduct q c)) 0 := by
  rw [phys_transport_coord0, hv, Int.cast_one, one_mul]

/-- (S6) The same law on the integer coordinates `latticeVec` (scale 12). -/
theorem latticeVec_transport_coord0 (q c v : VecZ) :
    latticeVec (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c)) 0 =
      latticeN v * latticeVec (latticeProduct q c) 0 := by
  have h := phys_transport_coord0 q c v
  simp only [physicalVec, castZ, Pi.smul_apply, smul_eq_mul] at h
  have h' : ((latticeVec (latticeProduct (latticeProduct q (conjCoefficients v))
      (latticeProduct v c)) 0 : ℤ) : ℝ) =
      ((latticeN v * latticeVec (latticeProduct q c) 0 : ℤ) : ℝ) := by
    push_cast
    linear_combination 12 * h
  exact_mod_cast h'

/-- (S6) For a unit `v`, the integer real coordinate is preserved. -/
theorem latticeVec_transport_coord0_unit {q c v : VecZ} (hv : latticeN v = 1) :
    latticeVec (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c)) 0 =
      latticeVec (latticeProduct q c) 0 := by
  rw [latticeVec_transport_coord0, hv, one_mul]

/-! ### (S7) native inverse transport for a unit -/

/-- (S7) First slot: `(q · v̄) · v = q` for a unit `v` (with `v = conj (conj v)`). -/
theorem transport_inverse_left {q v : VecZ} (hv : latticeN v = 1) :
    latticeProduct (latticeProduct q (conjCoefficients v))
      (conjCoefficients (conjCoefficients v)) = q := by
  rw [V228.conjCoefficients_involutive]
  apply V228.phys_injective
  rw [← physical_latticeProduct, ← physical_latticeProduct, ← V228.octConj_phys,
    star_octConj_star_right, latticeN_eval, hv, Int.cast_one, one_smul]

/-- (S7) Second slot: `v̄ · (v · c) = c` for a unit `v`. -/
theorem transport_inverse_right {c v : VecZ} (hv : latticeN v = 1) :
    latticeProduct (conjCoefficients v) (latticeProduct v c) = c := by
  apply V228.phys_injective
  rw [← physical_latticeProduct, ← physical_latticeProduct, ← V228.octConj_phys,
    star_octConj_left, latticeN_eval, hv, Int.cast_one, one_smul]

end DesertOctavian.V317
