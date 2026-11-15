import V318Ring

/-!
# V318 (S4): native left-lattice inclusions behind `L_{vc} = v̄ · L_c` on coefficients `VecZ`

Unchanged original objects: `latticeVec` (`OctavianLattice.lean:11`), `conjCoefficients`
(`OctavianLattice.lean:159`), `latticeN` and `latticeN_eval` (`LatticeIntegral.lean:7,100`),
`physicalVec` (`k/12`, `PhysicalLifts.lean:7`), and the accepted product bridge
`latticeProduct` / `physical_latticeProduct` (`LatticeClosure.lean:53,56`); the committed V228
native bridges `V228.octConj_phys` and `V228.phys_injective` (`ProductBlindness.lean:554,513`),
reused, not re-proved.

Here `L_c` is the set of left multiples `latticeProduct y c` (`y : VecZ`) of the native
coefficient vector `c`. For native `v` with `latticeN v = 1` and every native `c`:
* (S4a) for every `x` there is `y` with
  `latticeProduct x (latticeProduct v c) = latticeProduct (conjCoefficients v) (latticeProduct y c)`,
  with the explicit witness `y = latticeProduct (latticeProduct v x) v` (`(v x) v`, from S1 with
  left alternativity);
* (S4b) for every `y` there is `x` with
  `latticeProduct (conjCoefficients v) (latticeProduct y c) = latticeProduct x (latticeProduct v c)`,
  with the explicit witness
  `x = latticeProduct (latticeProduct (conjCoefficients v) y) (conjCoefficients v)`
  (`(v̄ y) v̄`, from S2 with `N(v) = 1`);
* hence the two sets of native products are equal (`left_lattice_range_eq`).
Structural only.
-/

noncomputable section

namespace DesertOctavian.V318

open DesertOctavian

/-! ### Explicit witnesses -/

/-- (S4a) witness: `x (v c) = v̄ (((v x) v) c)` on native coefficients, for `latticeN v = 1`. -/
theorem left_incl_witness {v : VecZ} (hv : latticeN v = 1) (c x : VecZ) :
    latticeProduct x (latticeProduct v c) =
      latticeProduct (conjCoefficients v)
        (latticeProduct (latticeProduct (latticeProduct v x) v) c) := by
  apply V228.phys_injective
  simp only [← physical_latticeProduct, ← V228.octConj_phys]
  rw [← moufang_left_incl, latticeN_eval, hv, Int.cast_one, one_smul]

/-- (S4b) witness: `v̄ (y c) = ((v̄ y) v̄) (v c)` on native coefficients, for `latticeN v = 1`. -/
theorem right_incl_witness {v : VecZ} (hv : latticeN v = 1) (c y : VecZ) :
    latticeProduct (conjCoefficients v) (latticeProduct y c) =
      latticeProduct
        (latticeProduct (latticeProduct (conjCoefficients v) y) (conjCoefficients v))
        (latticeProduct v c) := by
  apply V228.phys_injective
  simp only [← physical_latticeProduct, ← V228.octConj_phys]
  rw [← lambda_formula, latticeN_eval, hv, Int.cast_one, one_smul]

/-! ### The two inclusions (scope form) -/

/-- (S4a) `L_{vc} ⊆ v̄ · L_c`: for every `x` there is `y` with
`x (v c) = v̄ (y c)`, on native coefficients, for `latticeN v = 1`. -/
theorem left_lattice_incl_a {v : VecZ} (hv : latticeN v = 1) (c x : VecZ) :
    ∃ y : VecZ, latticeProduct x (latticeProduct v c) =
      latticeProduct (conjCoefficients v) (latticeProduct y c) :=
  ⟨latticeProduct (latticeProduct v x) v, left_incl_witness hv c x⟩

/-- (S4b) `v̄ · L_c ⊆ L_{vc}`: for every `y` there is `x` with
`v̄ (y c) = x (v c)`, on native coefficients, for `latticeN v = 1`. -/
theorem left_lattice_incl_b {v : VecZ} (hv : latticeN v = 1) (c y : VecZ) :
    ∃ x : VecZ, latticeProduct (conjCoefficients v) (latticeProduct y c) =
      latticeProduct x (latticeProduct v c) :=
  ⟨latticeProduct (latticeProduct (conjCoefficients v) y) (conjCoefficients v),
    right_incl_witness hv c y⟩

/-- `L_{vc} = v̄ · L_c` as sets of native coefficient vectors, for `latticeN v = 1`. -/
theorem left_lattice_range_eq {v : VecZ} (hv : latticeN v = 1) (c : VecZ) :
    Set.range (fun x : VecZ => latticeProduct x (latticeProduct v c)) =
      Set.range (fun y : VecZ => latticeProduct (conjCoefficients v) (latticeProduct y c)) := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := left_lattice_incl_a hv c x
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := left_lattice_incl_b hv c y
    exact ⟨x, hx.symm⟩

end DesertOctavian.V318
