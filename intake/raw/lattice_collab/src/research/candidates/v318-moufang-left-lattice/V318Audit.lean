import V318Native

noncomputable section
namespace DesertOctavian.V318
open DesertOctavian

/-! ### Exact scope statements (V318_MOUFANG_LEFT_LATTICE_SCOPE_V1), checked against the proofs -/

/-- The associator pinned by the scope is the committed V231 one, definitionally. -/
example : ∀ {R : Type} [CommRing R] (x y z : Fin 8 → R),
    V231.assoc x y z = star (star x y) z - star x (star y z) := fun _ _ _ => rfl

/-- (S1) left Moufang. -/
example : ∀ {R : Type} [CommRing R] (x y z : Fin 8 → R),
    star z (star x (star z y)) = star (star (star z x) z) y := @left_moufang

/-- (S2) the Λ-formula. -/
example : ∀ {R : Type} [CommRing R] (q c v : Fin 8 → R),
    normSq v • star (octConj v) (star q c) =
      star (star (star (octConj v) q) (octConj v)) (star v c) := @lambda_formula

/-- (S3) the defect split D5. -/
example : ∀ {R : Type} [CommRing R] (q c v : Fin 8 → R),
    star (octConj v) (star q c) - star (star (octConj v) q) c = V231.assoc v q c :=
  @defect_split

/-- The left-inclusion law behind S4(a) (S1 with `z = v`, then left alternativity). -/
example : ∀ {R : Type} [CommRing R] (x c v : Fin 8 → R),
    normSq v • star x (star v c) = star (octConj v) (star (star (star v x) v) c) :=
  @moufang_left_incl

/-- (S4a) native inclusion, existential form, for `latticeN v = 1`. -/
example : ∀ {v : VecZ}, latticeN v = 1 → ∀ (c x : VecZ), ∃ y : VecZ,
    latticeProduct x (latticeProduct v c) =
      latticeProduct (conjCoefficients v) (latticeProduct y c) := @left_lattice_incl_a

/-- (S4b) native inclusion, existential form, for `latticeN v = 1`. -/
example : ∀ {v : VecZ}, latticeN v = 1 → ∀ (c y : VecZ), ∃ x : VecZ,
    latticeProduct (conjCoefficients v) (latticeProduct y c) =
      latticeProduct x (latticeProduct v c) := @left_lattice_incl_b

/-- (S4a) explicit witness `y = (v x) v`. -/
example : ∀ {v : VecZ}, latticeN v = 1 → ∀ (c x : VecZ),
    latticeProduct x (latticeProduct v c) =
      latticeProduct (conjCoefficients v)
        (latticeProduct (latticeProduct (latticeProduct v x) v) c) := @left_incl_witness

/-- (S4b) explicit witness `x = (v̄ y) v̄`. -/
example : ∀ {v : VecZ}, latticeN v = 1 → ∀ (c y : VecZ),
    latticeProduct (conjCoefficients v) (latticeProduct y c) =
      latticeProduct
        (latticeProduct (latticeProduct (conjCoefficients v) y) (conjCoefficients v))
        (latticeProduct v c) := @right_incl_witness

/-- Set form `L_{vc} = v̄ · L_c` on native coefficients. -/
example : ∀ {v : VecZ}, latticeN v = 1 → ∀ (c : VecZ),
    Set.range (fun x : VecZ => latticeProduct x (latticeProduct v c)) =
      Set.range (fun y : VecZ => latticeProduct (conjCoefficients v) (latticeProduct y c)) :=
  @left_lattice_range_eq

/-- (S5) the D-law in record form. -/
example : ∀ {R : Type} [CommRing R] (q c v : Fin 8 → R),
    star (star (star (star (octConj v) q) (octConj v)) v) c =
      normSq v • star (star (octConj v) q) c := @dLaw_record

end DesertOctavian.V318

#print DesertOctavian.V231.assoc
#print DesertOctavian.star
#print DesertOctavian.normSq
#print DesertOctavian.octConj
#print DesertOctavian.latticeProduct
#print DesertOctavian.latticeVec
#print DesertOctavian.conjCoefficients
#print DesertOctavian.latticeN
#print DesertOctavian.physicalVec
#check DesertOctavian.physical_latticeProduct
#check DesertOctavian.latticeN_eval
#check DesertOctavian.star_octConj_left
#check DesertOctavian.V228.octConj_phys
#check DesertOctavian.V228.phys_injective
#check DesertOctavian.V228.star_star_octConj_right
#check DesertOctavian.V231.assoc_mul_left_right
#check DesertOctavian.V231.assoc_mul_first_mid'
#check DesertOctavian.V231.assoc_swap12
#check DesertOctavian.V231.assoc_cyclic
#check DesertOctavian.V318.left_moufang
#check DesertOctavian.V318.lambda_formula
#check DesertOctavian.V318.defect_split
#check DesertOctavian.V318.moufang_left_incl
#check DesertOctavian.V318.dLaw_record
#check DesertOctavian.V318.left_incl_witness
#check DesertOctavian.V318.right_incl_witness
#check DesertOctavian.V318.left_lattice_incl_a
#check DesertOctavian.V318.left_lattice_incl_b
#check DesertOctavian.V318.left_lattice_range_eq

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[`V318Ring, `V318Native]
  let isOwned := fun (n : Lean.Name) => ownedModules.contains (modOf n)
  let mut names : Array Lean.Name := #[]
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if isOwned name then
      names := names.push name
      for u in ci.getUsedConstantsAsSet.toList do
        if !isOwned u then
          used := used.insert u
  for modName in ownedModules do
    let count := (names.filter fun n => modOf n == modName).size
    Lean.logInfo m!"V318_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V318_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V318_DIRECT declaration={u} module={modOf u}"
    let axioms ← Lean.collectAxioms u
    Lean.logInfo m!"V318_SUPPLIER_AXIOMS declaration={u} axioms={axioms.qsort Lean.Name.lt |>.toList}"
