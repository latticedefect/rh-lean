import V317Native

noncomputable section
namespace DesertOctavian.V317
open DesertOctavian

/-! ### Exact scope statements (V317_TIE_DEFECT_LEAN_SCOPE_V1), checked against the proofs -/

/-- The associator pinned by the scope is the committed V231 one, definitionally. -/
example : ∀ {R : Type} [CommRing R] (x y z : Fin 8 → R),
    V231.assoc x y z = star (star x y) z - star x (star y z) := fun _ _ _ => rfl

/-- Coordinate 0 is the real part (committed V228/V231 lemmas, reused). -/
example : ∀ {R : Type} [CommRing R] (w : Fin 8 → R), star V228.e0 w = w := @V228.star_e0_left
example : ∀ {R : Type} [CommRing R] (x : Fin 8 → R), star x V228.e0 = x := @V228.star_e0_right
example : ∀ {R : Type} [CommRing R] (x : Fin 8 → R), V228.polar x V228.e0 = 2 * x 0 :=
  @V228.polar_e0
example : ∀ {R : Type} [CommRing R] (x : Fin 8 → R),
    octConj x = (2 * x 0) • (V228.e0 : Fin 8 → R) - x := @V231.octConj_eq

/-- (S1) identity M. -/
example : ∀ {R : Type} [CommRing R] (x y z : Fin 8 → R),
    V231.assoc x y (star y z) = star (V231.assoc x y z) y := @assoc_star_right_eq

/-- (S2) TD. -/
example : ∀ {R : Type} [CommRing R] (q c v : Fin 8 → R),
    star (star q (octConj v)) (star v c) - normSq v • star q c = star (V231.assoc v q c) v :=
  @tieDefect_eq

/-- (S3) trace. -/
example : ∀ {R : Type} [CommRing R] (v q c : Fin 8 → R), (star (V231.assoc v q c) v) 0 = 0 :=
  @assoc_star_trace
example : ∀ {R : Type} [CommRing R] (q c v : Fin 8 → R),
    (star (star q (octConj v)) (star v c)) 0 = normSq v * (star q c) 0 := @transport_trace
example : ∀ {R : Type} [CommRing R] (v q c : Fin 8 → R),
    V228.polar (star (V231.assoc v q c) v) V228.e0 = 0 := @polar_assoc_star_e0
example : ∀ {R : Type} [CommRing R] (q c v : Fin 8 → R),
    V228.polar (star (star q (octConj v)) (star v c)) V228.e0 =
      normSq v * V228.polar (star q c) V228.e0 := @polar_transport_e0

/-- (S4) involution, first slot. -/
example : ∀ {R : Type} [CommRing R] (q c v : Fin 8 → R),
    V231.assoc (octConj v) (star q (octConj v)) (star v c) = - star (V231.assoc v q c) (star v v) :=
  @assoc_octConj_transport

/-- (S5) flexibility on the second slot. -/
example : ∀ {R : Type} [CommRing R] (v A : Fin 8 → R),
    star v (star A v) - star (star A v) v = star (star v A - star A v) v := @flexible_comm_eq

/-- (S6) native corollary. -/
example : ∀ (q c v : VecZ),
    latticeN (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c)) =
      latticeN v ^ 2 * latticeN (latticeProduct q c) := latticeN_transport
example : ∀ {q c v : VecZ}, latticeN v = 1 →
    latticeN (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c)) =
      latticeN (latticeProduct q c) := @latticeN_transport_unit
example : ∀ {q c v : VecZ}, latticeN v = 1 →
    physicalVec (latticeVec
        (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c))) 0 =
      physicalVec (latticeVec (latticeProduct q c)) 0 := @phys_transport_coord0_unit
example : ∀ {q c v : VecZ}, latticeN v = 1 →
    latticeVec (latticeProduct (latticeProduct q (conjCoefficients v)) (latticeProduct v c)) 0 =
      latticeVec (latticeProduct q c) 0 := @latticeVec_transport_coord0_unit

/-- (S7) the transport and its inverse. -/
example : ∀ {R : Type} [CommRing R] (v : Fin 8 → R) (p : (Fin 8 → R) × (Fin 8 → R)),
    transport (octConj v) (transport v p) = normSq v • p := @transport_octConj_transport
example : ∀ {q c v : VecZ}, latticeN v = 1 →
    latticeProduct (latticeProduct q (conjCoefficients v))
        (conjCoefficients (conjCoefficients v)) = q ∧
      latticeProduct (conjCoefficients v) (latticeProduct v c) = c :=
  fun hv => ⟨transport_inverse_left hv, transport_inverse_right hv⟩

end DesertOctavian.V317

#print DesertOctavian.V231.assoc
#print DesertOctavian.V228.e0
#print DesertOctavian.V228.polar
#print DesertOctavian.V317.transport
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
#check DesertOctavian.V317.assoc_star_right_eq
#check DesertOctavian.V317.tieDefect_eq
#check DesertOctavian.V317.assoc_star_trace
#check DesertOctavian.V317.transport_trace
#check DesertOctavian.V317.polar_assoc_star_e0
#check DesertOctavian.V317.polar_transport_e0
#check DesertOctavian.V228.star_e0_left
#check DesertOctavian.V228.star_e0_right
#check DesertOctavian.V228.polar_e0
#check DesertOctavian.V231.octConj_eq
#check DesertOctavian.V228.star_star_octConj_right
#check DesertOctavian.V228.octConj_phys
#check DesertOctavian.V228.latticeN_latticeProduct
#check DesertOctavian.V228.latticeN_conjCoefficients
#check DesertOctavian.V228.phys_injective
#check DesertOctavian.V317.assoc_octConj_transport
#check DesertOctavian.V317.flexible_comm_eq
#check DesertOctavian.V317.latticeN_transport
#check DesertOctavian.V317.latticeN_transport_unit
#check DesertOctavian.V317.phys_transport
#check DesertOctavian.V317.phys_transport_coord0
#check DesertOctavian.V317.phys_transport_coord0_unit
#check DesertOctavian.V317.latticeVec_transport_coord0
#check DesertOctavian.V317.latticeVec_transport_coord0_unit
#check DesertOctavian.V317.transport_octConj_transport
#check DesertOctavian.V317.transport_inverse_left
#check DesertOctavian.V317.transport_inverse_right

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[`V317Ring, `V317Involution, `V317Native]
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
    Lean.logInfo m!"V317_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V317_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V317_DIRECT declaration={u} module={modOf u}"
    let axioms ← Lean.collectAxioms u
    Lean.logInfo m!"V317_SUPPLIER_AXIOMS declaration={u} axioms={axioms.qsort Lean.Name.lt |>.toList}"
