import V305AdditiveIndex

-- V310 inventory. The compiled run_cmd below emits exactly one dependency record per
-- constant defined in the owned modules; no standalone report commands.
#print DesertOctavian.latticeProduct
#print DesertOctavian.latticeN
#print DesertOctavian.latticeVec
#print DesertOctavian.physicalVec
#print DesertOctavian.conjCoefficients
#print DesertOctavian.V305Nonprincipal.phys
#print DesertOctavian.V305Nonprincipal.e
#print DesertOctavian.V305Nonprincipal.i
#print DesertOctavian.V305Nonprincipal.j
#print DesertOctavian.V305Nonprincipal.b
#print DesertOctavian.V305Nonprincipal.c
#print DesertOctavian.V305Nonprincipal.c2
#print DesertOctavian.V305Nonprincipal.c3
#print DesertOctavian.V305Nonprincipal.leftMul
#print DesertOctavian.V305Nonprincipal.rightMul
#print DesertOctavian.V305Nonprincipal.L
#print DesertOctavian.V305Nonprincipal.R
#print DesertOctavian.V305Nonprincipal.physicalRight

open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (leftMul_apply : ∀ a v : VecZ, leftMul a v = latticeProduct a v)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (rightMul_apply : ∀ a v : VecZ, rightMul a v = latticeProduct v a)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (latticeN_b : latticeN b = 3)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (latticeN_c : latticeN c = 401)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (latticeN_c2 : latticeN c2 = 3)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (latticeN_c3 : latticeN c3 = 401)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (coprime_3_401 : Nat.Coprime 3 401)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (no_left_containment : ∀ x : VecZ, latticeN x = 1203 → ¬ L x ≤ L c)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (left_left_nonprincipal : ∀ x : VecZ, L b ⊓ L c ≠ L x)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (right_left_nonprincipal : ∀ x : VecZ, R b ⊓ L c ≠ L x)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (right_right_nonprincipal : ∀ x : VecZ, R c2 ⊓ R c3 ≠ R x)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (left_right_nonprincipal : ∀ x : VecZ, L c2 ⊓ R c3 ≠ R x)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (physical_right_right_nonprincipal :
  ∀ x : VecZ, physicalRight c2 ∩ physicalRight c3 ≠ physicalRight x)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (physicalRight_eq_image : ∀ a : VecZ, physicalRight a = phys '' (R a : Set VecZ))
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (physicalRight_inter_eq_image : ∀ a d : VecZ,
  physicalRight a ∩ physicalRight d = phys '' ((R a ⊓ R d : Submodule ℤ VecZ) : Set VecZ))
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (card_L : ∀ (a : VecZ) (d : ℕ), 0 < d → latticeN a = (d : ℤ) →
  Nat.card (VecZ ⧸ L a) = d ^ 4)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (card_R : ∀ (a : VecZ) (d : ℕ), 0 < d → latticeN a = (d : ℤ) →
  Nat.card (VecZ ⧸ R a) = d ^ 4)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (left_left_index : Nat.card (VecZ ⧸ (L b ⊓ L c)) = 1203 ^ 4)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (right_left_index : Nat.card (VecZ ⧸ (R b ⊓ L c)) = 1203 ^ 4)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (right_right_index : Nat.card (VecZ ⧸ (R c2 ⊓ R c3)) = 1203 ^ 4)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (left_right_index : Nat.card (VecZ ⧸ (L c2 ⊓ R c3)) = 1203 ^ 4)
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (right_right_finite : Finite (VecZ ⧸ (R c2 ⊓ R c3)))
open DesertOctavian DesertOctavian.V305Nonprincipal in
#check (right_right_joint_surjective :
  Function.Surjective (fun v : VecZ => ((R c2).mkQ v, (R c3).mkQ v)))

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name :=
    #[`V305Native, `V305Containment, `V305Nonprincipal, `V305AdditiveIndex]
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
    Lean.logInfo m!"V310_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V310_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V310_DIRECT declaration={u} module={modOf u}"
