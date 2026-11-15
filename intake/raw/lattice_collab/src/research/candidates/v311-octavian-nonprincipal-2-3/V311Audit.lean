import V311Nonprincipal

-- V311 inventory. The compiled run_cmd below emits exactly one dependency record per
-- constant defined in the owned modules; no standalone report commands.
#print DesertOctavian.latticeProduct
#print DesertOctavian.latticeN
#print DesertOctavian.conjCoefficients
#print DesertOctavian.V305Nonprincipal.phys
#print DesertOctavian.V305Nonprincipal.e
#print DesertOctavian.V305Nonprincipal.rightMul
#print DesertOctavian.V305Nonprincipal.R
#print DesertOctavian.V305Nonprincipal.physicalRight
#print DesertOctavian.V311Nonprincipal23.c2
#print DesertOctavian.V311Nonprincipal23.c3
#print DesertOctavian.V311Nonprincipal23.basisZ
#print DesertOctavian.V311Nonprincipal23.red
#print DesertOctavian.V311Nonprincipal23.F
#print DesertOctavian.V311Nonprincipal23.KR
#print DesertOctavian.V311Nonprincipal23.B

namespace DesertOctavian.V311Nonprincipal23
open DesertOctavian
open DesertOctavian.V305Nonprincipal (R phys physicalRight)
#check (latticeN_c2 : latticeN c2 = 2)
#check (latticeN_c3 : latticeN c3 = 3)
#check (B_c2_c3 : B c2 c3 = 3)
#check (B_c3_c3 : B c3 c3 = 6)
#check (literal_KR_iff : ∀ x : VecZ, KR x ↔
  (∃ a : ZMod 2, red 2 x = a • red 2 c2) ∧
  (∃ b : ZMod 3, red 3 x = b • red 3 c3))
#check (no_norm_six_KR : ∀ x : VecZ, latticeN x = 6 → ¬ KR x)
#check (right_right_nonprincipal : ∀ x : VecZ, R c2 ⊓ R c3 ≠ R x)
#check (right_right_index : Nat.card (VecZ ⧸ (R c2 ⊓ R c3)) = 6 ^ 4)
#check (right_right_finite : Finite (VecZ ⧸ (R c2 ⊓ R c3)))
#check (generator_necessary : ∀ x : VecZ, R c2 ⊓ R c3 = R x → latticeN x = 6 ∧ KR x)
#check (literal_joint_surjective :
  Function.Surjective (fun v : VecZ => ((R c2).mkQ v, (R c3).mkQ v)))
#check (physical_right_right_nonprincipal :
  ∀ x : VecZ, physicalRight c2 ∩ physicalRight c3 ≠ physicalRight x)
#check (physicalRight_c2_eq_image : physicalRight c2 = phys '' (R c2 : Set VecZ))
#check (physicalRight_c3_eq_image : physicalRight c3 = phys '' (R c3 : Set VecZ))
#check (physicalRight_inter_c2_c3 : physicalRight c2 ∩ physicalRight c3 =
  phys '' ((R c2 ⊓ R c3 : Submodule ℤ VecZ) : Set VecZ))
end DesertOctavian.V311Nonprincipal23

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name :=
    #[`V311Local, `V311NormSix, `V311Nonprincipal]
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
    Lean.logInfo m!"V311_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V311_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V311_DIRECT declaration={u} module={modOf u}"
