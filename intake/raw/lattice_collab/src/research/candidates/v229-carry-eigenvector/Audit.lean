import CarryEigenvector

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let owned : Array Lean.Name := #[`CarryEigenvectorCore, `CarryEigenvectorChunk00, `CarryEigenvectorChunk01, `CarryEigenvectorChunk02, `CarryEigenvectorChunk03, `CarryEigenvectorChunk04, `CarryEigenvectorChunk05, `CarryEigenvectorChunk06, `CarryEigenvectorChunk07, `CarryEigenvectorChunk08, `CarryEigenvectorChunk09, `CarryEigenvectorChunk10, `CarryEigenvectorChunk11, `CarryEigenvectorChunk12, `CarryEigenvectorChunk13, `CarryEigenvectorChunk14,
    `CarryEigenvectorReps, `CarryEigenvector]
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ owned then
        Lean.logInfo m!"V229_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V229_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Exact elaborated statements of the owned definitions, endpoints and suppliers used.
#print DesertOctavian.V229.IsIm5
#print DesertOctavian.V229.Even8
#print DesertOctavian.V229.Hsplit
#print DesertOctavian.V229.PsiI
#print DesertOctavian.V229.K1
#print DesertOctavian.V229.Ddefect
#print DesertOctavian.V229.Psi
#print DesertOctavian.V229.O1512
#print DesertOctavian.V229.O6048
#print DesertOctavian.V229.IsAut
#print DesertOctavian.V229.genZ
#check @DesertOctavian.V229.phys_re
#check @DesertOctavian.V229.isIm5_iff
#check @DesertOctavian.V229.isIm5_iff_imPart
#check @DesertOctavian.V229.O1512_isIm5
#check @DesertOctavian.V229.O6048_isIm5
#check @DesertOctavian.V229.O1512_latticeN
#check @DesertOctavian.V229.O6048_latticeN
#check @DesertOctavian.V229.O1512_O6048_disjoint
#check @DesertOctavian.V229.isIm5_iff_mem
#check @DesertOctavian.V229.O1512_length
#check @DesertOctavian.V229.O6048_length
#check @DesertOctavian.V229.O1512_nodup
#check @DesertOctavian.V229.O6048_nodup
#check @DesertOctavian.V229.mem_O1512_iff
#check @DesertOctavian.V229.mem_O6048_iff
#check @DesertOctavian.V229.Psi_eq_PsiI
#check @DesertOctavian.V229.carry_eigenvector
#check @DesertOctavian.V229.carry_eigenvector_K1
#check @DesertOctavian.V229.carry_eigenvector_conj
#check @DesertOctavian.V229.carry_defect
#check @DesertOctavian.V229.carry_defect_D
#check @DesertOctavian.V229.genZ_aut
#check @DesertOctavian.V229.O1512_closed
#check @DesertOctavian.V229.O6048_closed
#check @DesertOctavian.V229.O1512_words
#check @DesertOctavian.V229.O6048_words
#check @DesertOctavian.V229.mem_enum
#check @DesertOctavian.V228.unitList
#check @DesertOctavian.V228.mem_unitList_iff
#check @DesertOctavian.V228.latticeN_latticeProduct
#check @DesertOctavian.V228.unit_conj_perm
#check @DesertOctavian.V224.physicalVec_latticeVec_trace
#check @DesertOctavian.V224.imPart
#check @DesertOctavian.latticeProduct
#check @DesertOctavian.physical_latticeProduct
#check @DesertOctavian.latticeN
