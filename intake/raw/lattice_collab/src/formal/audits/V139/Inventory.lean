import BoundaryReturn

-- Environment enumeration by actual declaration module, including generated names.
-- This command's own implementation auxiliaries belong to Inventory and are excluded.
run_cmd do
  let env ← Lean.getEnv
  let modules : List Lean.Name := [`BoundaryLattice, `BoundaryCoordinates, `BoundaryPlane, `BoundaryRankOne, `MeshArithmetic, `PrimitiveReturn, `PrimitiveMesh, `BoundaryNormalization, `BoundaryReturn]
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[idx.toNat]! then
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    let idx := (env.getModuleIdxFor? name).get!
    let modName := env.header.moduleNames[idx.toNat]!
    Lean.logInfo m!"V139_DECL {modName} {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
