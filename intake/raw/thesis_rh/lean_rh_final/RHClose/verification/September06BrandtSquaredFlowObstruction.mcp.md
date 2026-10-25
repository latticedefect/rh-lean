# September 06 concrete Brandt squared-flow obstruction verification

The Lean MCP diagnostic check on
`RHClose/BrandtSquaredFlowObstruction.lean` returned `success: true`,
`partial: false`, and no diagnostics.

MCP `lean_verify` was run with source scanning on the off-diagonal obstruction
and the exact positive entropy-rate witness.  Both calls were conclusive
(`isError: false`), returned exactly `propext`, `Classical.choice`, and
`Quot.sound`, and returned no source warnings.  The unmodified response fields
are preserved in `September06BrandtSquaredFlowObstruction.mcp.json`.

The 15-declaration manifest was run with
`LEAN_NUM_THREADS=2 lake env lean RHClose/verification/September06BrandtSquaredFlowObstruction.lean`.
Its complete output is preserved in
`September06BrandtSquaredFlowObstruction.out`; every public definition and
theorem reports exactly the standard three axioms.  The selected module build
`LEAN_NUM_THREADS=2 lake build --old RHClose.BrandtSquaredFlowObstruction`
completed successfully; its complete output is in
`September06BrandtSquaredFlowObstruction.build.out`.  No full build was run
and the gate was not edited.
