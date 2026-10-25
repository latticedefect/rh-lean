# MCP and direct Lean evidence

The dedicated GPT-5.6-Luna checker reported these `lean_verify` results:

* `RHClose.PhiAsymptoticObstruction.no_positive_product_representation_at_four_pi`:
  axioms `propext`, `Classical.choice`, `Quot.sound`; no source warnings.
* `RHClose.BudgetTransformLimit.deBruijn_budget_prod_of_poly`: inconclusive,
  because the tool returned no `#print axioms` output. This is not recorded as
  a successful MCP verification. The direct Lean manifest audit passed instead.

The driver independently called MCP `lean_verify` on
`RHClose.HeckeLOperator.heckeL_photon_zeta`. The tool returned `isError: false`,
axioms `[propext, Classical.choice, Quot.sound]`, and `warnings: []`.
This existing Hecke theorem is separate from the budget manifest.

The driver parsed the actual budget manifest and output independently: 48
declarations requested, 48 found, no missing or unexpected entries, and no
nonstandard axioms. See `September06BudgetProgress.audit.json` and the complete
Lean output in `September06BudgetProgress.out`.
