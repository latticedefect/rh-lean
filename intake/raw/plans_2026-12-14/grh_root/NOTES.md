# grh_root: the second root closes (2026-12-14)

Tom, 2026-12-14: "Yes, close it" (close the GRH root `RH.generalized_riemann_hypothesis` with grh-compact's `New.grh`).

## What changed

* `Solutions/S_RH_generalized_riemann_hypothesis.lean` (new): a DAG composition. `theorem solution` has the root's
  statement verbatim and is the term `New.grh` (`Ports/GrhCompact/New/Main.lean`, Alpöge's GRH proof as rewritten in
  grh-compact, lsernau/grh-lean @72fead1, ported whole on 2026-12-14: `intake/raw/plans_2026-12-14/grh_full_port/`).
* `Theorems/Thm_RH_generalized_riemann_hypothesis.lean`: its `by sorry` becomes
  `by p2m_exact_reverting @P2MW.S_RH_generalized_riemann_hypothesis.solution`, with the two imports a closed statement
  carries (`P2M.Util`, the solution), exactly as the RH root's chain was closed on 2026-12-13 (`b0df96f95`). The statement
  is unchanged.
* No import cycle: no file under `Ports/GrhCompact` imports `Theorems`, `Solutions`, `Vendor` or `Definitions`.

## The clash between the two ports, and the fix

With both roots closed, `FinalCheck` imports OpenAI's ERH port (through the RH root) and grh-compact (through the GRH root)
in one environment. The first build failed: `environment already contains 'ite_eq_left' from OAI.PortShim`. Both ports
had added the same root-level shims for names newer than our pin. A dump of every non-Mathlib constant in both closures
(19,236 against 27,871 names) found 12 shared names:

* 5 generated lemmas (`.eq_1`, `.congr_simp`) with identical statements, which Lean merges on import;
* 7 shims: `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` (`Lib.General.LinearAlgebra.Base` against
  `OAI.PortShim`), `Finset.prod_le_prod₀` (`Lib.PortShim`), `Finset.prod_le_one₀`, `Finset.one_le_prod₀`
  (`Lib.PortShimNew`, as `alias`es).

Lean merges two imported theorems of one name only when their statements are identical (`subsumesInfo` in
`Lean/Environment.lean`: same type, same universe names). The grh-compact shims differed from OpenAI's in binder style
(`[Decidable c]` against `{inst : Decidable c}`), in universe name (`u_4`, from `Base.lean`'s variables, against `u_1`) and,
for the two aliases, in carrying `Finset.prod_le_one`'s own statement. Fix, on the grh-compact side only (no proof changed):

* `Ports/GrhCompact/Lib/PortShimIte.lean` (new): the four `ite`/`dite` shims stated exactly as `OAI.PortShim` states them
  (universe named `u_1` by hand); `Lib.General.LinearAlgebra.Base` imports it and drops its own four.
* `Ports/GrhCompact/Lib/PortShimNew.lean`: the two aliases become theorems stated exactly as OpenAI's.

A joint import of the shim modules of both ports then succeeds. Every module downstream of them was rebuilt.

## Checks

* `lake build FinalCheck Vendor.Whole.Dec12.OpenaiErh.RootCheck Vendor.Whole.Dec13.PhaseIndependence.ShtukaWire`:
  24,008 jobs, built, exit 0. `FinalCheck`'s two `#guard_msgs` pass.
* From the tree: `'RH.riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]` and
  `'RH.generalized_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]`.
* Not run: the whole-library build (`Vendor.lean`, all ~8,400 modules), deferred since 2026-12-13.
