# Thesis RH Lean port (2026-10-24)

Source (read-only): thesis_final/14_number_theory/rh_proof/lean/RHProof/*.lean (v4.28).
Destination: lean/OAI/Thesis/RHProof/*.lean (29 files) + lean/OAI/Thesis/RHProof.lean. Nothing committed.
Build: `lake build OAI.Thesis.RHProof` passes (under lockrun).

- 24 files: byte-identical apart from `import RHProof.X` -> `import OAI.Thesis.RHProof.X`. No drift repairs needed.
- No proof became a port sorry. Every thesis axiom is kept as written.
- SpherePacking files:
  - LPBridge, CKMRV32: SP imports dropped (unused). Otherwise unchanged.
  - BW32Rootless.dim_M16: now proved from Mathlib's `ModularForm.dimension_level_one` (upstreamed; new signature),
    transported from 𝒮ℒ to Γ(1). Statement unchanged.
  - MagicFunction32: SP's E₄/Delta are read as Mathlib's `ModularForm.E₄`/`CuspForm.discriminant`
    (`open ModularForm (E₄)`, `open CuspForm renaming discriminant → Delta`). `ModularFormClass.qExpansion` was renamed
    to `UpperHalfPlane.qExpansion` in 3 statements. All proofs now come from Mathlib. No sorry.
  - CKMRV: SP vocabulary declared in `RHProof.SpherePackingStandIn` (opaque stand-ins; Rootless/EvenNormSq/Unimodular
    copied verbatim). 6 named sorries, each citing its SP theorem: e8_optimal, leech_optimal, leech_unique,
    leech_is_rootless, leech_has_even_norms, leech_is_unimodular. No RH route uses them.
- Wiring report: imports OAI/Thesis/RHProof/*.lean, scans RHProof targets, treats RHProof predicates (def/axiom/opaque
  Prop) and structures as [OPEN]/[STRUCT], prints `[AXIOM a]` for non-standard axioms. CLOSED now also requires
  no axiom. The 97 Bridge entries and the provider sections are unchanged; no Bridge target has a non-standard axiom.
- RHProof.Main.riemann_hypothesis: no sorry, no hypothesis. 7 axioms: Main.weil_is_lee_yang_partition_holds,
  SchurClosure.{schur_closure_yields_lemmaL, weil_is_lee_yang_partition}, WeilReduction.{LemmaL, WeilPositivity,
  theorem_P, theorem_R}. This matches `#print axioms` (lean_verify).
- Name clashes: none.
