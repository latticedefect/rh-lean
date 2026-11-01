# Session notes (for future Claude sessions in this repository)

## Working with Tom (2026-10-31)
- **When Tom asks what exists, list everything.** For questions like "anything we can use" or "is there more", give every item found with its file path, and leave the judging to him. His words: "its not for you to decide to exclude", "too many opinions vs the broad question I asked".
- **Take shots; don't stop at "it's a restatement".**
  - Register his reading in his own words (hints register), run it as an `exp/` test with the proposal written first, and report the result faithfully either way.
  - Then make the Lean connection: state the construction as a structure, wire it through the sealed hub (`RH.Hub.leaf_iff_photonFree`, `RH.Hub.leaf_iff_mathlibRH`), and prove the conditional pieces.
  - That is how the 2026-10-31 Ricci / involution work moved: `ricci_flip` 46/46 POS, `ricci/BrandtFixedOdd.lean`, `ricci/CMOrders.lean`, `ricci/BornHeight.lean`.
- **Check the workspace before saying something does not exist.** Look in this repo's `intake/`, the thesis (`new-physics/thesis_final`, read-only), the OpenAI bridge, and the sources below.
- **Never kill a running agent to change its scope.** Send the change with SendMessage (it lands at the agent's next tool
  round) and let it continue. Stop an agent only if Tom asks, or if it is exhausting memory. Killing throws away the work
  and tokens already spent (Tom, 2026-11-01: "wasted my fucking tokens, you make that mistake a lot").
- **Every agent brief must say "do not spawn sub-agents".** An unrestricted brief ("walk the whole bridge") made one
  Sonnet fan out into 7 slice agents and burn Tom's tokens (2026-11-01: "this is insane bad instructions").
- **One `lake build` at a time; two or three Lean-compiling agents at most.** On 2026-11-01 parallel builds ran the Mac out of
  memory and crashed the session. Sealing jobs run alone. Each lean-lsp file worker holds 3–6 GB: clear stale ones
  (finished agents, old elapsed time) when free memory drops below about 8 GB.
- **Brief porting agents with the lean-lsp workflow by name:** `lean_diagnostic_messages`, `lean_goal`, `lean_local_search`, `lean_leansearch`/`lean_loogle`/`lean_leanfinder`, `lean_multi_attempt`, `lean_code_actions`.

## External Lean sources
- **Anthropic FLT:** <https://github.com/anthropics/fermats-last-theorem> (Apache-2.0), main @ `6e837e753555`, last code commit `aa2d8b34692b`.
  - Lean v4.33.1, the same as our pin. Its Mathlib is `db584cd`; ours is `0df444a`.
  - Verified 2026-10-31: `Definitions/Def_QuaternionAlgebra_Order.lean` and `Def_QuaternionAlgebra_ReducedNorm.lean` compile here verbatim.
  - It has `QuaternionAlgebra.IsOrder`, `nrd`/`trd`, `EmbeddingDatum` (optimal embeddings = CM points), `ClassSetHecke`, `EichlerOrder`, `ModularCurve.SupersingularLocus`/`Nodes`, `ModularCurve.AtkinLehner`, `SSLevelDatum.atkinLehnerPerm`, `Polynomial_DeuringPolynomial`, and Vélu order-two isogenies.
  - Fetch with `gh api 'repos/anthropics/fermats-last-theorem/contents/<path>?ref=6e837e753555' --jq .content | base64 -d`, into a fresh scratch folder.
  - The thesis copies (`intake/raw/thesis_rh/lean_rh_final/FLTPort/`, v4.28; `.../external/anthropic_flt_selected_2026_09_12/`) are older. Use upstream.
- **AxiomMath CFSG:** <https://github.com/AxiomMath/CFSG> @ `69cb972f` (Apache-2.0; part from Qiuzhen-CFSG).
  - Lean v4.35.0-rc3. Ports to our pin need few changes: in the A₅ / S₃ / A₄S₄ / PSL₂-line batch, one proof line changed.
  - Ported into `intake/raw/plans_2026-10-31/cfsg/`. Dickson's subgroup classification is being ported by copy-paste.
