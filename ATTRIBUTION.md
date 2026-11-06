# Attribution

This repository is built on the **Prove2me workspace** (https://github.com/prove2me/prove2me_workspace), snapshot of
tag `v0.13.2` (commit `7368165`), Apache License 2.0: `SKILL.md`, `references/`, `scripts/extract_decl_graph.lean`,
`scripts/extract_sketch_info.lean`, `examples/`, `Solutions/SmokeTest.lean` and the `Definitions/ Theorems/ Solutions/`
layout are theirs, unmodified at this commit.

Later commits add tooling taken verbatim from **anthropics/fermats-last-theorem** (Apache License 2.0; see
`LICENSE.flt-tools`), named file by file where it lands.

## From anthropics/fermats-last-theorem (Apache-2.0, `LICENSE.flt-tools`)
- `P2M/Util.lean` — verbatim (`p2m_exact_reverting`, `#p2m_type_eq`, namespace plumbing).
- `scripts/forbidden-scan.sh` — the forbidden-construct list from its README (`axiom`, `sorry`, `native_decide`,
  `unsafe`, `extern`, `implemented_by`, `partial def`, `#eval`), plus `debug.skipKernelTC`; the script itself is ours.
- `Definitions/Def_RH_Bessel.lean` and `Theorems/Thm_RH_Bessel_*.lean` (15; unit 6, 2026-10-26) — generated from Prove2me public
  content (the definition `LanglandsTunnell_ArchBessel` and 15 theorem statements, `intake/raw/prove2me/bessel/`), which the
  platform records as imported from anthropics/fermats-last-theorem @ aa2d8b3 (Apache-2.0); namespace root renamed to
  `RH.Bessel`, option lines dropped. Their solutions (Gate B) are generated from the platform's accepted submissions.
- `verification/comparator/run.sh`, `verification/nanoda/run.sh`, `verification/nanoda/patches/*.diff`,
  `verification/nanoda/nanoda-config.json`, `verification/comparator/config.json` — from the same repository; theorem
  names changed to this tree's root, otherwise unchanged.
