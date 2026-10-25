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
- `verification/comparator/run.sh`, `verification/nanoda/run.sh`, `verification/nanoda/patches/*.diff`,
  `verification/nanoda/nanoda-config.json`, `verification/comparator/config.json` — from the same repository; theorem
  names changed to this tree's root, otherwise unchanged.
