# intake/MANIFEST.md — every copy into intake/, in order

| date | source (path @ commit) | copied to | files | excluded |
|---|---|---|---|---|
| 2026-10-25 | new-physics `brandt_bridge/` @ 677706748 | `raw/brandt_bridge/` | 39 | `.lake/` |
| 2026-10-25 | openai-math `lean/OAI/Bridge/`, `lean/OAI/Thesis/`, `lean/scripts/`, `LIVE_PROOF.md`, `WHERE.md`, `CLAUDE.md`, `CONTENTS.md`, `history.md`, `lean/{lean-toolchain,lake-manifest.json,lakefile.*}` @ 184525186 (branch thesis-bridge) | `raw/openai_bridge/` | 1043 | `.lake/`, binaries, graphs, >2 MB |
| 2026-10-25 | new-physics `thesis_final/16_riemann_hypothesis/` @ 677706748 | `raw/thesis_rh/` | 9028 | `.lake/`, `.olean`, binaries, images, graphs, >2 MB, `external/` |
| 2026-10-25 | new-physics `thesis_final/lean/Framework/`, `thesis_final/14_number_theory/rh_proof/` @ 677706748 | `raw/thesis_lean_framework/` | 304 | same filters |
| 2026-10-25 | new-physics `thesis_final/{04_substrate, 05_brandt_hamiltonian/sage, 07_mass_spectrum/sage, 11_qm_brandt_arithmetic/sage, 13_engagements_open_conclusions, 14_number_theory/sage, experiments/sage, notes, Refs/notes, review_checks_2026-10-18, scripts, *.md}` @ 677706748 | `raw/thesis_other/` | 4975 | same filters; `Refs/papers`. Also `09_strong_yangmills_qed_precision/review_checks_2026-10-18/defect_picture/README.md`: the live proof cites `defect_picture/cm_touch.sage` there, but no such file exists anywhere in new-physics; only the README is present |
| 2026-10-25 | new-physics `research/bridge_2026-10/` @ 677706748 | `raw/research/` | 2297 | same filters; `rh-lean_v0_2026-10-25/` |
| 2026-10-26 | Prove2me (`https://prove2.me/api/v1`, platform 0.13.3, GET only after one token exchange): definition `LanglandsTunnell_ArchBessel` (a50f4b82), definition `P2M_Util` (217e943d, build aid only), 15 theorems of the FLT ArchBessel cluster (statement + first ACCEPTED submission each), env 0df444a; records point into anthropics/fermats-last-theorem @ aa2d8b3 | `raw/prove2me/bessel/` | 33 | nothing; one file per declaration (theorems: `.statement.lean` + solution), a `--` provenance header above a byte-exact body; `README.md` lists ids, licensing and the token scan |
