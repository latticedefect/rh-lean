# WHERE — everything for the RH work, in one place (2026-10-24)

One checkout: `/Users/tomblackburn/Developer/new-physics/` (thesis repo) with `openai-math/` (Lean repo) inside it.

## The Lean (this repo, `openai-math`, branch `thesis-bridge`)
- `lean/OAI/NumberTheory/DirichletL/` — OpenAI's proof (the scaffold; boundary 41999/48000).
- `lean/OAI/Bridge/` — our work (119 files): descent chains (`DescentA/`, `DescentB/`, `HalfChain/`), motive, photon,
  Weil/Lee–Yang (`WeilParity`, `ArchimedeanJoin`), walls (`Ceiling`, `HalfEulerWalls`, `MarginWalls`), tests
  (`PhotonGainTest`, `PhotonProbe*`, `ThesisAxiomCheck`).
- `lean/OAI/Thesis/RHProof/` — the thesis's RH Lean, ported from `thesis_final/14_number_theory/rh_proof/lean/`.
- `LIVE_PROOF.md` — the Lean-traced map. `lean/scripts/wiring_report.txt` — every RH / ζ ≠ 0 / β ≤ θ theorem with its
  sorry leaves, open inputs, providers and `[AXIOM]`s (`lean/scripts/wiring_report.sh` regenerates it).
- `lean/scripts/` — generators (`gen_half.py`, configs `descA/descB/half*_patches.py`, `gen_photon_high.py`).

## The Sage / Python results (`research/side_sessions/`)
A snapshot copy (2026-10-24) of `~/Library/Application Support/Claude/side-session-notes/`, where sessions keep
writing; re-copy to refresh.
- `local_5eddc4d7…/theta_star_sage/` + `theta_star_step1.md` — exact LP of OpenAI's full system: θ* = 0.87496.
- `local_5eddc4d7…/photon_gain/lp.py` — the design LP with gain z₀ as a parameter.
- `local_5eddc4d7…/wigner/` — the photon levels' zeros (light-up sweep), `RESULTS.md`.
- `local_5eddc4d7…/grassmann_ward/` — Ward-renormalized products, `RESULTS.md`.
- `local_5eddc4d7…/prolate_gate127/`, `live_proof_trace/` (the trace scripts behind `LIVE_PROOF.md`).
- `local_5eddc4d7…/INVENTORY_BRIDGE_2026-10-21.md`, `PROOF_MAP.md`, `HARD_LOOK_2026-10-20.md`, `photon_split_step1.md`.
- `local_98df055e…/euler_half/` — motive and time-kernel scripts (`motive.sage`, `kernel_time*.py`).
- `local_98df055e…/agent_*.md` — this session's agent notes, including the full Bridge sweep (`agent_sweep_0..3.md`).
- `local_17cd28db…`, `local_8594b057…`, `local_b0040656…`: Ch. 9 QCD work (2026-10-18). (`local_8d24fecf…`, notes from an
  unrelated business project, is not copied here.)

## Session scratchpads (`research/scratchpads/`)
Copied 2026-10-24 from `/private/tmp/claude-501/…/<session>/scratchpad/`, which the OS clears on reboot (files over 1 MB,
mostly build logs, left out):
- `e2f0d14e…` — a `new-physics` session: `ch16/`, the ceiling and teeth LPs (`ceiling_lp*.sage`, `teeth_lp.sage`),
  `golden_cert_core.sage`, `gen_lean.sage`, `factor.sage`, `MotiveLocalAx.lean`.
- `73ff28ee…` — an earlier `openai-math` session: the `LIVE_PROOF` trace scripts (`TraceChain/TraceRH/TraceSockets/
  TraceTerms/TraceVerify.lean`), `grassnorm*.py`, `ratio.sage`, `pm2.sage`, `euler.py`.
- `dd43365a…` — this session: the generator listings, `half_loop.py`, the LPs (`gain_lp.sage`, `ceil_lp.sage`), the
  sweep slices, the margin/leaf checks, `PhotonProbeTrace*.lean`.

Everything else any session did is in its transcript: `~/.claude/projects/<project>/<session>.jsonl`.

## Checked, nothing unique
`thesis-bridge-snapshot` (one squashed 2026-10-20 snapshot; every Bridge/script file in it is on `thesis-bridge`) and
`new-physics/openai-math-theta48000/` (broken `.git` link; no file that the current tree lacks).

## The thesis (`new-physics/thesis_final/`)
- `16_riemann_hypothesis/` — Ch. 16, incl. `OPENAI_QUASI_RH_GAP_2026-10-19.md` and its scripts in
  `review_checks_2026-10-19/openai_quasi_rh/` (`push_boundary.py`, `ceiling_lp.sage`, `teeth_*.sage`, …).
- `14_number_theory/rh_proof/` — the thesis's RH proof (`proof.md`) and its Lean (ported into `lean/OAI/Thesis/RHProof/`).
- `notes/`, `Refs/`, and `new-physics/archive/` were sparse-checkout holes; filled 2026-10-24.
- Ch. 9's QCD data (`09_strong_yangmills_qed_precision/`, ~80k files) is still mostly sparse.

## The photon-level Sage work (`research/side_sessions/local_5eddc4d7…/prolate_gate127/`)
The numerics the Bridge docstrings cite (`PhotonSignal`, `RHTie`, `CMShift`, `SymmetricLevels`, `HalfConnect`):
`PHOTON_RESULTS.md`, `TIGHTEN_RESULTS.md` (+ `TIGHTEN_SUMMARY*.json`), `WINDOW_BOUND_RESULTS.md`, `STRIP_RESULTS.md`,
`LARGE_LEVELS_RESULTS.md`, `TWISTED_CM_RESULTS.md`, `OMEGA_CELL_RESULTS.md`, `RESULTS.md`, with their scripts
(`photon_xi_count.sage`, `photon_tighten.sage`, `photon_renorm*.sage`, `window_bound.sage`, `tighten.sage`,
`unhide.sage`, `afe_*.sage`, `zeros243.sage`, …) and run data (`*.log`, `*.csv`, `*.json`) at p = 167 … 200003.

