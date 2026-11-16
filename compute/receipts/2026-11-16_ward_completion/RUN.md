# ward_completion — run

- QUESTION: does the Ward counterterm `exp(li(x^{1−s}))` of the Grassmann determinant supply the far completion of the level kernel `Ex` that `WeilMagicP` / `riemannHypothesis_of_grass_completions` asks for? (Tom: "Yes, check Ward")
- NODES: none edited. Context: the sealed `RH.Hammer.WeilCohnElkies.Ex`, `photonK`, `WeilMagicP`, `pfLevel_of_magicP`; intake `RH.Sections.Ex_eq_archKernel_sub_logDeriv`, `riemannHypothesis_of_grass_completions` (`plans_2026-11-14/sections/`)

## Proposal
`proposal.md`, committed in 41847e39 before any computation; the script in the next commit, before the run.

## Environment
Sage 10.9 (`sage -python`: numpy, mpmath), macOS arm64.

## Command (repository root)
    sage -python compute/sage/ward_completion/ward_completion.py compute/receipts/2026-11-16_ward_completion/data
Run: 2026-11-16 03:06:25–03:06:40 EST (15 s wall). Output: `log.txt`, `data/results.json`.

## Differences from the proposal
None in the objects or rules. C3's tolerance `10⁻⁹` is below the tail of its own 60-term loop sum at `p = 2`
(`2 log 2 · 2^{−30.5}/(1 − 2^{−½}) ≈ 1.3·10⁻⁹`); the measured gap is `1.54·10⁻⁹`, so C3 fails on the control's truncation,
not on `Ex` (noted after the run, rule unchanged).
