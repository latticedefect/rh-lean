# BrandtBridge — the Brandt chain on a clean toolchain (2026-10-24)

Mathlib-only Lean project (toolchain and Mathlib revision pinned to those of `openai-math/lean`, so the cache is shared).
Carries the thesis's parts of the RH chain without OpenAI's tree: `BrandtBridge/BrandtTower.lean` (ported verbatim from
`openai-math/lean/OAI/Bridge/BrandtTower.lean`). Map and checklist: `openai-math/LIVE_PROOF.md` §7.9–7.10 (Track C).

Build: `lake exe cache get && lake build`.

The map of the whole RH Bridge is `LIVE_PROOF.md` in this folder (moved here 2026-10-25); Sage receipts are `../research/bridge_2026-10/`.
