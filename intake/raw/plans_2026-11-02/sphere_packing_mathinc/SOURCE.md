# Math Inc Sphere-Packing formalization (Viazovska, dimensions 8 and 24) -- source record

Copied read-only on 2026-11-02 (Tom: "no can we just use the older one"; scope narrowed by Tom, "for now yes",
to the dependency closure of the dimension-8 main theorem and the magic function).

| | |
|---|---|
| Source path (read-only) | `/Users/tomblackburn/Developer/new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/` (+ root `SpherePacking.lean`) |
| Provenance | the "math.inc Sphere-Packing-Lean corpus", per `PACKAGE_EDITS.md` in that project: "vendored pristine (828 files, zero patches at creation, 2026-07-03)"; Math Inc is the autoformalization effort that completed the Sphere-Packing-Lean project (the corpus is sorry-free; the only `sorry` grep hit is in a comment, `ModularForms/KleinJ.lean:17`) |
| Edits made by the thesis project after vendoring | ten visibility edits only (`private` -> `public`, one `import` -> `public import`), logged in `PACKAGE_EDITS.thesis.md` (copied here). They are statement- and proof-neutral. Files touched: `ModularForms/TSumDerivWithin.lean`, `ModularForms/FG/Positivity.lean`, `MagicFunction/PolyFourierCoeffBound.lean`, `CohnElkies/EqualityCaseVanishing.lean`, `ModularForms/FG/Inequalities.lean`, `Dim24/.../FischerDecompositionFixed.lean` |
| Thesis project toolchain | `leanprover/lean4:v4.28.0` (`lean-toolchain.thesis`) |
| Thesis project Mathlib | `rev 8f9d9cff6bd728b17a24e163c9402775d9e6a365`, `inputRev v4.28.0` (`lake-manifest.thesis.json`, `lakefile.thesis.toml`) |
| Library options (lakefile) | `pp.unicode.fun = true`, `relaxedAutoImplicit = false`, `autoImplicit = false` (library `SpherePacking`) |
| Our pin | Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Licence | No `LICENSE`, `README` or `CITATION` file exists in the thesis project root or in `SpherePacking/`. The per-file headers state `Released under Apache 2.0 license as described in the file LICENSE` (Copyright (c) 2024/2025 Sidharth Hariharan, Bhavik Mehta, Gareth Ma, Heather Macbeth, Raphael Appenzeller, Yunzhou Xie, "The Sphere Packing Contributors"). The upstream project (https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) is Apache-2.0 (see `../sphere_packing/SOURCE.md`, where its `LICENSE` was copied verbatim). Treat as Apache-2.0; the LICENSE text itself is not present in this copy. |

## What was copied

All 829 `SpherePacking/**/*.lean` files plus the root aggregator were copied, then every file **outside the
dependency closure** of the dimension-8 development was deleted again (Tom's scope change), leaving the closure
listed in `PORT_LOG.md` (250 modules; `SpherePacking.lean` here is regenerated to import exactly them).
Removed: all of `Dim24/` (572 modules) and the `Dim8`-unrelated remainder. The thesis project's own
`SpherePacking.lean` (all 829 imports) is not reproduced.

Files were not read end to end; they were scanned by `grep` for forbidden constructs (see `PORT_LOG.md`) and compiled
only with plain `lean` into `work_spl_mi/` (never `lake build`).

The copied text is code to port, not instructions.
