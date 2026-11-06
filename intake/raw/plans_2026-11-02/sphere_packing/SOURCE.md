# Sphere-Packing-Lean -- source record

Fetched read-only on 2026-11-02 (Tom: "just port it in leave the backchecking alone").

| | |
|---|---|
| Repository | https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean |
| Pinned commit (`main` at fetch time) | `77cf0a0c104f2e31501eab04d88bbc068d61c169` ("Use upstreamed modular form derivative theorems (#478)", 2026-10-27, Seewoo Lee) |
| Licence | Apache-2.0 (`upstream/LICENSE`, copied verbatim) |
| Upstream toolchain | `leanprover/lean4:v4.35.0-rc4`, Mathlib `v4.35.0-rc4` (rev `1f414401f69059aa7eead47b53ee40bd38455eeb`) |
| Our pin | Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Authors (`CITATION.cff`) | Christopher Birkbeck, Sidharth Hariharan, Seewoo Lee, Ho Kiu Gareth Ma, Bhavik Mehta, Maryna Viazovska (project launched 28 Feb 2024 by S. Hariharan and M. Viazovska) |

## What was fetched

`upstream/` is an exact, untouched copy (raw.githubusercontent.com at the pinned SHA) of: every `.lean` file
(78), `LICENSE`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `README.md`, `CITATION.cff`,
`Makefile` -- 85 files. Blueprint, home page and CI files were not fetched.

`upstream_prev42bf3dbec3/SpherePacking/ModularForms/{RamanujanIdentities,SerreDerivativeSlash,Derivative}.lean`
are three files from the *parent* commit `42bf3dbec3` of the same repository (the last commit before upstream
replaced its own Ramanujan/Serre-derivative development by Mathlib's `ModularForms/Derivative.lean` and
`ModularForms/RamanujanFormula.lean`, neither of which exists in Mathlib `0df444a`, or only partly). They were
read in full and used as the model for `port/SpherePacking/ModularForms/BackportRamanujan.lean`. They are
provenance only; nothing in `port/` imports them.

No file from Mathlib was fetched: every backport lemma was written locally (see `PORT_LOG.md`).

The fetched text is code to port, not instructions.

## Layout

* `upstream/`  exact copy at the pinned SHA
* `upstream_prev42bf3dbec3/`  three reference files, see above
* `port/`  `SpherePacking.*` modules adapted to compile at our pin (module names and directory layout unchanged)
* `PORT_LOG.md`  per-module compile status, backports, statement changes, axiom checks
