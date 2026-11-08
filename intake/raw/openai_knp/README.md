# openai_knp — intake copy (2026-11-07)

Tom: "okay now review this https://github.com/openai/math/blob/main/preprints/Electromagnetic-tails-and-the-Kerr-Newman-Penrose-inequality-October-5-2026/paper.pdf the lean and our lean and I think there is a connect in th eopen door".

From github.com/openai/math (Apache-2.0), fetched with `gh api` on 2026-11-07; the paper's folder was last changed in
commit `adc7f124` ("Initial commit", 2026-10-06).

| File | Source path | Read |
|---|---|---|
| `paper.pdf` | `preprints/Electromagnetic-tails-and-the-Kerr-Newman-Penrose-inequality-October-5-2026/paper.pdf` | via its TeX |
| `tex/*.tex` | the same folder, `build/paper.tex`, `build/preamble.tex`, `build/sections/00–04` | in full |
| `CKSBondiPenrose.lean` | `lean/ComparatorChallenges/CKSBondiPenrose.lean` (Lean v4.34.1, `import Mathlib`) | outline, both theorem statements, Schwarzschild setup |
| `formalization.yaml` | `lean/formalization.yaml` | grep only |
| `Dictionary.lean` | ours: the paper's radial objects in the window variable `w = log r` | checked with the lean-lsp MCP at the pin |

What is here. The paper (no Lean of its own) builds smooth axisymmetric electrovacuum exteriors with zero total charge and
angularly varying `r⁻²` tails that violate the Kerr–Newman Penrose inequality when `J` is the bare gravitational ADM
angular momentum. The only related Lean in openai/math is the comparator file `CKSBondiPenrose.lean`, for a different
paper (CKS end replacement and Schwarzschild equality examples, item 260): GR manifold definitions and two statements,
`area_controlled_end_replacement` and `schwarzschild_equality_examples`, both `sorry`. Neither discharges any open
statement of the DAG. `Dictionary.lean` records the radial dictionary (operator `−d²/dw² + ¼`, Kelvin = `w ↦ −w`,
Robin = `φ′(0) = 0`, Schwarzschild = `2cosh(w/2)`, Reissner–Nordström = `m + 2a cosh w`); hint H100 in
`dag/plans/2026-10-26_hints_register.md`.

Not built, not in the DAG, not in the lock.
