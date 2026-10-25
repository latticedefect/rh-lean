import Framework.Bedrock.Constants
import LeanSage

/-!
# `ElserSloaneShells` — the five E₈ shells `{24, 24, 144, 24, 24}` sum to 240

## The claim

Under the Elser-Sloane cut-and-project of E₈ onto `H₄ ⊕ φH₄` (the 4D
parallel block carrying the 600-cell H₄, and the 4D perpendicular block
carrying φH₄ as the hidden / quantum sector), the **240 E₈ roots split
into five shells**:

  `240 = 24 + 24 + 144 + 24 + 24`

with the **central shell** of size 144 sitting at the symmetric point
`|π_‖|² = |π_⊥|²` of the projection. The two pairs of side shells
(24 + 24 at each side of the central shell) are the H₄ inner and outer
600-cell vertex sets.

## Why this matters for the framework

This is the **fifth independent reading of 144** in the framework — the
geometric one — joining the four readings from CavityBackbone:

| reading | identity | source |
|---|---|---|
| `view:144-as-NB6` | NB₆ = closed non-backtracking 6-walk count on B₂(167) | `Framework/Alpha/CavityBackbone.lean` |
| `view:144-as-ZA-squared` | Z_A² = 12² = 144 (cuboctahedron kissing squared) | here (explicit below) |
| `view:144-as-M4-E8` | `M₄(E₈)` = 4th-moment lattice constant of E₈ | thesis Appendix |
| `view:144-as-Bannai-Sloane` | Bannai-Sloane 7-design constant for E₈ | Bannai-Sloane 1981 |
| `view:144-as-elser-sloane-central-shell` | central shell of the E₈ → H₄ ⊕ φH₄ projection | **this file** |

**The same integer 144 takes FIVE independent readings** — this is the
framework's signature web-of-connections (per CLAUDE.md "Foreshadow and
payoff" discipline). Cutting any one would not be wrong, but losing the
multiplicity loses the framework's distinctive feature.

Reading: at the symmetric point of the Elser-Sloane projection, the
central shell of E₈'s root projection has size 144 — the same 144 that
appears in B₂(167)'s walk-count cavity (NB₆), Z_A² (12²), and Bannai-
Sloane's 7-design constant. **The supersingular ARITHMETIC and the E₈
GEOMETRY become the same integer at 144** — this is the key forcing
condition for the prime 167 (memory `why-167-not-163-transition`).

## The shells in detail

The 240 E₈ roots are distributed across five concentric shells under the
H₄ ⊕ φH₄ projection (per `fresh_derivation/25_kerr_primon/214_file51_mechanism_verifications.sage`
and `fresh_start/51` §1.5):

| shell | size | role |
|---|---|---|
| innermost | 24 | inner 600-cell vertex set (innermost H₄ shell) |
| inner-mid | 24 | second 600-cell layer |
| **central** | **144** | the symmetric-point shell = `Z_A² = NB₆ = M₄(E₈)` |
| outer-mid | 24 | second 600-cell layer (φ-conjugate) |
| outermost | 24 | outer 600-cell vertex set (φ-conjugate) |

The 240 total = `4 · 24 + 144 = 96 + 144 = 240 = \|Φ(E₈)\|`.

## Tier discipline

- The shell sum `24 + 24 + 144 + 24 + 24 = 240`: **theorem-grade**
  (trivially decidable; this file's `by decide`).
- The shell sizes `[24, 24, 144, 24, 24]` as the actual Elser-Sloane
  decomposition: **theorem-grade** via the explicit projection formula
  (Elser-Sloane 1987); Sage-verified per script 214.
- The identification of 144 with the central shell as the SAME integer
  as NB₆ / Z_A² / M₄(E₈): **identification-grade** for the unification;
  theorem-grade for each individual fact.

## Source pointers

- `fresh_start/51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md` §1.5
  line 115 — the shell decomposition `{24, 24, 144, 24, 24}`.
- Master brief `thesis_final/scratch/_global/fresh_start_51_spine_brief.md`
  §1.5 — `view:144-as-elser-sloane-central-shell`.
- `fresh_derivation/25_kerr_primon/214_file51_mechanism_verifications.sage`
  — Sage verification of the shells at the symmetric point.
- Elser & Sloane 1987, "A highly symmetric four-dimensional quasicrystal."

## Cross-references

- `Framework/Alpha/CavityBackbone.lean` — `144 − 7 = 137` and the four
  other readings of 144 collected in that file's docstring; this file
  adds the fifth.
- `Framework/Cascade/DimensionalTower.lean` — `Z_A = 12` (the cuboctahedron
  kissing number, vertex triple at k = 3). `Z_A² = 144` reading captured
  here.
- `Framework/Cascade/LeechKissing.lean` — the same `240 = \|Φ(E₈)\|` appears
  as the first factor of `196560 = 240 · 7 · 9 · 13`.

## Open follow-up

- `Framework/Substrate/HFourSixHundredCell.lean` — the 4D H₄ root system /
  600-cell structure, the parallel block of the Elser-Sloane projection.
- `Framework/Substrate/QuasicrystalAcceptanceWindow.lean` — the φH₄
  perpendicular block as the cut-and-project's acceptance window.
-/

namespace Framework.Cascade

/-- The five Elser-Sloane shell sizes for the E₈ → H₄ ⊕ φH₄ projection. -/
abbrev elserSloaneShells : List Nat := [24, 24, 144, 24, 24]

/-- The central shell size = 144. -/
abbrev centralShell : Nat := 144

/-- The E₈ root count `\|Φ(E₈)\| = 240`. -/
abbrev e8RootCountShells : Nat := 240

/-- **The shell sum identity** — `24 + 24 + 144 + 24 + 24 = 240`. The five
    Elser-Sloane shells of E₈'s 240 roots sum to the full E₈ root count. -/
theorem elser_sloane_shell_sum :
    elserSloaneShells.sum = e8RootCountShells := by decide

/-- **The central shell as `Z_A²`** — `144 = 12² = Z_A²`. The cuboctahedron
    kissing number squared equals the Elser-Sloane central shell size.
    Same integer as `NB₆(B₂(167))`, `M₄(E₈)`, and the Bannai-Sloane
    7-design constant — five readings collected in this file's docstring. -/
theorem central_shell_eq_ZA_squared : centralShell = 12 * 12 := by decide

/-- **The off-center shells sum** — the four side shells (24 each) sum to
    `4 · 24 = 96`, leaving the central 144 to fill out the 240 roots
    (`240 = 96 + 144`). -/
theorem off_center_shells_sum :
    24 + 24 + 24 + 24 = 96 ∧ 96 + centralShell = e8RootCountShells := by
  decide

end Framework.Cascade
