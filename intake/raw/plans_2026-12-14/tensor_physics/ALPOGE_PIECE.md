# What we bring from Levent Alpöge's RH, and which piece sits where in OpenAI's mechanism (2026-12-14)

Tom: "compute the paired-rows separation system and then have what are we bringign form levents RH as the peice".

**Read for this file:**
- `dag/STATE.md` (rows for `alpoge_statements`, `rho_delta`, the glued genus, the RH root);
- `intake/raw/plans_2026-12-13/alpoge_statements/COMPARE.md`;
- `intake/raw/plans_2026-11-20/alpo_skeleton/FILL5.md` and `Lift.lean`;
- `Ports/GrhCompact/ATTRIBUTION.md`, head only.

**Not read:** the rest of `alpo_skeleton` (`FILL2–4.md`, `N4_MECHANICS.md`, `Slope.lean`, `Core.lean`); grh-compact's own
proofs; `rho_delta`'s notes beyond its `dag/STATE.md` row.

Alpöge's own tree (`.lake/alpo`) is not in this checkout. It was gitignored and gone after the re-clone
(`glued_genus_handover.md`). The construction below is as read from it on 2026-11-21 (`FILL5.md`).

## 1. What of Alpöge's RH is in rh-lean

The RH root closes through OpenAI's ERH (`Ports/OAIPort`), not through Alpöge. Three bodies of his work are in the record.

| piece | where | status | used for |
|---|---|---|---|
| **The Galois side:** grh-compact, Anthropic's rewrite of his proof (attached Galois representations, spherical compatibility) | `Ports/GrhCompact`; the `sphericalCompat_std` cone, 504/504 on the standard axioms | in the tree, proved | the glued genus's descent chain for `QuadraticDescent`: Brauer–Nesbitt, Schur and grh-compact's Chebotarev cone (`Vendor/Dec12/UnitaryTransfer.lean` and the descent modules). `GlobalHolonomy` at rank 16 still has two open statements, HeckeMatch's (G) and its target. It does not reach Deligne's `ρ_Δ`: every attachment there assumes `StablyUnram E` (`rho_delta`). |
| **The statement:** his 41 released statements, with ERH among them | `Vendor/Whole/Dec13/AlpogeStatements` (`Alpoge.<File>.Statement` as hypotheses) | statements only; his proofs are withheld | `alpoge_iff`: his ERH is OpenAI's `CriticalLine` plus `NoZeroRightOfOne`. `riemannHypothesis_of_alpoge`, `kerrPicture_of_alpoge`. The hub of his release is Vojta's height inequality. |
| **The construction's shape:** the alpo.ge RH proof (nearly orthogonal rows of Bessel periods of lifted forms, depth at inert places, a period-formula height, the Harder–Narasimhan slope theorem) | `intake/raw/plans_2026-11-20/alpo_skeleton/` (`RH.AlpoSkeleton.Lift`: `LiftAux`, `abs_det_le_rowNorm`, `pow_sum_dvd_det`, `det_ne_zero_of_nearOrth`) | shape proved over ℤ; the nodes `lift_on_windows` and `host_on_windows` are open (`sorry`) | nothing on the live path |

## 2. Which piece sits in which slot

OpenAI's comparison and Alpöge's alpo.ge proof are both Stepanov–Bombieri transplants. Slot by slot:

| slot | OpenAI (ERH, tensors and pressure) | Alpöge (alpo.ge, as read in `FILL5.md`) | in the record |
|---|---|---|---|
| multiplicity `m ≈ √x` | `m = q^u ≍ X^{1/2−δ}`, from Frobenius at the digit prime, `b^m ≡ b mod q` | `m ∈ [x^{1/2−ε}, x^{1/2+ε/2}]` (`LiftOnWindows`) | `scale_digit_frobenius`, `m_le_rungSpin` |
| the counted primes and their local depth | tags at band primes `p ≈ X`: Dwork's slope `(p−1)/p²` per power | the lattice `τ_w` deep at places over inert primes of a CM host; the depths cover the class sums (`LinkG`) | `local_le_shifted(_tags)`; `pow_sum_dvd_det`, `dvd_row`, `count` |
| **a pairing that costs almost nothing** | **paired rows `e(−uv)`** separating a product's phase, so tags add (`separate_phases`). Cost at `p`: digit sums, `t·gap = ½ log(t/e₀) + κ_p` (receipt `2026-12-14_paired_rows`) | **nearly orthogonal lifted rows** (`LinkS`: Gram off-diagonal within `e^{−x^{ε/8}}`). Cost at ∞: the Hadamard gap, about 0 | `pair_coeff_valuation`; `det_ne_zero_of_nearOrth`, `abs_det_le_rowNorm` |
| archimedean size | heights `WidthLE`, `log‖T‖₂` in the product formula | `htMap(Bk u) ≤ hExpl6`, with Γ-terms `logHook` (`LinkDIV`) | `LiftAux.height` |
| the global inequality | product formula for tensors (Theorem A.1) through the pressure | Harder–Narasimhan slope theorem (Hadamard at rank one) | `ProductFormulaAt`; `slopeIneq_rank_one` |
| what stays open here | nothing: the port is closed on the standard axioms | `lift_on_windows`, `host_on_windows` | |

**The piece of Alpöge's proof that answers the paired rows is his near-orthogonal period rows.** OpenAI needs a pairing
whose local (`p`-adic) price equals its geometric price; Alpöge needs rows whose archimedean size equals their determinant.
Measured in `2026-12-14_paired_rows`:
- **OpenAI's pairing costs a carry count at `p`.** The coefficient `π^r/r!` has valuation `s_p(r)/(p−1)`
  (`pair_coeff_valuation`), so the gap is half a `log p` per base-`p` digit position, `O(t^{−1} log t)`.
- **The record's code chain is Alpöge's condition with zero loss.** `codeMat m`, the `±1` character table of `(ℤ/2)^m`,
  is exactly orthogonal: Hadamard gap 0, with its whole depth at the place 2 (`v₂(det) = m·2^{m−1}`).
- **Stepanov's Vandermonde rows are the opposite extreme.** They lose `≈ 0.44 N² log N` to Hadamard, which is why a
  polynomial auxiliary cannot pass Alpöge's layer (`FILL5.md` §3).

## Correction (2026-12-14, Tom: "why don't you take it are't there good cleaned up version of his proof")

**The rows are not out of reach.** The cleaned-up edition exists and contains his lifted rows: **grh-compact**
(lsernau/grh-lean @ `72fead1`, `grh-compact/`; Anthropic's rewrite of Alpöge's proof).
- **Size and checks:** 796 files, about 76,000 lines, standard axioms, Comparator-checked. It is pinned to Lean v4.35.0
  and Mathlib `56a0058`.
- **Where a copy is:** a full checkout sits in another session's scratchpad
  (`/private/tmp/claude-501/s/793593296101/scratchpad/src_grh/grh-lean/grh-compact`), not in this repository.
  `upstream/` here holds 2 of its files, and `Ports/GrhCompact` holds 503 of its 573 `Lib` modules, ported to our pin.

**Its main inequality (⋆)** (`src/New/Main.lean`) bounds the weighted count of non-split primes `≡ 1 mod N₀` "by size
against divisibility" (Bombieri's method), at `x^{−1/2+O(ε)}`. It combines three parts:
- A, short forms;
- B, enough forms;
- C, integral forms are long.

**His lifted rows are part C** (`src/New/Rows`, 19 files). They are `Data.rows`, good forms on an indefinite `U(r)`,
`m ∈ [√x, 2√x]` theta lifts:
- `MemberOrthogonality`: forms killed by theta descent, the level's reflection sums and one Hecke polynomial have zero
  theta periods, so the comparison forms are orthogonal to them. This is `LinkS`, near-orthogonality.
- `Separation`: products of theta forms detect all good forms (non-degeneracy).
- `RowVolume`: the volume of the chain factors into single-lift volumes.
- `StackedDeterminants`: the exchange of theta kernels with explicit determinant polynomials.

**What taking it costs on our pin** (import cones counted from the checkout against `Ports/GrhCompact`):

| target | cone | modules not yet ported | lines |
|---|---|---|---|
| `New.Rows.StackedDeterminants` | 242 | 3 | 416 |
| `New.Rows.MemberOrthogonality` | 644 | 145 | 21,975 |
| all of `New.Rows` | 712 | 209 | 32,150 |
| `New.Endgame.LongForms` (part C) | 785 | 282 | 42,444 |
| `New.Main`, the whole proof (`New.grh`, RH and GRH) | 793 | 290 | 43,437 |

**Ported (2026-12-14, Tom: "just port it", "just fix the errors"; `../grh_full_port/NOTES.md`).**
- The whole cone of `New.Main` is in the tree: `Ports/GrhCompact`, 795/795 built, 62 `-- PORT:` lines in 43 of the 290
  copied files.
- His lifted rows (`New.Rows.*`) are built. `New.grh` is on the standard axioms, gives Mathlib's `RiemannHypothesis`, and
  has exactly the type of the tree's GRH root.

## 3. The answer

- **In use today:** the Galois side, grh-compact. It is the only piece of Alpöge's RH that rh-lean's Lean applies: the
  glued genus's descent chain toward rank-16 holonomy, which still has two open statements (HeckeMatch's).
- **For the mechanism we have been watching** (tags, pressure, paired rows), the piece is his near-orthogonal lifted rows
  (`LinkS`), with their inert-place depths (`LinkG`) and period height (`LinkDIV`).
  - In OpenAI's proof this is the job of the tensor geometry: the Frobenius at `q` for multiplicity, the paired rows for
    separation, and the pressure for size.
  - The record has its shape over ℤ (`LiftAux`, proved). The rows themselves are in grh-compact's `src/New/Rows`, which
    is not yet ported: see the correction above. Taking them costs about as much as taking his whole proof.
- **Untested reading:** the two proofs make the same pairing cheap at opposite places, OpenAI's at the finite places
  (`p`-adic carries) and Alpöge's at infinity (orthogonality). The code chain is the one object in the record that is
  cheap at both: exactly orthogonal, and invisible at every odd place (`CodeTensor.price_walsh_two_adic`).
