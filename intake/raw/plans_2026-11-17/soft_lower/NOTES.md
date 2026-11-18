# soft_lower (2026-11-18)

Tom: "try and attack close RH wtf please", "Yes, do it", "Yes, first rung".

The soft door: the Weil form does not have to be non-negative on pole-free windows. A lower bound that grows like a
power of the level is enough, and the power is the width of the strip it leaves open.

| file | what |
|---|---|
| `SoftLower.lean` | namespace `RH.OneSided`, 1 definition, 13 theorems, no `sorry`; imports the sealed `Vendor/Whole/Nov15/PhotonFreeDoor`, `Vendor/Whole/Nov17/LocalisedLimit` and six sealed statements |
| `SoftLower.out` | `lake env lean` output: 11 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`; no error, no warning |

## 1. The statements

`SoftLower e C`: for every level `x > 1` and every window `g` of level `x` with zero pole moment,
`−C · x^e · ∫ g² ≤ weilForm x g`.

| theorem | statement |
|---|---|
| `integral_mirrorWin_sq_le` | the mirror window of a piece `p` has `∫ (mirror)² ≤ 4 ∫ p²`, at every distance |
| `neg_weilSB_le_of_softLower` | `SoftLower e C`, `C ≥ 0`: `−weilSB (p(a − ·)) (shift S p) ≤ (weilS + weilS)/2 + C · e^{(S+a)e} · 2 ∫ p²` |
| `zeta_ne_zero_of_softLower` | `SoftLower e C` with `e > 0`, `C ≥ 0` gives `ζ(s) ≠ 0` for `Re s > ½ + e` |
| `riemannHypothesis_of_softLower` | `SoftLower e C_e` for every `e > 0` gives Mathlib's `RiemannHypothesis` |
| `softLower_zero_of_riemannHypothesis`, `riemannHypothesis_iff_softLower` | the converse, and the equivalence |
| `riemannHypothesis_of_bddBelow` | one constant at every level, `−C ∫ g² ≤ weilForm x g`, gives RH |
| `riemannHypothesis_of_lowerAt_rpow` | `LowerAt x (−C x^e)` at every level, for every `e > 0`, gives RH (the bottom of the full form) |

The first rung, with no hypothesis:

| theorem | statement |
|---|---|
| `sum_inv_sqrt_le`, `sum_vonMangoldt_div_sqrt_le` | `Σ_{n ≤ N} 1/√n ≤ 2√N`; `Σ_{n ≤ x} Λ(n)/√n ≤ 2 log x · √x` |
| `weilForm_ge_crude` | `−(5.39 + 4 log x √x) ∫ g² ≤ weilForm x g` on every window of every level `x > 1` |
| `softLower_crude` | `SoftLower e C` for every `e > ½`, with `C = 5.39 + 4/(e − ½)` |
| `zeta_ne_zero_of_one_lt_re_of_softLower` | through the soft door: `ζ(s) ≠ 0` for `Re s > 1` |

`weilForm_ge_crude` uses no cancellation: the pole term is a square and is dropped, the archimedean part is at least
`k(0) ∫ g²` (sealed `arch_ge_k0`, `archKernel_zero_gt2`), each autocorrelation is at most `∫ g²` (sealed
`RH.QiChain.abs_autocorr_le`), and `Λ(n) ≤ log x`.

## 2. Wiring

Route: one-sided readers (`dag/STATE.md` §4). The proof is the sealed `RH.OneSided.zeta_ne_zero_of_photonFreePos`
with the hypothesis weakened: positivity is used there once, on the mirror window of a pole-free piece, to bound one side
of the far pairing; the far-pairing door `zeta_ne_zero_of_oneSided_far` already accepts a bound growing like `x^e` and
returns no zero right of `½ + e`. The mirror window at distance `S = log x + (a + ⅛)` has level `x · e^{2a + ⅛}` and
`∫ (mirror)² ≤ 4 ∫ p²`, so `SoftLower e C` costs `C · e^{(2a+⅛)e} · 2 ∫ p² · x^e` on that side. The doors land on
Mathlib's `RiemannHypothesis` through the sealed `riemann_hypothesis_of_zeta_ne_zero`; the converse through the sealed
`photonFree_iff_rh` and `thesisRH_iff_rh`.

## 3. What it changes and what it does not

- The open input of the level routes is a sign, with measured margins down to `10⁻³⁶` at level 10. Here it is a growth
  bound: the form may be negative, by as much as any power of the level times `∫ g²`.
- It is graded. One exponent `e` gives the zero-free region `Re s > ½ + e`. The crude bound is every `e > ½`
  (`softLower_crude`), and the door returns `Re s > 1` from it (`zeta_ne_zero_of_one_lt_re_of_softLower`): the ladder's
  first rung is in Lean.
- Any `e < ½` would be a zero-free half-plane, which is not known. So the door does not make the input cheap; it says
  where an estimate has to land, and that it need not be sharp.
- It is RH-strength: `riemannHypothesis_iff_softLower` is an equivalence.

## 4. What was looked up (2026-11-18)

`dag/routes.jsonl`, `dag/intake_graph.jsonl`: doors whose hypothesis is a lower bound that is not zero. Found: the
sealed `widen_core_of_bddBelow` (one level, on the windows with `M₀ = 1`), `riemannHypothesis_iff_lowerAt_tendsto`
(lower bounds tending to 0), `zeta_ne_zero_of_oneSided_far` and the reader doors (a growth `x^e` for a reader or a far
pairing). No door with a lower bound of the Weil form growing with the level. Not searched: intake committed after
15:20 on 2026-11-17.

## 5. Not established

Nothing about `ζ`'s zeros beyond `Re s > 1`; no lower bound with `e ≤ ½`.

## 6. The next rung (by hand)

The crude bound drops the pole term and bounds the prime sum in absolute value. A lower exponent has to pair them. On a
pole-free window `∫ A_g(t) e^{t/2} dt = M₀(g)² = 0`, so the prime sum is
`Σ Λ(n) n^{−1/2} A_g(log n) = ∫ A_g(log u) u^{−1/2} d(ψ(u) − u)` plus a term bounded by `∫ g²`: the error of the prime
number theorem integrated against an autocorrelation. `SoftLower e C` with `e < ½` is a bound for that integral,
uniform over windows of every level, by `C x^e ∫ g²`. No such bound is known for any `e < ½`.
