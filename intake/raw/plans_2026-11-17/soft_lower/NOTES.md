# soft_lower (2026-11-18)

Tom: "try and attack close RH wtf please", "Yes, do it".

The soft door: the Weil form does not have to be non-negative on pole-free windows. A lower bound that grows like a
power of the level is enough, and the power is the width of the strip it leaves open.

| file | what |
|---|---|
| `SoftLower.lean` | namespace `RH.OneSided`, 1 definition, 8 theorems, no `sorry`; imports the sealed `Vendor/Whole/Nov15/PhotonFreeDoor`, `Vendor/Whole/Nov17/LocalisedLimit` and three sealed statements |
| `SoftLower.out` | `lake env lean` output: 8 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`; no error, no warning |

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
- It is graded. One exponent `e` gives the zero-free region `Re s > ½ + e`. The crude bound (the prime sum is at most
  `2 Σ_{n ≤ x} Λ(n)/√n` times `∫ g²`, of order `√x`) is `e` just above `½` and gives only `Re s > 1` (by hand).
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

Nothing about `ζ`'s zeros; no lower bound with `e < ½`; the crude bound of §3 in Lean.
