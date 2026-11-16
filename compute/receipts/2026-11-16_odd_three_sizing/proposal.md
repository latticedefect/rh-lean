# odd_three_sizing — proposal (registered 2026-11-16, before any computation)

Tom: "Odd-sector sizing run" (to: a registered run that sizes the certificate for the odd sector at level 3, before any Lean).
Does the method that proves the odd sector at level 2 (`RH.DoorH3.oddBound_two`, restated as the sealed
`RH.OddSectorTwo.oddSector_two_ge`) reach level 3, and with how many modes? A positive certificate at level 3 gives
`RH.LevinsonStep.OddPos 3`, the first hypothesis of the sealed door `RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross`
(the even sector at level 3 is the sealed `weilForm_nonneg_of_le_seven_halves`), so the Levinson door's open input would move
from `Cross (log n) (log (n + 1))` for `n ≥ 2` (`RH.OddSectorTwo.riemannHypothesis_of_cross_two`) to `n ≥ 3`.

## Earlier runs of the idea (read 2026-11-16)
* `2026-11-12_door_ground_states` (ML inconclusive; D positive): the door's form, pole included, both sectors; the odd sector's
  least value is `0.0731039` at `x = 2` and `1.4928·10⁻⁵` at `x = 3` (`J = 80`, dps 70; `1.4933·10⁻⁵` at `J = 64`). Measured, not
  certified.
* `2026-11-12_odd_prime_two_cert` (positive): a dual certificate for the odd sector **without** its pole term at level `11/5`
  (29 frequencies, 324 pieces). Not the form with the pole term, and not level 3.
* `2026-11-04_weil_levinson` (NEG): the sectors in Levinson's form; a lowered prime weight is lost in the odd sector first.
* `2026-11-01_parity_gap` (MIXED): parity interlacing of the ground states; no certificate.
* `plans_2026-11-12/door_h3_level_two/` (Lean, NOTES): the level-2 method; with exact `d_k` it gives 0.0568 at `K = 5` and its
  certificate (`K = 7`, six low modes) proves `15267/312500 = 0.0488544`.
No run has computed the level-2 method's bound at any level above 2.

## Objects (fixed before the run)
Level `x`, `L = log x`. For `k ≥ 1` (DoorH3's `form_two_ge` with the prime comb, its NOTES' last paragraph):

    d_k(x) = c_L + W_k/2 + p_k − Σ_{2 ≤ n < x} Λ(n) n^{−1/2} cos(πk log n / L)

* `c_L = (k(0) + ∫_L^∞ w)/2` (ArchLevy's `archPair`), `k(0) = Re ψ(1/4) − log π = −γ − π/2 − 3 log 2 − log π`,
  `w(y) = 2e^{−y/2}/(1 − e^{−2y})` (`levyW`), `∫_L^∞ w = 2 Σ_{j ≥ 0} e^{−(2j+½)L}/(2j + ½)`;
* `W_k = ∫₀ᴸ w(y)(1 − cos(πky/L)) dy = Cin(πk) + ∫₀ᴸ (w(y) − 1/y)(1 − cos(πky/L)) dy`;
* `p_k = 4 sinh(L/2) (−1)^k / (1 + 4(πk/L)²)` (DoorH3's `poleCos_eq`);
* the comb reads `Φ(log n)`, `Φ = 2A_g`; `n = x` itself reads `Φ(L) = 0` and is left out. At `x = 3` the comb is the prime 2 alone.

The odd sector (DoorH3's `coef_odd_psi`, `gram`): for `h` on `[0, L]`, antisymmetric about `L/2` (an odd window moved to `[0, L]`),
`a_k = ∫₀ᴸ h ψ_k`, `ψ_k = cos(πky/L)` for odd `k`, `sin(πky/L)` for even `k`, `Σ_{k ≥ 1} a_k² = L ∫ h²`, and

    R(h) = (2/L) Σ_{k ≥ 1} d_k a_k² / ∫₀ᴸ h²,    μ_odd(x) = inf R.

**The level-2 method at cutoff `K`:** `δ_t = inf_{k ≥ K} d_k`, `m_k = δ_t − d_k` (`1 ≤ k < K`), `G = ½I + B/π` on `k = 1 … K−1` (`B` the
`gB` table of `gen_cert.py`), `λ' = λ_max(G^{1/2} diag(m) G^{1/2})`, and

    β(K) = 2(δ_t − λ').

`β(K)` is the exact least value of `R` with `d_k` replaced by `δ_t` for `k ≥ K`: a lower bound of `μ_odd`, nondecreasing in `K`.
**Variant (parity tails):** `Σ_{k odd} a_k² = Σ_{k even} a_k² = (L/2) ∫ h²` separately, so the tail may take two constants
`δ_o = inf_{odd k ≥ K} d_k`, `δ_e = inf_{even k ≥ K} d_k`, `m_k = δ_{parity of k} − d_k`, `β′(K) = δ_o + δ_e − 2λ''`. (The same as
adding a free `t(−1)^k` to `d_k`, which does not change `R` because `Φ(L) = 0`; the level-2 certificate did not use it.)

Numerics: double precision; `Cin` by scipy's `sici`; `∫₀ᴸ (w − 1/y) cos(πky/L)` for `k ≤ 10⁶` by a DCT-I of `w − 1/y` on `2²¹ + 1`
points; `K = 2 … 200`. `μ_odd(x)` in the orthonormal basis `√(2/L) cos((2j−1)πy/L)`, `j ≤ J` (`J = 120, 160, 200`): the odd modes
are diagonal, the even modes enter through the exact change of basis `(8m/π)/(4m² − (2j−1)²)`, summed to `m = 4·10⁶` with the
rest by its leading term.

Levels: `x = 3` (the target), `x = 2` (the control); reported, not rules: `x = 2.25, 2.5, 2.75`.

## Hypothesis and decision rule
**H (the level-2 method reaches level 3).**
* POSITIVE if `β(K) > 0` or `β′(K) > 0` at `x = 3` for some `K ≤ 30` (at most 29 low modes: the size of the record's largest such
  certificate, `odd_prime_two_cert`'s 29 frequencies; level 2 used 6).
* NEGATIVE if `β(K) ≤ 0` and `β′(K) ≤ 0` at `x = 3` for every `K ≤ 200`: no certificate of this method with up to 199 low modes.
* INCONCLUSIVE otherwise: the method reaches level 3 at a first `K₀` between 31 and 200, a size not tried in Lean; `K₀` reported.
No expectation by hand: the level-2 certificate at `K = 7` kept 67% of the true margin; how fast `β(K) → μ_odd` at level 3 is what
the run measures.

Sizes reported at `K₀` (and at `K₀ + 5`, `K₀ + 10`): the number of low modes `K₀ − 1` (the size of the `LDLᵀ`); the margin
`δ_t − λ'`; `K_tail`, the least `k₁ ≥ K₀` beyond which `d_k ≥ δ_t` follows from the amplitude bound of the prime term alone (below it
each mode needs its own cosine bound in Lean); the decimal digits the rational data need so that rounding keeps the bound positive.

## Controls (a failure makes the verdict INCONCLUSIVE)
* **C1 (level 2):** at `x = 2`, `β(5) = 0.0568 ± 2·10⁻⁴` (DoorH3 NOTES) and `β(7) ≥ 0.0488544`; the certificate's rational data
  (`cert_data.txt`: `δ_k`, `δ_t`) lie below the computed `d_k`, `inf_{k ≥ 7} d_k`.
* **C2 (`W_k`):** the DCT values of `W_k` for `k ≤ 40` equal mpmath quadrature at dps 30 to `10⁻¹²` absolute, at `x = 2` and `x = 3`.
* **C3 (truth):** `μ_odd` reproduces `door_ground_states`' recorded values, `0.0731039` at `x = 2` to `10⁻⁴` relative and
  `1.4928·10⁻⁵` at `x = 3` to `1%` relative, at `J = 200`, with `J = 160` and `J = 200` agreeing to the same tolerance.
* **C4 (below truth):** `β(K)`, `β′(K) ≤ μ_odd(x)` for every `K` (else a bug).
* **C5 (tail):** at every `K ≤ 200`, `inf_{k ≥ K} d_k` is attained below `k = 10⁵`, and the lower envelope
  `c_L + (Cin(πk) + ∫₀ᴸ (w − 1/y) − max_{k' ≥ k} |∫₀ᴸ (w − 1/y) cos(πk'y/L)|)/2 − 4 sinh(L/2)/(1 + 4(πk/L)²) − Σ_n Λ(n) n^{−1/2}` at
  `k = 10⁵` exceeds it.

VERDICT: the rule of H, with C1–C5 passing.

## NODES
None edited. Context: sealed `RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross`, `RH.OddSectorTwo.oddSector_two_ge`,
`RH.OddSectorTwo.riemannHypothesis_of_cross_two` (`Vendor/Whole/Nov13/OddSectorTwo.lean`), `RH.DoorH3.oddBound_two`
(`Vendor/Whole/Nov12/OddSector.lean`, from `plans_2026-11-12/door_h3_level_two/`).

## Addendum A (registered 2026-11-16, after a smoke test and before the run)
A smoke test of the script at reduced sizes (`NGRID 2¹⁶`, `d_k` to `k = 2000`, `K ≤ 60`, `J = 40, 60`, sine sums to `m = 2·10⁵`;
output in `.lake/odd_three/smoke/`, not kept) failed C1, C3 and C4 for three reasons, none in the objects:
1. **C1's cutoff.** DoorH3's NOTES ("exact `d_k` gives 0.0568 at `K = 5`") count the low modes, five of them: in this proposal's
   convention (`K` the first tail mode) that is `β(6)`. C1 now reads `β(6) = 0.0568 ± 2·10⁻⁴`; the rest of C1 is unchanged.
2. **`λ'` when the `m_k` are negative.** `sup_h a·diag(m)a / (L ∫ h²)` is `max(λ_max(G^{1/2} diag(m) G^{1/2}), 0)`: functions `h`
   with no low-mode component exist, so the supremum is never below 0. The proposal's `λ'` and `λ''` are replaced by these maxima
   (C4 caught the difference at `x = 2.5`, `K = 2`, where every `m_k < 0`).
3. **C3's basis size.** In the cosine basis `μ_odd(J)` approaches the recorded value like `J^{−1.5}` (smoke: `J = 40, 60` at
   `x = 2` are `1.9·10⁻⁴`, `1.0·10⁻⁴` above it), so `J = 200` cannot meet C3's `10⁻⁴` at `x = 2`. The bases are `J = 400, 500, 600`;
   C3 compares `J = 600` with the record and `J = 500` with `J = 600`.
Also fixed, and written here because the proposal says otherwise: `d_k` by the DCT for `k ≤ 10⁵` (at `10⁶` the trapezoid on `2²¹`
points is not accurate); above `10⁵`, `∫₀ᴸ (w − 1/y) cos(πky/L)` by its two boundary terms (error `O(k⁻⁴)`), and in C5 its bound by
`(|g′(0)| + |g′(L)| + ∫|g″|)/(πk/L)²` (`g = w − 1/y`), an upper bound of the proposal's `max_{k′ ≥ k}`. `K_tail` uses the computed
`∫₀ᴸ (w − 1/y) cos(πky/L)` and `|p_k|` with the prime term at its amplitude. The rules of H and the verdict are unchanged.
