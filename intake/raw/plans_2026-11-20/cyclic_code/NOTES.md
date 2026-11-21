# cyclic_code: "use the cyclic code for the bound with coin flips adding up"

Tom's idea, taken as: the binary quadratic-residue (QR) codes (Hamming at 7, Golay at 23) have a square-root bound on
their minimum odd weight; the coin (the quadratic character) has Gauss sum of size exactly `√p`; can a code quantity of
size about `√x` serve as the multiplicity `m` of the Stepanov count's size window (`RH.StepanovWindows.SizeWindows`:
`x^{1/2−ε} ≤ m ≤ x^{1/2+ε/2}`, used by `RH.AlpoSkeleton.StepanovAt`).

Files: `CyclicCode.lean` (namespace `RH.CyclicCode`, imports `Mathlib` and the sealed `Vendor.Whole.Nov18.TwoSheets`),
`CyclicCode.out` (every theorem's `#print axioms`), `build.sh` (elaborates a copy with the axiom lines under
`.lake/cyclic_code_scratch/`, about 10 s), `scratch/` (quick tests). Not sealed, no door into the DAG.

## What the record has (searched)

- `Vendor/Whole/Nov18/TwoSheets.lean`: the extended QR codes mod 7 and 23 as kernel-listed masks (`qr7Words`,
  `golayWords`), `qr7_enumerator`, `golay_enumerator`, `golay_weights` (weights `≡ 0 mod 4`, never 4), `qr7_weights`,
  `qr7_eq_cube`, `golay_swap`, `hamming_swap`. No minimum-distance statement for the unextended codes, no general QR code.
- `intake/raw/plans_2026-11-18/brandt_primes/` (`GoldenCodes.lean`; backlog row 672): the extended QR codes at 167, 191,
  199 (self-dual, doubly even, swap-invariant); its row says "not proved: the minimum weight".
- `compute/INDEX.md`, `dag/STATE.md`, `LIVE_PROOF.md`, `dag/backlog.tsv` searched for Golay / quadratic residue / Gauss sum /
  Pólya / minimum weight / minimum distance: no earlier run of the square-root bound, of QR minimum distances against
  `√p`, of the coin's Gauss sum, or of incomplete character sums. (`2026-11-12_sampled_polya` is the Pólya kernel, not
  Pólya–Vinogradov.) No `gaussSum` use in `intake/raw/plans_2026-11-1*/` or `plans_2026-11-20/` before this folder.
- Not read: `new-physics/ym_gap/YMGap/` (`GolayQR.lean` etc.), `LettersCharacters.lean` beyond its theorem list,
  `MotiveLocal`; `.lake/alpo` not read (the size window was taken from our `StepanovWindows.lean`, line 122).

## A. Quick tests (measured)

`scratch/qr_gens.sage` builds the QR code of length `p` as the cyclic code with generator `∏_{r square}(X − α^r)`
(dimension `(p+1)/2` asserted); `scratch/qr_distance.sage` (exact minimum distance by Sage/GAP; did not finish past 47 in
10 min, its output `qr_distance.out`); `scratch/t71.sage` (exact at 71 by GAP, 203 s: 11); `scratch/qr_search.py`
(Leon-type random information sets, words with at most 2 nonzero coordinates on the set: an UPPER bound on `d`;
`qr_search.out` 1000 iterations, `qr_search_long.out` 15000 iterations for `p ≥ 151`). Exact values (GAP) through 71
agree with the search. Search values at 73–239 agree with the published QR table as I remember it (not checked against a
source here); at 257 the search had not converged (found 37 odd, published 33).

| p | p mod 8 | d | d/√p | p^0.55 (ε=0.1) | p^0.625 (ε=0.25) | p^0.75 (ε=0.5) |
|---|---|---|---|---|---|---|
| 7 | 7 | 3 | 1.134 | 2.92 no | 3.37 yes | 4.30 yes |
| 17 | 1 | 5 | 1.213 | 4.75 no | 5.88 yes | yes |
| 23 | 7 | 7 | 1.460 | 5.61 no | 7.10 yes | yes |
| 31 | 7 | 7 | 1.257 | 6.61 no | 8.55 yes | yes |
| 41 | 1 | 9 | 1.406 | no | yes | yes |
| 47 | 7 | 11 | 1.605 | no | 11.09 yes | yes |
| 71 | 7 | 11 | 1.305 | no | yes | yes |
| 73 | 1 | 13 | 1.522 | no | yes | yes |
| 79 | 7 | 15 | 1.688 | no | 15.35 yes | yes |
| 89 | 1 | 17 | 1.802 | no | 16.53 **no** | yes |
| 97 | 1 | 15 | 1.523 | no | yes | yes |
| 103 | 7 | 19 | 1.872 | no | 18.11 **no** | yes |
| 113 | 1 | 15 | 1.411 | no | yes | yes |
| 127 | 7 | 19 | 1.686 | no | yes | yes |
| 137 | 1 | 21 | 1.794 | no | 21.65 yes | yes |
| 151 | 7 | 19 | 1.546 | no | yes | yes |
| 167 | 7 | 23 | 1.780 | no | 24.50 yes | yes |
| 191 | 7 | 27 | 1.954 | no | 26.65 **no** | yes |
| 193 | 1 | 27 | 1.944 | no | 26.82 **no** | yes |
| 199 | 7 | 31 | 2.198 | no | 27.34 **no** | yes |
| 223 | 7 | 31 | 2.076 | no | 29.36 **no** | yes |
| 233 | 1 | 25 | 1.638 | no | yes | yes |
| 239 | 7 | 31 | 2.005 | no | 30.65 **no** | yes |
| 241 | 1 | 31 | 1.997 | no | 30.81 **no** | yes |
| 257 | 1 | ≤37 (unconverged) | — | no | 32.08 no if d ≥ 33 | yes |

(d is the minimum weight of the QR code; in every row it is odd and the extended code's is d+1, checked exactly to 47.)

- `d² ≥ p` at every p; `d² − d + 1 ≥ p` at every `p ≡ 7 mod 8`, with equality at 7 only (`9 − 3 + 1 = 7`).
- `d/√p` runs from 1.134 (p = 7) to 2.198 (p = 199) and drifts upward over the range.
- The lower window `p^{1/2−ε} ≤ d` holds at every p (it is the theorem). The upper window `d ≤ p^{1/2+ε/2}` FAILS at every
  p tested for ε = 0.1; for ε = 0.25 it fails at 89, 103, 191, 193, 199, 223, 239, 241 (and 257 by the published value);
  for ε = 0.5 it holds throughout. So on this range `d(p)` only bounds the multiplicity from below; it cannot be the
  multiplicity `m` for the small ε the size bound wants. Whether `d(p) ≤ p^{1/2+δ}` for large p is not known (it is open
  whether QR codes have `d` growing faster than `√p`; the data's upward drift of `d/√p` is against it).
- Gauss sums (`scratch/pv_gauss.gp`, PARI): `|G|² = p` to 1e-35 and `G² = χ(−1)p` at every p ≤ 257 tested. The largest
  incomplete sum `max_N |Σ_{n≤N} (n/p)|` is between 0.485√p (p = 17) and 1.423√p (p = 239); it is far under `√p log p`
  (e.g. 22 vs 84.7 at 239). The largest ratios are at `p ≡ 7 mod 8` (χ odd), the smallest at `p ≡ 1 mod 8`.

## B. Lean (`CyclicCode.lean`; every theorem on `[propext, Classical.choice, Quot.sound]` or fewer, see `CyclicCode.out`)

1. **Proved (from Mathlib).** `coin p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)`;
   `gaussSum_coin_sq`: `gaussSum (coin p) ψ ^ 2 = coin p (−1) * p` for ψ primitive (Mathlib's `gaussSum_sq`);
   `norm_sq_gaussSum_coin`: `‖gaussSum (coin p) ψ‖ ^ 2 = p`; `norm_gaussSum_coin_std`:
   `‖gaussSum (coin p) ZMod.stdAddChar‖ = √p`. Pólya–Vinogradov is not in Mathlib and is not proved here (measured only).
2. **Proved (derived from the sealed codes).** `golay_min_ext` (nonzero words of the extended code mod 23 weigh ≥ 8, from
   `golay_weights` by omega), `golay_min` (punctured at ∞: ≥ 7), `golay_seven` (weight 7 occurs, `decide +kernel`),
   `golay_sqrt_bound` (`23 ≤ w²`, `23 + w ≤ w² + 1` for every nonzero punctured word; `7² = 49`, `49 − 7 + 1 = 43`);
   `qr7_min_ext`, `qr7_min` (≥ 3), `qr7_three`, `qr7_sqrt_bound` (`7 ≤ 3²`, and `7 + 3 = 3² + 1`: the sharp bound is an
   equality at 7). `wt_succ` relates `TwoSheets.wt n` to `wt (n+1)`.
3. **Proved for every odd prime p.** Setup: words `c : ZMod p → ZMod 2`; `ψ : AddChar (ZMod p) K` primitive, `K` a field of
   characteristic 2 (`ψ(x) = α^x` for a primitive `p`-th root α); `ev ψ k c = Σ_x c(x)ψ(kx)`;
   `QR ψ` = the words with `ev ψ k c = 0` at every nonzero square `k` (the QR code; `NR ψ` at the nonsquares); `conv` the
   cyclic product; `mult n c = c(n⁻¹·)`. Lemmas: `ev_conv` (transform of a product is the product), `ev_mult`,
   `mult_mem_NR` (a nonsquare multiplier carries QR to NR, via `isSquare_mul_of_not`), `const_of_ev` (transform zero at
   every nonzero frequency ⇒ constant, by Fourier inversion with `AddChar.sum_mulShift` and `(p : K) = 1`),
   `conv_mult_eq_one` (**the multiplier argument**: odd-weight `c ∈ QR`, `n` nonsquare ⇒ `c * mult n c` is all ones),
   `le_wt_mul_wt` (support counting). Results: `sqrt_bound`: `p ≤ wt c ^ 2`; `sqrt_bound_sharp`: if `−1` is a nonsquare,
   `p + wt c ≤ wt c ^ 2 + 1` (off-diagonal counting with `n = −1`); `ones_mem_QR`, `wt_ones`, `dOdd` (the minimum odd weight,
   `Nat.find`), `sq_dOdd`: `p ≤ dOdd ^ 2`. What changed from the brief: no hypothesis `p ≡ ±1 mod 8` is needed for the bound;
   that congruence is what makes `QR ψ` the code of dimension `(p+1)/2` (when 2 is a nonsquare, Frobenius forces `QR ψ` to
   the constant words and `dOdd = p`). Not proved in Lean: the dimension of `QR ψ`, and that the sealed `golayWords` /
   `qr7Words` (punctured) equal `QR ψ` for some ψ (§2 and §3 are separate; the scratch Sage generator is `QR ψ` by
   construction).
4. **Proved.** `CodeMultiplicity p ε m := p ≤ m² ∧ m ≤ p^{1/2+ε/2}` (the named hook) and `window_of_codeMultiplicity`:
   it gives `p^{1/2−ε} ≤ m ≤ p^{1/2+ε/2}`, the multiplicity clause of `SizeWindows` at `x = p`; `dOdd_window`: for `m = dOdd`
   only the upper half is a hypothesis. From test A the upper half is false for `m = d(p)` at every p ≤ 241 when ε = 0.1,
   and at 8 of the 24 primes when ε = 0.25.

## C. What the code's bound gives toward the Stepanov count, and what it does not

- **Gives:** a canonical integer at the level, `d(p)` (the minimum odd weight of the QR code mod p), with `d(p) ≥ √p`
  proved for every odd prime (and `d² − d + 1 ≥ p` when `p ≡ 3 mod 4`). So the lower clause `x^{1/2−ε} ≤ m` of
  `SizeWindows` holds for `m = d(p)` at `x = p`, and at any `x ≤ p^{1/(1−2ε)}`. The coin side gives the exact
  `|G(χ_p)| = √p` (proved) and incomplete sums under `1.43√p` (measured).
- **Does not give:** (i) the upper clause `m ≤ x^{1/2+ε/2}`: false on the tested range for ε ≤ 0.25 at many p, and not
  known asymptotically. (ii) The count inequality itself, `nT·m·b·(nT2/n)/2·(G − S − 4x^{1/2+ε}) ≤ Err + 2·nT·m·b/x`, which
  is a statement about `Gm(x)`, a sum over the integers/primes `n ≤ x` of the level's von Mangoldt weights; the code's
  bound and the Gauss sum are statements over the residues mod one prime `p`, a complete sum. Square-root cancellation in
  the complete sum (`|G| = √p`, Weil-type) does not transfer to the sum over primes `n ≤ x` (that transfer is GRH for
  `L(s, χ_p)`). Nothing here bounds `Gm`, `Err`, `nT`, `nT2`, `b`, `k`, `aE`.
- **The statement that would join them:** a Stepanov auxiliary-polynomial lemma with the code supplying the multiplicity:
  for all large `x` there is a prime `p` with `x^{1−2ε} ≤ p` and `d(p) ≤ x^{1/2+ε/2}`, and auxiliary data
  `(n, nT, nT2, b, k, aE, Err, S)` with `m := d(p)` satisfying the rest of `SizeWindows C ε x` and the count inequality
  for `G = (Level.cyc ψ).Gm x`, i.e. `StepanovAt o C ε x G` with its `m` witnessed by `dOdd`. The window part of that
  is `window_of_codeMultiplicity`; the count inequality is the whole content of the skeleton's open
  `stepanov_on_windows` and the code does not touch it. The open input of this route is therefore unchanged
  (`stepanov_on_windows`), plus a new false-on-the-range requirement `d(p) ≤ p^{1/2+ε/2}`.

## D. Against the skeleton's Stepanov node (added when this was built and filed)

Built here with `sh intake/raw/plans_2026-11-20/cyclic_code/build.sh` from the repository root, 9 s: no error, no warning,
no `sorry`; `CyclicCode.out`: 39 theorems, each on `[propext, Classical.choice, Quot.sound]` or fewer. Written by an Opus
agent; the tests in §A are quick tests (`scratch/`), not receipts.

The second fill pass of `plans_2026-11-20/alpo_skeleton/` (`FILL2.md` §1a) proved `windowBound_iff_stepanov`: in the
skeleton's `StepanovAt` the multiplicity enters only through the size window, and with explicit witnesses every `m` in
the window (`MultWindow ε x m`) turns the count inequality into the bound `G ≤ 4(o + 1) x^{1/2+ε} + 4/x` itself. So a
multiplicity from the code changes nothing at that node as it is stated. It would matter only in a form of the node where
the error `Err` is computed from an auxiliary object of multiplicity `m` (in the outside tree that is `ch_core`'s
construction, not read; here the nearest form is the skeleton's `LevelAuxM`, auxiliary integers with a count and a size).
The window alone is no constraint on the code either: at the scale `x = d(p)²` the integer `d(p)` is in the window for
every `ε`, as any integer is at its own square; what §A measures is that `d(p)` leaves the window at the scale `x = p`.
