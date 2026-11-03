# jitterbug_heegner -- 2026-11-03

VERDICT: **POS by the registered rule (C1, C2)**: the Epstein window form of `Q_c = x² + xy + c·y²` (D = 1 − 4c, the vertical edge Re τ = ½ of the modular domain, the second half of
the jitterbug) is at the float floor at all seven Heegner c = 1, 2, 3, 5, 11, 17, 41 (`λ_min ≥ −3e−14` for every a ≤ 2 at both J, C1 holds) and clearly negative at 17 of 17 generic
grid points c ∈ [1, 6] (C2 needs two): 5/17 at a = 1, 12/17 at a = 1.5, 17/17 at a = 2 and 2.5. Registered sub-verdicts: **C3 (onset conjecture) POS** (zero violations, 6 of 7 onsets resolved),
but the onset is much later than `e^{2a} ≈ c`; **C4 (band ∝ e^{−2a}) MIXED** by its registered rule (no complete three-a fit on the registered δ ladder); post-hoc, the pairwise median slope of the resolved pairs is −2.08 (n = 18) and five more pairs, censored at the ladder end, are steeper than −2.7.
VH1–VH4 pass, so the verdicts stand.

## Proposal
- QUESTION: Tom ("e8, e24, jitterbug and gravity compresses numbers and folds down ... the wick rotation and flip is the photon"): the untested last leg of the jitterbug, `Q_c = x²+xy+c y²`,
  c ≥ 1; is positivity at the float floor exactly at the Heegner c and order-one negative at generic c; how wide is the positive band; does generic negativity wait for `e^{2a} > c`?
- HYPOTHESIS: Proposal P1 of `intake/raw/plans_2026-10-31/thermo_47/NOTES.md` §6.3, registered in `proposal.md` (written 2026-11-03 09:06, before any computation) with numeric criteria C1-C4.
- NODES: none.

## What was computed
Method of `2026-10-30_jitterbug` unchanged (`jb_core.py`, `jitterbug.py`, `t = 1`, parameter `c`); tiers S (96 runs), B (355; 354 eigenvalue files, one float64 overflow), O (77) as registered,
J1 = 40 + 30a, J2 = 60 + 30a. Tables: `tables.md` (registered), `tables_post.md`, `tables_c1_exponent.md` (post-hoc). Commands and timing: `RUN.md`.

## Validation (data/validate.txt, OVERALL PASS)
- VH1: the code at (c, t) = (1, 1), (2, 1) reproduces the first receipt's D = −3, −7 files for a = 1 ... 2.5, `max|diff| = 0` (bitwise equal).
- VH2: `Λ_Q` of the general-value code equals `Λ(n)(1 + χ_D(n))` for c = 3, 5, 11, 17, 41 (D = −11, −19, −43, −67, −163) at a = 2.5 (and a = 3 for c = 41): `≤ 2.2e−15`; `U` ⊂ ℤ; `b(n) = Σ_{d|n} χ_D(d)` exactly; `r(1) = 2`.
- VH3: `k_Z = k_ζ + k_L` (odd character) at those five D: `5.3e−15`.
- VH4 (c = 11 and generic c = 3.7): `Θ(1/y) = yΘ(y)` to `1e−16`; `A^sΓ(s)Z_direct` vs theta integral at s = 2+3i: `1.1e−9`, `3.5e−9`; `Λ(s) = Λ(1−s)` to `1e−16`.

## Result 1 (registered, tier S): `λ_min(c, a)` at J1 / J2
Heegner rows (full table of 24 c in `tables.md`):

| c (D) | a=1 | a=1.5 | a=2 | a=2.5 |
|---|---|---|---|---|
| 1 (−3) | +2.7e−8 / −2.4e−15 | −2.9e−15 / −2.9e−15 | −2.6e−14 / −3.0e−14 | −5.1e−10 / −3.3e−9 |
| 2 (−7) | +3.9e−8 / −5.2e−16 | +9.3e−10 / +1.5e−14 | +5.6e−15 / −1.1e−14 | −1.0e−9 / −1.1e−8 |
| 3 (−11) | +4.4e−8 / −3.5e−15 | +1.9e−7 / +1.7e−14 | +3.5e−15 / +2.5e−15 | −7.9e−14 / −8.1e−14 |
| 5 (−19) | +4.7e−8 / −6.9e−16 | +2.0e−7 / +1.9e−14 | +7.2e−10 / +5.5e−14 | −8.5e−14 / −9.5e−13 |
| 11 (−43) | +5.4e−8 / +4.9e−16 | +2.2e−7 / +2.1e−14 | +1.3e−7 / +6.8e−14 | +9.1e−12 / +5.3e−14 |
| 17 (−67) | +5.6e−8 / −6.5e−15 | +2.4e−7 / +2.2e−14 | +1.5e−7 / +8.9e−14 | +3.2e−8 / +9.0e−14 |
| 41 (−163) | +6.1e−8 / −6.1e−15 | +2.8e−7 / +2.2e−14 | +1.6e−7 / +1.1e−13 | +3.6e−8 / +9.5e−14 |

(The positive `~1e−7` at J1 is the J1-basis truncation floor, as in the first receipt; J2 is at 1e−13 – 1e−15.) Generic grid (17 points: 1.25, 1.5, 1.75, 2.25, 2.5, 2.75, 3.25 ... 4.75, 5.25 ... 6):
clearly negative (< −1e−4 at both J; at a = 2.5 also < 100 × the most negative Heegner control, threshold −1e−4): a = 1: 5/17 (c = 1.25 ... 1.75, 2.25, 2.5); a = 1.5: 12/17 (every generic c ≤ 4.5; 4.75 and 5.25 – 6 still at the floor, `+2e−7 / +2e−14`); a = 2: 17/17; a = 2.5: 17/17, all below −0.1 (−4.7 at c = 5.25 ... −2.3e5 at c = 1.25). One intermediate value:
c = 2.75, a = 1: −3.6e−7 / −2.6e−6 (between the floor and the clear line; decides nothing). Sizes at c = 1.25, 1.5, 1.75 are enormous (−39 at a = 1 for c = 1.25, D = −4): the form has a "prime" 1.25 next to the minimum
value 1 (see Result 4). `λ_min` depends on J when negative, so the sizes are lower bounds, the signs are stable.

**C1 holds** (worst Heegner value at a ≤ 2: −2.95e−14); at a = 2.5 the Heegner values are `≥ −1.1e−8` (the first receipt's drift) against `≤ −4.7` at every generic point.
**C2 holds.** VERDICT (C1, C2): **POS**.

### What C1 actually tests (post-hoc reading of the same data plus `data_post/`)
At the registered a ≤ 2.5 the larger Heegner points are not yet discriminated from generic neighbours: generic c = 20.5 and 33.5 are also at the floor there (Result 3). The seven-point statement
becomes discriminating only at longer windows. Heegner control (both J, `data_post` for a ≥ 3.5) against the nearest generic neighbours:

| c_H | Heegner λ_min at the window shown | generic neighbour, same window |
|---|---|---|
| 1 | a = 1 ... 2.5: ≥ −3.3e−9 | c = 1.25, a = 1: −39 |
| 2 | a = 2: −1.1e−14 | c = 2.25, a = 1: −3.3e−2; band δ = 0.01 at a = 2: −1.2 |
| 3 | a = 2: +2.4e−15 | c = 3.25, a = 1.5: −1.27 |
| 5 | a = 2: +5.5e−14 | c = 5.25, a = 2: −1.76 |
| 11 | a = 2.5: +5.3e−14 | c = 12.5, a = 2.5: −0.70 |
| 17 | a = 3: +2.9e−14 (a = 4: −1.8e−9) | c = 17.64, a = 3: −0.62; 17.32, a = 4: −8.5 |
| 41 | a = 4.5: −2.4e−8 / −4.6e−8 (a = 5: −1.2e−5 / −1.9e−5, float drift) | c = 41.5, 41.8 at a = 4.5: −1.2, −3.2 |

So positivity sits at the floor at each Heegner c and is order-one negative at a generic c a distance 0.3–0.8 away, once the window is long enough for that c (c = 41 needs a ≥ 4.25, `x ≈ 120 c`). Float drift at the Heegner
points grows with a (−1e−7 at c = 1, a = 3; −2e−6 at c = 3, 5 at a = 4; −1e−5 at c = 17, a = 4.5; −2e−5 at c = 41, a = 5) but stays 5 – 6 orders below the generic negatives.

## Result 2 (registered tier B; plus post-hoc `tables_post.md`): the band around a Heegner point
Registered rule C4 (`δ*` at all of a = 2, 2.5, 3 on the registered ladder 0.005 ... 1.28, control ≥ −1e−6): **no (c_H, side) has a complete triple**, so C4 is **MIXED** (registered rule: needs ≥ 4 fits).
The ladder was too coarse at a = 3 for c_H ≤ 5 (`δ* ≤ 0.005` everywhere) and too short at a = 2, 2.5 for c_H ≥ 11 (`δ* > 1.28` at a = 2; 17 and 41 never resolved at a = 2, 2.5).
Registered tabulation (δ*, smallest negative offset): c_H = 2: 0.01 (a=2) → ≤0.005 (2.5, 3), both sides; c_H = 3: 0.02/0.04 → 0.01 → ≤0.005; c_H = 5: 0.08 → 0.02/0.04 → ≤0.005; c_H = 11: > 1.28 → 0.64/0.32 → ≤0.005/0.02;
c_H = 17: > 1.28 → 1.28/ > 1.28 → 0.32; c_H = 41: > 1.28 at all three a. The band always shrinks as a grows, on every (c_H, side) with two resolved values.

Post-hoc (not registered): a √2 ladder of δ (0.0005 ...) around c_H = 2, 3, 5, 11, and 0.005 ... 2.56 around 17, 41, at larger a (3.5, 4), with Heegner controls at each a:

| c_H, side | δ* at a = 2 | 2.5 | 3 | 3.5 | 4 |
|---|---|---|---|---|---|
| 3, + | 0.0226 | 0.0113 | 0.0040 | 0.0014 | - |
| 3, − | 0.0226 | 0.0113 | ≤ 0.0005 | ≤ 0.0005 | - |
| 5, + | 0.091 | 0.016 | ≤ 0.0005 | ≤ 0.0005 | - |
| 5, − | 0.064 | 0.032 | 0.0040 | ≤ 0.0005 | - |
| 2, ± | 0.008 / 0.011 | 0.002 / 0.004 | ≤ 0.0005 | ≤ 0.0005 | - |
| 11, + | > 0.72 | 0.72 | 0.0020 | 0.0007 | - |
| 11, − | > 0.72 | 0.36 | 0.0226 | 0.0080 | - |
| 17, + | - | - | 0.32 | 0.057 | 0.010 |
| 17, − | - | - | 0.32 | 0.16 | 0.113 |
| 41, + | - | - | > 2.56 | > 2.56 | 0.905 |
| 41, − | - | - | > 2.56 | 0.64 | 0.16 |

Reading (a reading of 11 – 18 numbers on a √2 grid, not a derivation): where δ* is resolved at consecutive a (Δa = 0.5, e^{−2a} law = slope −2, i.e. a factor 0.37), the pairwise slopes d log δ*/da have median **−2.08**
(n = 18; range −11.8 to −0.7). The cleanest column, c_H = 3, + side, gives `δ*·e^{2a} = 1.24, 1.68, 1.61, 1.55` at a = 2, 2.5, 3, 3.5 (constant to the grid resolution). The wild slopes (−11.8 at c_H = 11, + from a = 2.5 to 3;
−5.6 for 11, −) are the onset effect of Result 3: for large c_H the band is first wide (the window has barely reached the onset, `δ*` of order 1) and then collapses, after which the slope returns to −2.08
(11, + and − from a = 3 to 3.5). At c_H = 2, 3 (−), 5 (+) the band falls below the 0.0005 ladder end at a = 3 (the e^{−2a} prediction from a = 2.5 would be about 0.0015, 0.004, 0.006): these censored entries are *steeper* than e^{−2a} (slope bounds −2.8 for 2, +; −4.2 for 2, −; −6.2 for 3, −; −6.9 for 5, +; and −4.2 for 5, − between a = 3 and 3.5), so the resolved median −2.08 is biased to the slow side. The data support "the band shrinks at least as fast as e^{−2a}", exactly e^{−2a} only at c_H = 3 (+) and 11 (a ≥ 3). It could also be partly the choice of the −1e−4 threshold (λ_min(δ) rises steeply with δ).
This reproduces the shrinking band of the first receipt (there in the angle t, `δ·e^{2a} ≈ 4–5`) in the other direction of the same lattice family.

## Result 3 (registered tier O + post-hoc): the onset conjecture
Conjecture (P1): generic negativity switches on only once `e^{2a}` exceeds roughly c. **C3: POS.** Zero violations (a run with λ_min < −1e−4 at both J and `e^{2a} < c`) among the 480 generic runs of tiers S, B, O, and none among
the 902 post-hoc generic runs. Onsets resolved strictly inside the scanned range for 6 of 7 tier-O points (c = 1.5 is already negative at a = 0.75, `x = 4.5 = 3c`). First persistent clearly-negative a, with the bracket of `x/c`:

| c | last non-negative (x) | first negative (x) | `x*/c` bracket |
|---|---|---|---|
| 1.5 | none scanned | 0.75 (4.5) | < 3 |
| 2.5 | 0.75 (4.5) | 1.0 (7.4) | 1.8 – 3.0 |
| 4.5 | 1.25 (12.2) | 1.5 (20.1) | 2.7 – 4.5 |
| 7.5 | 2.0 (54.6) | 2.25 (90.0) | 7.3 – 12.0 |
| 12.5 | 2.25 (90.0) | 2.5 (148.4) | 7.2 – 11.9 |
| 20.5 | 2.5 (148.4) | 2.75 (245.2) | 7.2 – 12.0 |
| 25.2, 25.5, 25.8 (post-hoc) | 2.75 (245.2) | 3.0 (403.4) | 9.5 – 16 |
| 33.2, 33.5 (33.8) | 3.0 (403.4) | 3.25 (665.1) (33.8: 3.0) | 12 – 20 |
| 50.5 | 3.25 (665.1) | 3.5 (1096.6) | 13 – 22 |
| 60.5 | 3.75 (1808) | 4.0 (2981) | 30 – 49 |
| 41.5, 41.8 (within 0.8 of the Heegner 41) | 4.0 (2981) | 4.25 (4915) | 72 – 118 |
| 41.2 | none up to 4.5 (8103) | - | > 197 |

The necessary condition `x > c` is met everywhere, but the threshold is not "roughly c": `x*/c` is about 3 for c ≈ 2 – 4, about 7 – 12 for c = 7.5 – 20.5, 12 – 22 for c = 25 – 50, 30 – 49 at c = 60, and > 70 next to the Heegner point 41
(these are inside the post-hoc band of Result 2, δ* = 0.9 at a = 4). For the registered outcome criterion "varies by more than a factor 10" the ratio over the six resolved tier-O points is 6.7, so the registered scaling statement stands as formulated;
`x*/c` increases slowly with c (post-hoc, unexplained: `x*` grows faster than c and slower than c²; `x*/c²` runs from about 1 at c = 7.5 to 0.3 – 0.4 at c = 34 – 50). The question P1 posed ("arithmetic, or merely the number of lattice values below x?"): not the number alone.
At the onset the number of distinct lattice values `nV` below x is 3→4 (c = 2.5), 6→10 (4.5), 20→31 (7.5), 24→38 (12.5), 31→48 (20.5), 64→101 (33.5), so the same `nV` gives a negative form at c = 7.5 (`nV = 31`) and a positive one at c = 20.5 (`nV = 31`):
the form is not counting values. Whether it is detecting arithmetic cannot be separated from "has enough of the y = ±1, ±2, ±3 shells" by this data; the Heegner points stay at the floor through windows (a = 4.5, x = 8103) 100 – 200 c past the generic onset.

## Result 4 (post-hoc): near c = 1⁺ the negativity is a real zero far to the right
For c = 1 + δ the six value-1 vectors of the hexagonal lattice split into 2 of value 1 and 4 of value 1 + δ, so `Z/2 = 1 + 2(1+δ)^{−s} + O(2^{−s})` and the Dirichlet-series log-derivative has coefficients ~ 2^k with k up to `2a/log(1+δ)`.
This function has zeros at `Re s = σ = ln 2 / ln(1+δ)`, far right of the line, each contributing `|ĝ|² ~ e^{2a(σ−½)}` to the form. `tables_c1_exponent.md` compares `log₁₀|λ_min(J2)|` with `2a(σ−½)/ln 10` at δ = 0.01 ... 0.32,
a = 2, 2.5, 3: the observed exponent is lower by 2.4, 1.9, 1.5, 1.3, 0.8, 0.0 (δ = 0.01 ... 0.32) with the a-dependence exact (30.0 per 0.5 in a at δ = 0.01). That is why the registered δ = 0.005 – 0.04 entries at c_H = 1 are 10^28 – 10^297 (and
`c = 1.005`, a = 3 overflows float64): the sign is a real Epstein zero off the critical line (an unproved heuristic identification of the zero, checked in the exponent only), not a rounding artifact, but the magnitudes are not meaningful and these points are
censored in Result 2. The same mechanism with a "prime" near the minimum explains the large negatives at c = 1.25, 1.5, 1.75 (D = −4, −5, −6).

## Reading
* Registered result: the second half of the jitterbug repeats the first. Positivity is at the float floor at the Heegner points (all seven, `|λ_min| ≤ 5e−8` at every window tested for 41 up to a = 4.5, ≤ 1e−5 for the others)
  and order-one negative at generic c, with a positive band shrinking, after onset, at least as fast as `e^{−2a}`. Together with `jitterbug` (the unit arc, D = −4 and −3) the whole boundary i → ρ → i∞ of the fundamental domain now has the same picture: positivity only at the class-number-one points, which are the points with an Euler product.
* The onset conjecture's lower bound holds (never before `x = c`) but the real onset is `x*/c` of order 3 – 100, growing with c: the form does not see the difference between an arithmetic and a generic lattice until the y ≥ 2 shells enter the window with enough weight.
* This is the Davenport–Heilbronn mechanism again (a negative `W` is an off-line zero of `Λ_c`); nothing locates it, and it gives no inequality on Weil positivity for ζ (the intake's §5.4 stands): it locates the measure-zero set where positivity holds.
  A positive `W` at the Heegner points is a *consequence of GRH* for `ζ·L(χ_D)` (D = −3 ... −163), measured, not proved.
* Not done: a > 3 for the registered tiers; c_H = 1, + side beyond δ = 0.005 (float overflow; the heuristic of Result 4 says the band is of order e^{−2a(σ−½)} wide there, not measured); the 8 intermediate Heegner points beyond 41 (none exist); locating the zeros directly.

## Suggested LIVE_PROOF §8 line (do not edit LIVE_PROOF.md)
**The jitterbug's second half: Heegner floors, generic negatives (2026-11-03, receipt `jitterbug_heegner`, POS; Proposal P1).** Along the vertical edge `x² + xy + c·y²` (D = 1 − 4c) the Epstein window form is at the float floor at all seven
Heegner c = 1, 2, 3, 5, 11, 17, 41 (`|λ_min| ≤ 1e−7` at a ≤ 2.5; c = 41 still ≤ 5e−8 at a = 4.5) and order-one negative at 17/17 generic c ∈ [1, 6] from a = 2; negativity never starts before `e^{2a} > c` but only at `x ≈ 3c` (c ≈ 2) ... `≈ 12c` (c ≈ 7 – 20) ... `> 70c` near c = 41, and the positive band around a Heegner point shrinks at least as fast as `e^{−2a}` after onset (c = 3: `δ·e^{2a} ≈ 1.6`; several bands collapse faster); near c = 1⁺ the negativity is the Epstein zero at `Re s = ln 2/ln(1+δ)`. With `jitterbug`, positivity on the whole boundary of the fundamental domain sits only at the class-number-one points; no inequality for ζ.
