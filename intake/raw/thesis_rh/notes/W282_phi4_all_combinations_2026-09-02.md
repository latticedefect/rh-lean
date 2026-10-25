# W282 — all seven {A,B,C} combinations + the partner diagnostic, 44-prime tower

Instrument: `sage/282_phi4_all_combinations_partner.sage` (run via `sage -python`, single
process, 4.0 s wall). Receipts: `sage/_out/282_phi4_all_combinations_partner.jsonl` (48 rows,
one per (form, L)), `sage/_out/282_phi4_all_combinations_partner.json` (full tables + prediction
verdicts), `sage/_out/282_phi4_all_combinations_partner.stdout.txt`. Registered in `proof.md`
2026-09-02ss. Data source: the 132 cells of `sage/_out/278b_phi4_combinations_extended_tower.jsonl`
(44 primes × L ∈ {4,5,6}), loaded verbatim — no Brandt/Hecke data recomputed. Window analytics
(arch(L), M0(L), comb(L), W(L)) recomputed with the exact code of
`sage/278_phi4_scalar_sector_witness.sage`'s `win{}` loop, ported to pure Python/mpmath (no
Sage-only `factor()`/`sigma()`, since this script runs under `sage -python`; a trial-division
prime-power test replaces `len(factor(n))==1`) — and cross-checked against the loaded cells'
own `W` field: **exact match, diff = 0.00e+00 at all three L**.

## What this run established positively (stated first, per the project convention)

1. **BC (= 278b's F1 = Q_J + (3/4)Q_E + 2G) is the only one of the 16 forms tested that is
   nonneg on 44/44 primes at EVERY L ∈ {4,5,6} simultaneously.** BC_g512 (γ dialed to 5/12)
   comes close: 43/44, 44/44, 44/44. Every single-term form (B alone, C alone, B_b512, C_g512)
   reaches ≥ 33/44 at every L but none reaches 44/44 at all three L on its own — the combination
   is doing real, additional work beyond either term alone. This reproduces `sage/_out/
   278b_*.json`'s `summary.F1` exactly (corr 0.6453494507640793 / 0.7031839440535201 /
   0.6708243041021731 at L=4/5/6, nonneg 44/44/44 — this script's `BC` row matches to every
   printed digit), which is the validation that the 16-form machinery reproduces 278b's F1/F2/F3
   bit-for-bit before trusting the 13 new forms.

2. **The A-term is a p-independent additive constant at fixed L**, since `arch(L)` carries no
   p-dependence (it is a pure window/archimedean quantity, computed once per L, not per prime).
   Consequence, visible directly in the table below: for every pair (X, AX) — (raw,A), (B,AB),
   (C,AC), (BC,ABC), (B_b512,AB_b512), (BC_b512,ABC_b512), (C_g512,AC_g512), (BC_g512,ABC_g512)
   — `corr_p_resid_all`, `corr_p_resid_golden`, `b_fit`, and `R2_fit` are IDENTICAL to full
   printed precision (e.g. raw and A both read corr = +0.5390 at L=4; BC and ABC both read
   corr = +0.6453494507640793 at L=4). Adding A shifts `n_nonneg`, `mean_resid`, and `a_fit`
   (all downward, by exactly κ_A·arch(L) = −7.0152 / −11.1899 / −17.3403 at L=4/5/6) but changes
   none of the p-trend diagnostics. This is a structural fact about the construction, not a
   property discovered by search: **the correlation and slope criteria (P-282-b, P-282-c, and
   the falsifier's "correlation" clause) cannot distinguish any A-containing form from its
   A-free counterpart** — a "correlation improvement" credited to an A-form is mechanically
   inherited from the B/C part of that same form.

3. **C flattens the p-trend more than raw Q_J or B at L=4** (corr 0.3540 vs raw's 0.5390 and
   B's 0.6573) and is the single term with the lowest corr of any of the 16 forms at L=4. At
   L=5/6 this flattening narrows (C: 0.5290/0.4639 vs raw: 0.5415/0.5191) — consistent with
   2026-09-02rr's finding that C's L=4 flattening (measured there on 9 primes, corr 0.042) was
   a small-p artifact that rose on the extended 44-prime tower (to 0.354 here, matching rr's
   reported 0.354 for "pure Candidate C alone" at L=4 exactly) — but C still reads as the
   lowest-corr single term in this run at every L.

4. **window analytics, exact values (pieces of W, as requested):**

| L | M0(L) | arch(L) | pole(L) = 2M0² | comb(L) | W(L) |
|---|---|---|---|---|---|
| 4 | 5.626860407847019 | −18.707102776950492 | 63.323115634306 | 22.224191308506875 | 0.167630704828404 |
| 5 | 8.550204481039788 | −29.83983761338564 | 146.211992534796 | 58.02331402725506 | 0.325527667289990 |
| 6 | 13.017874927409903 | −46.240769113396944 | 338.930134929418 | 146.07483202834914 | 0.539702081279529 |

## The 16 forms

Coefficients (registered, field content (n_A,n_F,n_s1,n_s0)=(12,48,0,36)): κ_A = 3/8 = 0.375,
β = 3/4 = 0.75, γ = 2.0, the 5/12 dial = 0.41666...

- **raw** = Q_J
- **A** = Q_J + κ_A·arch(L)
- **B** = Q_J + β·Q_E
- **C** = Q_J + γ·G
- **AB** = Q_J + κ_A·arch(L) + β·Q_E
- **AC** = Q_J + κ_A·arch(L) + γ·G
- **BC** = Q_J + β·Q_E + γ·G  (= 278b's F1)
- **ABC** = Q_J + κ_A·arch(L) + β·Q_E + γ·G
- **B_b512** = Q_J + β·(5/12)·Q_E
- **AB_b512** = Q_J + κ_A·arch(L) + β·(5/12)·Q_E
- **BC_b512** = Q_J + β·(5/12)·Q_E + γ·G  (= 278b's F2)
- **ABC_b512** = Q_J + κ_A·arch(L) + β·(5/12)·Q_E + γ·G
- **C_g512** = Q_J + γ·(5/12)·G
- **AC_g512** = Q_J + κ_A·arch(L) + γ·(5/12)·G
- **BC_g512** = Q_J + β·Q_E + γ·(5/12)·G  (= 278b's F3, there labeled "BC_g56")
- **ABC_g512** = Q_J + κ_A·arch(L) + β·Q_E + γ·(5/12)·G

## Full per-form, per-L table (44 primes, "golden" = the 27 golden-census primes present in
## the 44; `a`,`b`,`R2` from the least-squares fit (form−W)(p) = a(L) + b(L)·log p over all 44
## primes; `a/(-arch)` and `b/(-1/π)` are the partner-diagnostic ratios)

| form | L | nonneg (all) | nonneg (golden) | corr all | corr golden | mean\|resid\|/W | mean resid | a(L) | b(L) | R2 | a/(-arch) | b/(-1/π) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| raw | 4 | 30/44 | 17/27 | +0.5390 | +0.6618 | 2.4480 | -0.0872 | -2.3060 | +0.3373 | 0.4749 | -0.1233 | -1.0596 |
| raw | 5 | 37/44 | 23/27 | +0.5415 | +0.6075 | 2.3472 | +0.1741 | -3.3959 | +0.5427 | 0.4520 | -0.1138 | -1.7048 |
| raw | 6 | 33/44 | 19/27 | +0.5191 | +0.5831 | 2.9289 | -0.5343 | -8.5282 | +1.2151 | 0.3744 | -0.1844 | -3.8175 |
| A | 4 | 0/44 | 0/27 | +0.5390 | +0.6618 | 42.3694 | -7.1024 | -9.3212 | +0.3373 | 0.4749 | -0.4983 | -1.0596 |
| A | 5 | 0/44 | 0/27 | +0.5415 | +0.6075 | 33.8399 | -11.0158 | -14.5858 | +0.5427 | 0.4520 | -0.4888 | -1.7048 |
| A | 6 | 0/44 | 0/27 | +0.5191 | +0.5831 | 33.1194 | -17.8746 | -25.8685 | +1.2151 | 0.3744 | -0.5594 | -3.8175 |
| B | 4 | 43/44 | 26/27 | +0.6573 | +0.6982 | 15.5223 | +2.5654 | -1.4184 | +0.6056 | 0.7389 | -0.0758 | -1.9024 |
| B | 5 | 42/44 | 25/27 | +0.6721 | +0.6912 | 14.2896 | +4.5774 | -3.6578 | +1.2518 | 0.7472 | -0.1226 | -3.9327 |
| B | 6 | 42/44 | 25/27 | +0.6836 | +0.6979 | 15.8278 | +8.4641 | -9.3565 | +2.7089 | 0.7420 | -0.2023 | -8.5102 |
| C | 4 | 36/44 | 22/27 | +0.3540 | +0.3123 | 2.4771 | +0.1384 | -0.7806 | +0.1397 | 0.1139 | -0.0417 | -0.4389 |
| C | 5 | 37/44 | 23/27 | +0.5290 | +0.5232 | 2.4421 | +0.3909 | -2.1988 | +0.3937 | 0.3450 | -0.0737 | -1.2367 |
| C | 6 | 37/44 | 22/27 | +0.4639 | +0.4732 | 2.6706 | +0.1639 | -5.5572 | +0.8696 | 0.2852 | -0.1202 | -2.7321 |
| AB | 4 | 0/44 | 0/27 | +0.6573 | +0.6982 | 26.5453 | -4.4498 | -8.4336 | +0.6056 | 0.7389 | -0.4508 | -1.9024 |
| AB | 5 | 0/44 | 0/27 | +0.6721 | +0.6912 | 20.3134 | -6.6126 | -14.8477 | +1.2518 | 0.7472 | -0.4976 | -3.9327 |
| AB | 6 | 0/44 | 0/27 | +0.6836 | +0.6979 | 16.4465 | -8.8762 | -26.6968 | +2.7089 | 0.7420 | -0.5773 | -8.5102 |
| AC | 4 | 0/44 | 0/27 | +0.3540 | +0.3123 | 41.0232 | -6.8768 | -7.7958 | +0.1397 | 0.1139 | -0.4167 | -0.4389 |
| AC | 5 | 0/44 | 0/27 | +0.5290 | +0.5232 | 33.1740 | -10.7990 | -13.3887 | +0.3937 | 0.3450 | -0.4487 | -1.2367 |
| AC | 6 | 0/44 | 0/27 | +0.4639 | +0.4732 | 31.8257 | -17.1764 | -22.8975 | +0.8696 | 0.2852 | -0.4952 | -2.7321 |
| BC | 4 | 44/44 | 27/27 | +0.6453 | +0.6122 | 16.6498 | +2.7910 | +0.1070 | +0.4080 | 0.5797 | +0.0057 | -1.2818 |
| BC | 5 | 44/44 | 27/27 | +0.7032 | +0.7026 | 14.7272 | +4.7941 | -2.4607 | +1.1028 | 0.7580 | -0.0825 | -3.4645 |
| BC | 6 | 44/44 | 27/27 | +0.6708 | +0.6553 | 16.9766 | +9.1623 | -6.3855 | +2.3634 | 0.7156 | -0.1381 | -7.4248 |
| ABC | 4 | 0/44 | 0/27 | +0.6453 | +0.6122 | 25.1992 | -4.2242 | -6.9082 | +0.4080 | 0.5797 | -0.3693 | -1.2818 |
| ABC | 5 | 0/44 | 0/27 | +0.7032 | +0.7026 | 19.6475 | -6.3958 | -13.6506 | +1.1028 | 0.7580 | -0.4575 | -3.4645 |
| ABC | 6 | 0/44 | 0/27 | +0.6708 | +0.6553 | 15.1528 | -8.1780 | -23.7258 | +2.3634 | 0.7156 | -0.5131 | -7.4248 |
| B_b512 | 4 | 41/44 | 25/27 | +0.6123 | +0.6915 | 6.8073 | +1.0180 | -1.9362 | +0.4491 | 0.6286 | -0.1035 | -1.4108 |
| B_b512 | 5 | 40/44 | 24/27 | +0.6308 | +0.6692 | 6.9262 | +2.0088 | -3.5050 | +0.8381 | 0.6408 | -0.1175 | -2.6331 |
| B_b512 | 6 | 38/44 | 22/27 | +0.6268 | +0.6632 | 7.5353 | +3.2150 | -8.8734 | +1.8375 | 0.5919 | -0.1919 | -5.7728 |
| AB_b512 | 4 | 0/44 | 0/27 | +0.6123 | +0.6915 | 35.7760 | -5.9972 | -8.9513 | +0.4491 | 0.6286 | -0.4785 | -1.4108 |
| AB_b512 | 5 | 0/44 | 0/27 | +0.6308 | +0.6692 | 28.2039 | -9.1811 | -14.6949 | +0.8381 | 0.6408 | -0.4925 | -2.6331 |
| AB_b512 | 6 | 0/44 | 0/27 | +0.6268 | +0.6632 | 26.1724 | -14.1253 | -26.2136 | +1.8375 | 0.5919 | -0.5669 | -5.7728 |
| BC_b512 | 4 | 42/44 | 26/27 | +0.5213 | +0.4723 | 7.7033 | +1.2437 | -0.4108 | +0.2515 | 0.3262 | -0.0220 | -0.7901 |
| BC_b512 | 5 | 42/44 | 26/27 | +0.6574 | +0.6592 | 7.1104 | +2.2256 | -2.3079 | +0.6891 | 0.6145 | -0.0773 | -2.1650 |
| BC_b512 | 6 | 41/44 | 25/27 | +0.6046 | +0.6007 | 8.0820 | +3.9132 | -5.9023 | +1.4920 | 0.5452 | -0.1276 | -4.6874 |
| ABC_b512 | 4 | 0/44 | 0/27 | +0.5213 | +0.4723 | 34.4299 | -5.7715 | -7.4259 | +0.2515 | 0.3262 | -0.3970 | -0.7901 |
| ABC_b512 | 5 | 0/44 | 0/27 | +0.6574 | +0.6592 | 27.5379 | -8.9644 | -13.4978 | +0.6891 | 0.6145 | -0.4523 | -2.1650 |
| ABC_b512 | 6 | 0/44 | 0/27 | +0.6046 | +0.6007 | 24.8787 | -13.4271 | -23.2426 | +1.4920 | 0.5452 | -0.5026 | -4.6874 |
| C_g512 | 4 | 34/44 | 20/27 | +0.5024 | +0.5688 | 2.1520 | +0.0068 | -1.6704 | +0.2549 | 0.3551 | -0.0893 | -0.8009 |
| C_g512 | 5 | 37/44 | 23/27 | +0.5471 | +0.5883 | 2.3599 | +0.2644 | -2.8971 | +0.4806 | 0.4263 | -0.0971 | -1.5098 |
| C_g512 | 6 | 33/44 | 19/27 | +0.5177 | +0.5643 | 2.6844 | -0.2434 | -7.2903 | +1.0712 | 0.3664 | -0.1577 | -3.3652 |
| AC_g512 | 4 | 0/44 | 0/27 | +0.5024 | +0.5688 | 41.8085 | -7.0084 | -8.6856 | +0.2549 | 0.3551 | -0.4643 | -0.8009 |
| AC_g512 | 5 | 0/44 | 0/27 | +0.5471 | +0.5883 | 33.5624 | -10.9255 | -14.0870 | +0.4806 | 0.4263 | -0.4721 | -1.5098 |
| AC_g512 | 6 | 0/44 | 0/27 | +0.5177 | +0.5643 | 32.5804 | -17.5837 | -24.6306 | +1.0712 | 0.3664 | -0.5327 | -3.3652 |
| BC_g512 | 4 | 43/44 | 26/27 | +0.6710 | +0.6864 | 15.9519 | +2.6594 | -0.7829 | +0.5232 | 0.7184 | -0.0418 | -1.6438 |
| BC_g512 | 5 | 44/44 | 27/27 | +0.6872 | +0.6977 | 14.3834 | +4.6677 | -3.1590 | +1.1897 | 0.7584 | -0.1059 | -3.7376 |
| BC_g512 | 6 | 44/44 | 27/27 | +0.6880 | +0.6912 | 16.2415 | +8.7550 | -8.1186 | +2.5649 | 0.7521 | -0.1756 | -8.0579 |
| ABC_g512 | 4 | 0/44 | 0/27 | +0.6710 | +0.6864 | 25.9844 | -4.3558 | -7.7980 | +0.5232 | 0.7184 | -0.4168 | -1.6438 |
| ABC_g512 | 5 | 0/44 | 0/27 | +0.6872 | +0.6977 | 20.0360 | -6.5223 | -14.3489 | +1.1897 | 0.7584 | -0.4809 | -3.7376 |
| ABC_g512 | 6 | 0/44 | 0/27 | +0.6880 | +0.6912 | 15.9075 | -8.5853 | -25.4589 | +2.5649 | 0.7521 | -0.5506 | -8.0579 |

(`-1/π` = -0.3183098861837907, the reference value for `b/(-1/π)`.)

Cross-check against 278b (Theorem-grade equality, not a coincidence — same 132 cells, same
arithmetic): BC row = `278b`'s `summary.F1`, BC_b512 row = `summary.F2`, BC_g512 row =
`summary.F3`, to every printed digit (verified numerically: max diff 0.0 on corr, nonneg,
mean|resid|/W across all 9 matched (form,L) cells).

## Prediction verdicts (registered 2026-09-02ss, no threshold adjustment)

**P-282-a: "some combination containing A is nonneg ≥ 40/44 at every L."**
Verdict: **FAIL**. Every one of the 8 forms containing A (A, AB, AC, ABC, AB_b512, AC_g512,
ABC_b512, ABC_g512) reads 0/44 nonneg at all three L. Numbers: κ_A·arch(L) = −7.0152 (L=4),
−11.1899 (L=5), −17.3403 (L=6) — a p-independent downward shift larger in magnitude than the
typical range of Q_J/B/C-corrected values at these L (compare raw's own mean|resid|/W ≈ 2.3–2.9
against A's 33–42), so the shift takes every cell negative. This reproduces, on the full
44-prime/3-L grid, the same sign fact 2026-09-02mm reported on the original 13-prime/2-L run
(there: "0/13 nonneg on the whole tower").

**P-282-b: "for F1 (=BC) the slope b is within 30% of a constant multiple of −1/π across L."**
Verdict: **FAIL**. b(L)/(−1/π) for BC = −1.2818 (L=4), −3.4645 (L=5), −7.4248 (L=6); mean
−4.0570, max deviation from the mean = 83.01% (threshold 30%). The ratio is not close to
constant — it grows by a factor of ≈ 2.1–2.7 per unit of L. This growth is not special to BC:
raw Q_J's own b/(−1/π) is −1.0596/−1.7048/−3.8175 at the same L's, a comparable factor-of-2-ish
growth per L step. Every one of the 16 forms shows the same qualitative b(L)-grows-with-L
pattern (see table); none is flat.

**P-282-c: "adding the A-term lowers corr(p, Q−W) below 0.3 at some L."**
Verdict: **FAIL**. No A-containing form reaches |corr| < 0.3 at any L; the closest is AC at
L=4 (corr = 0.3540). Per finding (2) above, this number is identical to C's own corr at L=4
(0.3540) — the A-term contributes exactly 0 to this criterion by construction, so this FAIL
is inherited entirely from C's own p-trend, not from any effect of A.

**Falsifier: "no combination containing A improves either the nonneg count or the correlation
over F1 at any L."**
Verdict: **does NOT fire** (literal reading) — 19 of the 24 (A-form, L) cells register a
strictly lower |corr| than BC (=F1) at the same L (e.g. A at L=4: corr 0.5390 < BC's 0.6453).
None improves the nonneg count (all read 0 vs BC's 44). Read together with finding (2): every
one of those 19 "improvements" is numerically identical to the corr of the corresponding
A-free form (A↔raw, AB↔B, AC↔C, ABC↔BC, etc.) — the correlation criterion is invariant under
adding a p-independent constant, so it cannot register any contribution from A itself. The
falsifier's literal wording does not distinguish this; the honest reading is that the
non-firing is not evidence that A improves the tower's p-trend — it is evidence that A never
touches the p-trend at all (that is what "adding a constant" means, arithmetically), while
several of A's own B/C partners (B, BC, BC_g512) do have lower nonneg-cost trends than raw.

## Tiers

- **Computation-grade**: every number in the table above (arithmetic on loaded, already-verified
  Q_J/Q_E/G/W cells + a recomputed arch(L)/M0(L)/comb(L) cross-checked to 0.00e+00 against the
  loaded W); the four prediction verdicts as literally registered; the BC/BC_b512/BC_g512
  cross-check against 278b's own summary (exact digit match).
- **Theorem-grade** (elementary, in the arithmetic itself, not asserted from a fit): corr(p, X+c)
  = corr(p, X) for any p-independent constant c — the reason A never appears in `corr_p_resid`,
  `b_fit`, or `R2_fit` for any A-containing form. This is why every A/A-free pair in the table
  is byte-identical on those three columns.
- **Identification-grade**: reading "C flattens the p-trend more than raw or B" as a real
  (if partial) structural fact of the golden-pair CPT re-sign construction, since it is a
  comparison across finitely many hand-picked forms on one finite tower, not a proved bound.

## Provenance / files read in full before writing this script

`sage/278_phi4_scalar_sector_witness.sage` (window analytics + candidate A/B/C definitions),
`sage/278b_phi4_combinations_extended_tower.sage` (the 44-prime/132-cell run + F1/F2/F3
definitions, used verbatim as this script's data source and as the exact-match cross-check),
`sage/_out/278b_phi4_combinations_extended_tower.jsonl` and `.json` (the 132 cells + F1/F2/F3/
F4 summary), `sage/277_witness_archimedean_sector.sage` and `_out/277_witness_archimedean_
sector.json` (W1's level channel δ_p^± → −(log p)/π, the `-1/π` reference for `b/(-1/π)`),
`proof.md` entries 2026-09-02ff, 2026-09-02mm (+ erratum + amendment), 2026-09-02rr (+
addendum), 2026-09-02ss (this instrument's registration).
