VERDICT: A POS (as registered: the golden Weil element is totally positive at every level, g and X ≤ 100; it comes within 5e−4 – 0.05 of the cone boundary at the untwisted levels 23, 67, 199; at the twisted levels 107, 167, 191 the forced central zero is a fixed offset, min(W₊, W₋)/ĝ(0) ∈ [1.000, 1.087] for X ≥ 16, and W − ĝ(0) falls to 4e−4 – 1.3e−3). B MIXED (between the registered thresholds: X_ℤ[φ]/X_box = 1.015 – 1.070 at the golden conductors, up to 1.175 at N = 10⁴; not ≥ 1.5 anywhere, not < 1.1 everywhere; ℤ[φ] gains more than ℤ[√2] (≤ 1.015) and ℤ[√3] (≤ 1.058), less than ℤ (up to 1.90); the registered ordering prediction ℤ > ℤ[√3] > ℤ[√2] > ℤ[φ] failed). C POS by the registered rule (every totally positive w_d is a sum of 3 squares in ℤ[φ]; 38 – 43 % of the control elements are not sums of squares in ℤ[√2], ℤ[√3]; the C3 clause holds only at 107 and 167, through the forced central zero: there w ≈ ĝ(0)·1² within 1 %).

Proposal: `proposal.md` (11:43 EDT, commit 67e65d6, before any computation; addendum §C on Tom's "put in 2 please", same commit,
before any computation). Levels 23, 67, 107, 167, 191, 199; g = h * h̃, h ∈ {fejer, rcos, bump} (brandt_sos `TestFn`);
X = e^{2a} ∈ [1.2, 100] (120-point log scan + the brandt_sos GRID). Every number is in `data/partA.json`, `checksA.json`,
`partB.json`, `partC.json` and `tables.md`.

## Checks (all pass)
- Brandt matrices to n = 100 at the six levels (`bs_brandt.py`, unchanged): nonnegative integers, row sums σ₁(n), d-reversible,
  recursion = direct, primitive counts ≥ 0, charpoly B(ℓ) = (x − ℓ − 1)·charpoly(T_ℓ | S₂(Γ₀(p))) for ℓ ≤ 47.
- V = ker(B₂² + B₂ − I) is 2-dimensional (null singular values ≤ 7.7e−16; next 0.0071 … 12.1), Hecke-invariant (≤ 1e−13).
  T_ℓ|_V = a_ℓ I + b_ℓ T₂|_V with integer (a_ℓ, b_ℓ) for every prime ℓ ≤ 97, ℓ ≠ p (deviation ≤ 1.1e−14); the 89 pairs for ℓ ≤ 47
  equal phi_spiral's table (0 mismatches); {a + b t₊, a + b t₋} = the two embeddings of a_ℓ of Sage's golden newform exactly.
- P(g)|_V ∈ span{I, T₂|_V}: residual ≤ 3.4e−14 relative over all levels, g and X. p_ℓ(λ) = log ℓ Σ_k g(k log ℓ) ℓ^{−k/2} 2T_k(λ/2√ℓ)
  equals the eigenvalue of M(ℓ, k) on V to ≤ 4.4e−16.
- PARI `lfunmf` zeros (T = 120) vs W_±, rcos, X = 8, 20, 50: relative error ≤ 8.9e−5 at 23 (zero sums 2.6e−4 … 0.33; the
  truncation dominates) and ≤ 5.2e−7 at 107; PARI finds exactly one zero at s = ½ for each conjugate at 107, none at 23.
  ℓ = p (only 23, 67 have p ≤ 100) is included with a_p = ε = +1 (Sage newform a_p = 1 at both).

## (A) The light cone — POS as registered
𝒲(g)|_V = α·I + β·T₂, W_± = α + β t_±, t₊ = 1/φ, t₋ = −φ; w = (α − β) + βφ ∈ ℝ ⊗ ℚ(√5); N(w) = W₊W₋ = α² − αβ − β²
(= x² + xy − y² with (x, y) = (α, −β)); Tr(w) = 2α − β.
- N(w) > 0 and Tr(w) > 0 at every level, every g, every X of the scan (0 exceptions in 2376 points).
- Untwisted (ε = +1): min over X of min(W₊, W₋): 23: 1.4e−3 / 8.0e−5 / 3.8e−3 (fejer / rcos / bump), 67: 9.2e−3 / 1.3e−4 / 3.5e−2,
  199: 2.3e−2 / 6.9e−2 / 2.4e−2. δ = min W/A < 0.05 at 67 (rcos 5.3e−4 at X = 59.4, fejer 0.047 at 32.8) and 199 (fejer 0.021,
  bump 0.021 at X = 100; rcos 0.057); at 23, A(g; 23) < 0 for X ≳ 6.4 – 8.0 (log(23/4π²) = −0.54), so δ is not defined there;
  min W / (Tr/2) reaches 0.048 (rcos, X = 12). The embedding nearest the boundary changes with X at 23 (W₊ and W₋ both occur);
  at 67 and 199 it is W₊ (a₂ = 1/φ). ρ = W₊/W₋ ranges over [0.025, 20.6] (23), [2.2e−4, 1] (67), [0.077, 1] (199).
- Twisted (ε = −1): min W = 1.61 – 1.98, δ ≥ 0.947 at every X; the minimum is always W₊. min W/ĝ(0) over all X: 1.0002 (107),
  1.0001 (167), 1.0005 (191); over X ≥ 16: [1.000, 1.087]. So W_± = ĝ(0) + W′_±, the forced central zero is the fixed offset
  (registered threshold [1, 1.5]: met at every twisted level and g), and the remainder W′ = W − ĝ(0) falls to 5.0e−4 (107),
  4.3e−4 (167), 1.3e−3 (191) — as close to zero as the untwisted W. ρ ∈ [0.71, 1.02] there (both embeddings carry the same ĝ(0)).
- Registered prediction "approach at untwisted, not at twisted": held, with the reading above (the twisted elements are held off
  the boundary by ĝ(0) only; W′ approaches it).

## (B) Integrality as arithmetic input — MIXED (between thresholds)
Bounds uniform over every form of conductor N under Deligne (box) and over every form with all a_ℓ ∈ R (lattice);
ℓ = N (prime, ≤ X) enters as max over a_N = ±1 in both. First support where the bound is negative (bisection to 0.1 %):
- X_box = X_D (brandt_sos's Deligne comparator) in every case: for g ≥ 0, p_ℓ is maximised at λ = 2√ℓ (T_k(1) = 1 for all k).
- ℤ[φ]: X_ℤ[φ]/X_box = 1.015 – 1.070 at N = 23 … 199 (e.g. rcos N = 167: 10.51 → 11.19; fejer 199: 8.60 → 9.14),
  1.10 – 1.12 at N = 10³, 1.155 / 1.175 / 1.158 at N = 10⁴ (fejer / rcos / bump; rcos 44.56 → 52.37); at N = 10⁶ the box stops at
  87.96 (fejer) / 95.35 (bump) and the ℤ[φ] bound is still ≥ 0 at 100 (ratio > 1.137 / > 1.049); at N = 10⁹ nothing stops by 100.
- Controls: ℤ[√2] 1.000 – 1.004 at the golden conductors, ≤ 1.015 at 10⁴; ℤ[√3] 1.006 – 1.023, ≤ 1.058; ℤ 1.064 – 1.321,
  1.77 / 1.90 / 1.80 at 10⁴ (fejer 29.13 → 51.52, rcos 44.56 → 84.70, bump 30.78 → 55.50). Order of gain: ℤ > ℤ[φ] > ℤ[√3] > ℤ[√2].
- Which ℓ carry the gain: ℓ = 2 and 3 (rcos, N = 10⁴, at X = 44: ℤ[φ] 0.348 at ℓ = 2, 0.125 at ℓ = 3, 0.005 at ℓ = 7, 0 at
  ℓ = 5, ≤ 1e−3 beyond). The largest element of L_ℓ(ℤ[φ]) is φ² = 2.618 at ℓ = 2 (box edge 2.828) and 2φ = 3.236 at ℓ = 3
  (edge 3.464); at ℓ = 5 the edge 2√5 = −2 + 4φ is in ℤ[φ] (gain 0). The same mechanism orders the quadratic rings: 2√2 ∈ ℤ[√2]
  (no gain at ℓ = 2), 2√3 ∈ ℤ[√3] (no gain at ℓ = 3), and ℓ = 2, 3 carry most of the weight; for ℓ ≥ 7 every quadratic lattice
  comes within 0.003 – 0.22 of the edge and g(log ℓ) is small at the relevant supports. The registered ordering prediction
  (golden smallest, by covolume) failed: the covolume does not decide it, the position of the prime ℓ with 2√ℓ ∈ R does.
- Conductor-free gain Δ_R = 2(S_box − S_R) (log-conductor saved; N_box/N_R = e^Δ) at X = 16 / 50 / 100, rcos: ℤ[φ] 0.225 / 0.516 /
  0.742 (e^Δ = 2.10 at 100), ℤ[√2] 0.016 / 0.053 / 0.090, ℤ[√3] 0.079 / 0.191 / 0.284, ℤ 0.767 / 1.708 / 2.389 (e^Δ = 10.9);
  fejer and bump at X = 100: ℤ[φ] 0.955 / 0.929, ℤ 3.00 / 2.94. At rcos, X = 100 the
  golden gain is 6 % of the log-conductor the box needs at that support (log N_box = 12.06); Δ grows with X (ℓ = 2, 3 terms with weight g(log 2), g(log 3) → 1).

## (C) Sums of squares (addendum, Tom's "put in 2 please") — POS by the registered rule
- (C1) w_d = (round(d(α − β)) + round(dβ)φ)/d: k = 2: 10 of 234 lose total positivity, all at 23 / 67 where min W ≤ 7.3e−3 <
  (1 + φ)/100 (six of them round to 0); k = 4, 6: 0 breaks. Controls: ℤ[√2] 5 / 1 / 0, ℤ[√3] 4 / 0 / 0 breaks at k = 2 / 4 / 6.
- (C2) every totally positive golden w_d (224 at k = 2, 234 at k = 4, 234 at k = 6) is a sum of three squares in ℤ[φ], found by
  the search (≤ 70 855 candidates and ≤ 5 ms each; exact integer check of every decomposition). Example (167, rcos, X = 100,
  d = 10⁶): 3071729 + 1912φ = (1751 − 2φ)² + (4 + 30φ)² + (38 + 58φ)², i.e. on the golden pair
  𝒲(g) ≈ [(1749·I − 2T₂)² + (34·I + 30T₂)² + (96·I + 58T₂)²]/10⁶ (error ≤ (1 + φ)/(2·10⁶) per embedding).
- (C3) "Same squares up to scaling" (ρ = W₊/W₋ constant within 1 % over some [X, 2X], X ≥ 2): yes at 107 (fejer from 29.3, rcos
  from 36.7, bump [49.4, 100]) and 167 (fejer from 34), up to X = 100; no at 23, 67, 191, 199 and 167 rcos / bump. Where it holds the
  square is 1 and the coefficient ĝ(0): w = ĝ(0)·1 + W′ with |W′| ≲ 1 % of ĝ(0) (Part A). At the untwisted levels ρ varies over
  [2e−4, 20.6]; the cone of {φ², φ⁻²} (ρ ∈ [0.146, 6.85]) covers X ∈ [1.2, 6.4 – 86] (longest runs per level / g in tables.md); all
  X ≤ 100 need {φ^{±2n}} with n = 2 (23, 199), 2 – 5 (67), 1 (twisted levels). Exact decompositions share no square between adjacent
  GRID supports at k = 6 (0 of 216 pairs); at k = 4, 9 shared small elements in total (23, 167, 191).
- (C4) ℤ[√2]: w′ = α + β√2 is totally positive in 194 of 234 cases (not implied by (A)); of the totally positive w′_d, 75 / 83 / 75
  (k = 2 / 4 / 6; 40 / 43 / 39 %) have odd √2-coefficient and are not sums of integral squares ((u + v√2)² has even √2-coefficient);
  every one with even coefficient was a sum of 3 squares. ℤ[√3]: 187 of 234 totally positive; 71 / 80 / 71 (39 / 43 / 38 %) obstructed,
  the rest 3 squares. ℤ[φ]: 0 failures ((u + vφ)² = (u² + v²) + (2uv + v²)φ has φ-coefficient of either parity).

## Theory (C), as registered, and the gap
Siegel (1945): ℚ and ℚ(√5) are the only number fields in which every totally positive integer is a sum of squares of integers;
Maass (1941): in ℚ(√5) three squares suffice. Part C confirms both on the rounded golden Weil elements and shows the Siegel obstruction
at 2 in ℤ[√2], ℤ[√3]. How it would enter: if w were an element of ℤ[φ] (or of ℚ(√5) with a fixed denominator), total positivity of w
— GRH for both golden forms on g — would be equivalent to an exact identity 𝒲(g)|_V = Σ_{i ≤ 3} (a_i I + b_i T₂)² with integral
a_i, b_i, a finite certificate in the Hecke algebra. The gap: α(g), β(g) are built from A(g) (log 4π², γ_E, an integral of g) and the
weights log ℓ · g(k log ℓ) ℓ^{−k/2}; they are not in ℚ(√5) and w is not an algebraic integer. Over ℝ ⊗ ℚ(√5) every totally positive
w is already one square, (√W₊, √W₋)², so the sum-of-squares statement has content only through the rounding w_d, whose denominator
d = 10^k must grow without bound, and whose total positivity is decided by W_± > O(1/d) — the positivity being asked for. The
decompositions are exact for w_d, approximate (error ~ 1/d) for w, and share no squares between supports at k = 6.

## Shrunk / skipped / deviations
None shrunk. Supports stop at X = 100 (as registered), so the N = 10⁶, 10⁹ ratios are lower bounds where marked. (C3)(c) was computed
with the unit squares {φ^{±2n}} only. post-hoc: none; the restriction X ≥ 2 in the C3 "constant ρ" test (β = 0 for X < 2, so ρ = 1
trivially) was added after a first run that counted those windows; the first run was not committed (partC.log and partC.json are the second).
