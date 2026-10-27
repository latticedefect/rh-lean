# exp_far_left — proposal (written 2026-10-26 before any zero search or I5 polynomial was run)

Tom: "is the far left windows just 2 and 3", then "write it up in the notes unless you can find something else that connects".
Registered connection and prediction: LIVE_PROOF.md §0.4 item 10 and hint H84 (main at f9326ca). Quoted verbatim:

## §0.4 item 10 (verbatim)

10. **The far-left zeros are the ideal-count series, and they should march left with p.** (Tom, 2026-10-26: "is the far left windows just 2 and 3", "write it up in the notes unless you can find something else that connects"; written before the test.) The dual-remainder run (receipt `compute/receipts/2026-10-25_dual_remainder/`) found that the window form is made indefinite by the far-left zeros of Λ_S (at 5003: 34 zeros with Re s between −3 and −18 at heights 78–3400, the one at −12.20 + 145.6i alone weighing 8e13 on the cosine span), which are the mirror under s ↦ 2 − s of the zeros of the dual function P_D(w) = Σ_n D(n) n^{−w} at Re w ∈ [5, 20]. They are not the Ward zeros at 2 and 3. Connection: for Re w large the dual series is dominated by its first terms past the window, and those are exactly the ideal-count law of `gross_waldspurger` I5, D(n) = 2·r_K(108n − p) for 108n < 2p (`compute/receipts/2026-10-26_gross_waldspurger/`), so the obstruction should be computable from the ideal counts of ℤ[ω] alone, with no Brandt data. Prediction: the far zeros sit where consecutive terms balance, Re w ≈ N₀·log|D(n+1)/D(n)| with N₀ = ⌊p/108⌋ + 1 and height spacing ≈ 2πN₀, so they scale with N₀, i.e. march left linearly in p, and their window weights e^{|β−½|L/2} grow with p: the obstruction worsens, it does not thin. Test (the pencil): at 5003, locate the zeros of P_D for Re w ∈ [5, 20], Im ≤ 1200 (a) from the cached D row (reproducing the receipt's 23 zeros), (b) from the I5 terms alone (n < 2N₀), and compare; then at 20021 and 50021 (cached rows) check the scaling of Re w and of the height spacing with N₀. If (b) reproduces (a), the obstruction is an elementary object: the Dirichlet series of the ideal counts of 108n − p. Hint H84.

## H84 (verbatim)

**H84 (added 2026-10-26 on Tom's "is the far left windows just 2 and 3" and "write it up in the notes unless you can find something else that connects"; the orchestrator's reading, written before the test).**
The far-left zeros of Λ_S that make the window form indefinite (`dual_remainder`, 2026-10-25: 34 zeros at 5003, Re s ∈ [−18, −3], heights 78–3400; the one at −12.20 + 145.6i weighs 8e13 on the cosine span) are not the Ward zeros at 2 and 3; they are the mirror of the dual function's zeros at Re w ∈ [5, 20], and for large Re w the dual series Σ D(n)n^{−w} is dominated by its first terms past the window, which the ideal-count law gives: D(n) = 2·r_K(108n − p) for 108n < 2p (`gross_waldspurger` I5). Prediction: the far zeros are the zeros of the Dirichlet series of the ideal counts of 108n − p, at Re w ≈ N₀·log|D(n+1)/D(n)| with height spacing ≈ 2πN₀; they scale with N₀ = ⌊p/108⌋ + 1, so the obstruction marches left linearly in p and its window weights grow. Test as in §0.4 item 10.
Status: **UNTESTED**.
Bears on: §0.4 items 7 and 10; `dual_remainder` (the obstruction), H78 (I5), H82 (the balance), R10.

## 0. What was read before writing this (no computation yet except the checks in §0.3)

* `compute/receipts/2026-10-25_dual_remainder/RESULTS.md` in full, RUN.md, `farzeros_5003_5_20_1200.json`; scripts
  `compute/sage/dual_remainder/dr_farzeros.py` (grid phase winding H = 0.1 + Newton; max grid phase step 2.94, so a missed
  zero is possible), `dr_zeroside.py` (ĝ on the basis), `dr_zweights.py` (single-zero weight max_V |ĝ(γ)|²/‖g‖² = v*A0⁻¹v).
* `compute/receipts/2026-10-26_gross_waldspurger/RESULTS.md` (I5), `ga_cached_rows_check.py`; `sector_split` RESULTS (sign);
  `rows_afe.sage` (the cached rows' definitions); hints register §A0 (M1–M6), H78, H82.
* The Lean (read from the sources; `lean_declaration_file` returned "No declaration available" for both symbols, so the
  files were read directly): `Definitions/Def_RH_CMStrip_StripLevel.lean` — `StripLevel.D : ℕ → ℂ`,
  `dual_window : ∀ n, n < N → D n = 0`, `dual_bound : ‖D n‖ ≤ 6 n^{3/2}`,
  `fricke : θ_coeff(1/y) = −y² θ_D(y)` with `θ_a(t) = Σ a(n) e^{−2πnt/√q}`; `Definitions/Def_RH_Theta.lean` —
  `completed S D q s = ∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`.

### 0.1 P_D, exactly
From `fricke` and `completed`: for Re s large, completed(s) = Γ(s)(√q/2π)^s Σ S(n) n^{−s}, and its continuation equals
−Γ(2−s)(√q/2π)^{2−s} Σ D_Lean(n) n^{−(2−s)}. `sector_split` fixed D_Lean = −D_Sage (Λ_S(s) = +Λ_{D_Sage}(2 − s)).
**Definition.** P_D(w) = Σ_{n ≥ N₀} D_Sage(n) n^{−w} = −Σ D_Lean(n) n^{−w}, with D_Sage(n) = ⟨x_η, B(n) W x_η⟩ the cached
row `D_f{fix}_r1` of `brandt_rows/rows_<p>.npz` (fix = 0 at 5003, 2 at 20021 and 50021; the Frobenius-fixed cell chosen by
A-independence in `rows_afe.sage`, AFE sign ε = −1, i.e. Λ = Ssum + Dsum; this is the row `dr_farzeros.py` used). The zeros
of Λ_S at s = 2 − w with Re w > 1 (away from Γ's poles) are the zeros of P_D. Overall sign and the normalisation
F(w) = P_D(w)·N₀^w / D(N₀) do not move zeros; all residuals are quoted for F (F → 1 as Re w → ∞).
* Checked before writing (§0.3): the cached D_fix are real integers; D(n) = 0 for n < N₀; and **D(n) = 2·r_K(108n − p) for
  every n with 108n < 2p** at all three levels (46 / 185 / 463 values, 0 mismatches), not only at N₀.
* n-range available: n ≤ NMAX = 7560 (5003), 34275 (20021), 214419 (50021); N₀ = 47, 186, 464; N = p//108 = 46, 185, 463.
* Tail beyond NMAX: Deligne, |D(n)| ≤ Σ_f w_f |λ_f(n)| ≤ 6 d(n) √n (Σ w_f = 6; the cached rows use at most 18 %, 11 %, 9 %
  of it). Rigorous relative tail of F at Re w = x: τ(x) = N₀^x/|D(N₀)| · Σ_{n>NMAX} 6 d(n) n^{1/2−x}. Estimated at x = 5:
  ≈ 2e−5 (5003), 1e−4 (20021), 1e−5 (50021), falling by a factor NMAX/N₀ ≈ 160–460 per unit of x. The tail is not
  modelled; it is reported as a bound per box, and zeros within Re w < 6 carry a location uncertainty ≈ τ(x)/|F'(w)|
  (printed). For every box with Re w ≥ 6 the bound is ≤ 1e−6.

### 0.2 The I5 series
P_D^{I5}(w) = Σ_{N₀ ≤ n, 108n < 2p} 2·r_K(108n − p)·n^{−w}, r_K(m) = #{ideals of ℤ[ω] of norm m} computed in Sage exactly
(`QuadraticField(-3)`, cross-checked against Σ_{d|m} χ₋₃(d)). **Note on the range:** the brief writes N₀ ≤ n < 2N₀; I5 is
stated and verified for 108n < 2p, which stops one term earlier (n ≤ 92 at 5003, 2N₀ − 1 = 93; 370 vs 371; 926 vs 927). The
registered P2 uses the I5 range exactly (no Brandt data enters); the n = 2N₀ − 1 term is not given by I5.

### 0.3 Checks already run (data reads only, before this file): integrality, window vanishing, I5 over its range, the
AFE choices in `afe_<p>.log`, the npz sha256 (e12c365c… 5003, d1d8de5c… 20021, 6ee88cc2… 50021).

## 1. A mechanism written down before the run (reading, to be tested as E1 / E2)
With n = N₀ + k, n^{−w} = N₀^{−w} e^{−w log(1 + k/N₀)} and log(1 + k/N₀) = k/N₀ − k²/2N₀² + …. Put τ = w/N₀ and z = e^{−τ}.
Then F(w) ≈ Q(z) = Σ_k c_k z^k with c_k = D(N₀ + k)/D(N₀), and on the I5 range c_k = r_K(m₀ + 108k)/r_K(m₀),
m₀ = 108N₀ − p (73, 67, 91). So the far zeros should be w ≈ N₀(−log z_j) + 2πi N₀ ℓ for the roots z_j of the
**ideal-count polynomial** Q, i.e. quasi-periodic in height with period 2πN₀ (not "spacing 2πN₀": the spacing is 2πN₀
divided by the number of roots in the annulus e^{−20/N₀} < |z| < e^{−5/N₀}), corrected by e^{wk²/2N₀²} ≈ e^{τk²/2N₀}, which
is O(1) at 5003 for k ≳ 4 and Im τ ~ 1: the quasi-periodicity is expected to be visibly broken at 5003 and to improve with N₀.
The two-term balance N₀·log|D(n+1)/D(n)| is the two-coefficient case of the Newton polygon of Q; with c_k ∈ {0, 2, 4, 6, 8}/D(N₀)
it gives only the values N₀·log r, r ∈ {1, 4/3, 3/2, 2, 3, 4}. Expected: it does not predict individual zeros (the
coefficients are comparable, the polygon is nearly flat) — recorded, not a pass line.
**Limit (prediction).** As p → ∞ with m₀ fixed (p ≡ −m₀ mod 108), c_k does not depend on p at all; with τ fixed,
F(N₀τ) → Q_∞^{(m₀)}(e^{−τ}) = Σ_{k ≥ 0} r_K(m₀ + 108k) e^{−τk}/r_K(m₀), the m₀ mod 108 component of the theta series of
ℤ[ω] (weight 1, level 3) in q = e^{−τ/108}·(phase), not a Dirichlet series in m: n^{−w} = N₀^{−w}(1 + k/N₀)^{−N₀τ} → e^{−τk} is
exponential in k. So the far zeros, rescaled by N₀, should converge to {−log z_j + 2πiℓ : Q_∞^{(m₀)}(z_j) = 0, |z_j| < 1} and
recede in s linearly in p (s ≈ 2 + N₀ log z_j). Not zeros of ζ_{ℚ(ω)} scaled. The terms n ≥ 2N₀ are e^{−N₀ Re τ log 2} → 0.

## 2. Pre-registered readings

* **(P1) reproduce.** Zeros of F (full cached row, n ≤ NMAX, all terms whose cumulative weight at the box's left edge
  exceeds 1e−16) on R = [5, 20] × (0, 1200] at 5003, by a full argument-principle count on R (adaptive boundary sampling:
  consecutive samples must have |Δarg F| ≤ 0.5 and h·|F'/F| ≤ 0.5 at both ends, else bisect) and recursive bisection of R
  into boxes until each holds one zero, then Newton on the full row (|F| ≤ 1e−12). PASS if all 23 receipt zeros are
  reproduced to 1e−6 in w and the argument-principle count on R equals the number located; any extra zero is reported
  as one the receipt missed. Floats verified against mpmath (dps 30, exact integer D) at 5003: |w_float − w_mp| ≤ 1e−10.
* **(P2) I5 only.** Same machinery on P_D^{I5} on the same R. PASS if every receipt zero with Re w ≥ 8 has an I5 zero within
  0.5 in w AND the argument-principle counts on R agree. Recorded: |Δw| per zero against Re w (prediction: improves with
  Re w, omitted terms ~ (2N₀/N₀)^{−Re w} = 2^{−Re w}); the two-term values N₀ log|D(n+1)/D(n)| and the Newton polygon of Q
  against the actual Re w.
* **(P3) scaling.** At 20021 and 50021 from the cached rows.
  (P3a, as registered) R(N₀) = [5, 20] × (0, 1200·N₀/47] (heights scaled with N₀ so the period count is the same as at
  5003; if the cost of the 50021 box at Re w ≈ 5, 2e5 terms, exceeds the budget, the height is cut and the cut is
  recorded). PASS for "march left linearly in p" if median Re w grows ≥ proportionally to N₀ from 5003 to 20021 to 50021
  and the mean height spacing scales like 2πN₀ within a factor 2. **Stated now:** a box of fixed width [5, 20] caps
  Re w at 20, so the first clause cannot pass if the zeros do scale (median ≤ 20 < 12.5·186/47); the registered line is
  run as written and read with that caveat.
  (P3b, added here before the run, the scaled box) R_s(N₀) = [5N₀/47, 32N₀/47] × (0, 1200N₀/47] (= [5, 32] × (0, 1200] at 5003,
  where the receipt has the same 23 zeros and none in [20, 32]): PASS for "scale with N₀" if the count is within a factor 2
  of 23, the median of Re w/N₀ is within 25 % of its 5003 value, and the mean height spacing/N₀ within a factor 2 of its
  5003 value. Also the zero-free bound x_max(p) (the x where Σ_{n>N₀}|c_n|(n/N₀)^{−x} + tail = 1) against N₀.
* **(P4) weights.** For every located far zero ρ = (2 − Re w) + i Im w: e^{|β−½|L/2} with L = log N (N = 46, 185, 463), its
  square, and the actual single-zero weight max over the cosine span (M = 16) of |ĝ(γ)|²/‖g‖² (γ = −i(ρ − ½)), with the
  basis of `dr_zeroside.py` re-implemented in numpy with log scaling; validated at 5003 against the receipt (8.3e13 at
  −12.20 + 145.6i, 4.5e8 at −7.46 + 77.9i, 2.6e9 at −15.87 + 759.7i) and against forms_5003_19.json's A0. Dominant zero =
  largest weight. Reading: does the dominant weight grow or shrink from 5003 to 50021.
* **(P5) control.** The trivial (photon) row: its dual is its own cusp row (W fixes P₀, `rows_afe.sage`: D_0 = S_0,
  S_0(1) ≈ 5.957 ≠ 0, no window). Zeros of Σ S_0(n) n^{−w} on [5, 20] × (0, 1200] at 5003 and the zero-free bound; prediction:
  none (n = 1 dominates). Its "ideal-count law" is not I5; if the bound shows R zero-free the control is reported as such.
* **(E1, exploratory)** roots of Q (I5 range) mapped by w = −N₀ log z + 2πiN₀ℓ against the I5 zeros and the full zeros.
* **(E2, exploratory, the limit)** P_D^{I5} for primes p = 108N₀ − m₀, m₀ ∈ {73, 67, 91}, N₀ from 47 up to ~2e4, zeros in the
  τ-box [5/47, 32/47] × (0, 2π] against the roots of Q_∞^{(m₀)} (truncated at K = 4000, |z|^K negligible in the annulus).
  Convergence if max |τ(N₀) − τ_∞| decreases with N₀ (like 1/N₀).

## 3. What this is not
No Lean is edited, nothing under rh-lean/ or new-physics/ is written; the rows are read in place. No positivity or window
form is recomputed (dual_remainder did that at 5003); P4 is single-zero weights only. Budget ≈ 1 h at ≤ 6 worker processes.
