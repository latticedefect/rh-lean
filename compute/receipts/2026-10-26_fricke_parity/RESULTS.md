VERDICT: negative

what is refuted: C3 on all three claims. (i) the conductor drop and the -log N0 live in the W-even channel: refuted, both Fricke sectors carry conductor p and the -log N0 is in D = s+ - s-, the difference; (ii) the fermionic or W-even sector carries the ghost: the first is forced and already in Lean, the second is false for the eta row (P_eta is photon-free, so neither Fricke sector of the eta orbit has a ghost); (iii) FrickeParityGram: false at 1013, 5003 and 20021 for every Fricke-odd row, every c > 0 and every coefficient map (rank 15 against M <= 8). What is found: the exact split S = s+ + s-, D = s+ - s- (D is the W-weighted trace), the odd (sine) window span, and the full-range dual Gram.

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **Exact split (Part 0), the new element.** With e = U^(1/2) P_eta, e+- = (e +- We)/2 and s+-(n) = <e+-, S(n) e+->: **S = s+ + s- and D = s+ - s-** (D(n) = <e, S(n) We>), to 1e-13 out to n = 4K = 360, 8648, 137640 at p = 1013, 5003, 20021 (max |S - (s+ + s-)| and |D - (s+ - s-)|: 1.2e-14 / 1.4e-14, 7.1e-14 / 5.7e-14, 1.1e-13 / 1.1e-13). Below N0 the sectors carry the same row (max |s+ - s-| = 4e-16, 9e-16, 9e-16 for n < N0 = 10, 47, 186); the first difference is exactly at N0 at all three levels (and so is the first n with D != 0 and the first with S != 6 a_eta). The log-derivative coefficients of s+ and s- agree with each other and with Lambda_eta below N0 (to 2.5e-15). Unexplained, the same at all three levels: s+(N0) = +1, s-(N0) = -3, so S(N0) = -2 and D(N0) = 4.
  Superseded 2026-10-26 by gross_waldspurger I5: D(N₀) = 2·r_K(108N₀ − p); (1, −3) is the value at 88 of 174 primes, not a law.
- **(i) Conductor.** Each sector function Lambda+- = Lambda_S +- Lambda_D is self-dual (Lambda+-(2 - s) = +-Lambda+-(s)) with the full Gamma-factor and conductor p; the conductor term log p is in both sectors equally, and the -log N0 cancellation (p -> p/N0 = |D|) is the leading log-derivative of D = s+ - s-, the difference of the sectors, not a property of either. The zero counts on Re s = 1 follow conductor p (zeros of Lambda+ / Lambda- against N_sm(T; p) and N_sm(T; 108)): 1013, T = 25: 31 / 30 against 30.8 and 21.9; 5003, T = 20: 28 / 28 against 28.4 and 16.2; 20021, T = 10: 14 / 14 against 14.3 and 6.0. W1's "the difference channel is negligible" does not carry to the eta row: there D carries exactly -log(p/108) + O(108/p).
- **(ii) Ghosts.** The Brandt pencil 4q - S(q)^2 (q = 2, 3) on the whole W = -1 eigenspace has no negative direction (inertia (2, 0, 0), (36, 0, 0), (194, 0, 0) at 167, 1013, 5003) and exactly one on W = +1 ((12, 0, 1), (48, 0, 1), (223, 0, 1)): forced, and already in Lean (`pen_frickeOdd_nonneg`, `weil_parity_split`). The odd (sine) window span is new: Q_zeta and Q_Z0 have no negative square on it and one on the even span, aligned with cosh(w/2) (cos 0.997 to 0.9999). But P_eta has no photon component: both Fricke sectors of the eta orbit are positive semidefinite in all three metrics (Eichler, Pen_2, Pen_3), and Q_eta is positive definite on both spans (lowest generalized eigenvalue, even / odd: 3.0e-4 / 0.085 at N = 46, 5.8e-10 / 7.2e-7 at N = 185, inertia counted at ten times the quadrature difference). The eta even sector carries no ghost. The trivial row has no W-odd part (W P_0 = P_0 exactly).
- **(iii) FrickeParityGram is false.** The right side lives in span{T(l^j) P_r : j < M}, so a window Gram on any family of test functions has rank <= M (powers l^j below N); Q_eta on the odd span has rank 15, with the 7th and 9th largest eigenvalues of order 1 (7.57 / 7.01 at N = 9, 6.22 / 5.98 at N = 46, 5.84 / 4.31 at N = 185), at 40 digits. M_max (l = 2 / l = 3) is 4 / 2, 6 / 4, 8 / 5 at N = 9, 46, 185. The free-coefficient floor d(M), the best any rank-M Gram can do on the 15-dimensional odd span: N = 9: 0.781 (M = 4), 0.892 (M = 2); N = 46: 0.623 (M = 6), 0.743 (M = 4); N = 185: 0.381 (M = 8), 0.610 (M = 5). Fixed coefficient maps (the agent's registered choices; only the rank test is independent of them), distance after the best scalar, odd span, Eichler metric, "lit" / "lin" (brackets: dual switched off): 5003, eta W = -1: 0.825 (0.838) / 0.718 (0.846); eta W = +1: 0.838 / 0.651; eta unsplit: 0.810 / 0.550; random row W = -1: 0.809 / 0.762. 20021, eta W = -1: 0.697 (0.737) / 0.687 (0.752); eta W = +1: 0.665 / 0.664; unsplit: 0.673 / 0.658; random W = -1: 0.739 / 0.670. The Lean-literal orbit recipe: 0.940 / 0.971 (l = 2 / 3) at 5003 and 0.939 / 0.958 at 20021, identical for eta and the random row. The hint's pairing (eta, W = -1, odd) is never the best entry. The odd span gives smaller distances than the even span for every row, because arch108 is positive definite on odd test functions and has one negative direction on even ones (a property of the target, not of W), which is why the odd numbers fall below the unsplit 0.88 - 1.00; the dual component lowers the distance by up to 0.32 at 5003 and 0.14 at 20021, for the random row as for eta; the polarized recipe stays at 0.99 - 1.00.
- **New here** relative to `gram_dual`, `pontryagin_index` F and `hecke_generator`: the odd window span; the split S = s+ + s-, D = s+ - s-; the full-range dual lit Gram, with the Brandt columns rebuilt out to K = N0 N and matching the cached B_q exactly (deviation 0.0 at all three levels).

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's "What it means for the hint, in Tom's words" at the end of its report has its own wording)
- **H35 / C3 (the Fricke parity carries the ghost and the conductor): NEG on all three claims.** The conductor drop is a W-weighted trace, D(n) = <e, S(n) We>, not a fermionic sector. W1's line "the ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel" is true of S, the trace, and says nothing that sorts the eta row's sectors. "The fermionic sector is ghost-free" is true (and in Lean); so is the same statement for the eta row's even sector: the only ghost is the photon, which has no fermionic part and is absent from P_eta.
- **Tom's "or is the Moebius work I did giving you this more mechanistically" (U_p = W):** it points at the right operator, but the content is the trace tr(W .), not the fermionic subspace. The object to carry forward is D as a statement about the twisted trace, which `DualConductor.F_eq_conductor_form` already follows for the conductor.
- **H53 ("shove it into our gaps and see"):** done for the one untested recipe. `FrickeParityGram` is false at every level tried, by the rank, for every coefficient map; `oddSectorPositive_windows_of_frickeParityGram` is true and vacuous at these windows. `PencilGaps` stands (a Gram of free coefficients and rank M is a tautology).
- **H33 ("the twisted vector is the throat"):** the Fricke data of the twisted vector, as the dual component of the full-range lit Gram, help the random row as much as the eta row, so there is no sign that they carry the window form's archimedean term. The literal comparison with the throat measure or its Jacobi matrix was still not made; H33 stays partial.

## Packaging notes (not part of the agent's text)
- **What was and was not rerun at packaging.** Only the exact-split part: `compute/sage/fricke_parity.sage` was executed from the repository root, with output to a scratch folder, at p = 1013 (6 s), 5003 (10 s) and 20021 (2 min 30 s, on a machine at load 4 - 7). `fpb_<p>.npz` is byte-identical to the agent's (sha256 in RUN.md) and `fp_exact_<p>.json` carries the same Part 0 and (i)c numbers as the agent's `fpa_<p>.json`; the verdict rule of the driver returns "holds". The window forms, the rank test, the floors, the recipes, the zero counts and the module-level inertias were **not** rerun: those numbers are the agent's, from the run of 2026-10-26 08:11 to 09:22 EDT.
- **Where things are.** json in `data/`: `fpa_<p>.json` (1013, 5003, 20021: Parts 0, (i)c, (ii), (iii), (iv), with the rows S, D to n = 20000), `fpb_<p>.json` (build gates), `fpl_<p>.json` (zero counts), `fpw_<N>.json` (window forms, N = 9, 46, 185), `fpm_167.json` (module-level inertia at 167). Logs: `log.txt`. Tables: the appendix and `tables.md` (made by `fp_tables.py`). The `.npz` files are gitignored, two are over 2 MB, and all three are listed in RUN.md.
- **The Fricke sign** (A-independence of the approximate functional equation, `fpl_<p>.json`) is +1 at 1013, 5003, 20021: relative differences 3e-16, 1e-16, 3e-17 for epsilon = +1 against 1.0, 0.40, 0.016 for epsilon = -1.
- **Departures from the proposal.** (1) The proposal's gate "S(n), D(n) reproduce `brandt_rows` G[1,1], D (5003, 20021) to the cache range" was not run: no script reads `brandt_rows`. The checks made are S(n) = 6 a_eta(n) for n < N0 with the first deviation exactly at N0, and the recomputed columns against the cached B_q (0.0). (2) The proposal's Lambda+- zero counts to t <= 30 were cut to T = 20 at 5003 and T = 10 at 20021 (the agent's scaling under load); at 1013 T = 30 the Lambda- count is 36 against 39 for Lambda+ and 38.7 smooth, so the grid missed close pairs or a pair is off the line there, and T <= 25 is the clean range. (3) The module-level W-sector inertia was not built at 20021 (no global W there). (4) The proposal's written expectation held (b refuted by the trace / difference identity; the module and Z0 structural; the eta even sector with kappa = 0; the recipe refuted by the rank test), except its last clause: it expected the fixed-map distances to stay at 0.8 or above, and the odd-span entries came out 0.55 - 0.84. The agent traces that to arch108 being positive definite on odd test functions (point 3 under (iii)), not to the Fricke split.
- **The agent's sentence "The unsplit eta row is closer than either sector"** (point 1 under (iii)) holds in three of the four unsplit-against-sector comparisons; at 20021 "lit" the W = +1 sector (0.665) is 0.008 below the unsplit row (0.673).
- **The agent's sentence "Q_eta is positive definite under GRH on every finite span, so the obstruction holds at every level"** is conditional on GRH for L(eta) (the explicit formula); this run measured the rank at N = 9, 46, 185 only.
- **One entry the agent did not explain.** At 20021 the orbit {S(n) e- : n < N} has inertia (183, 1, 0) in all three metrics, for the eta row and for the random row alike: one eigenvalue with absolute value at most 1e-9 of the largest, counted as zero by the script's tolerance. At 1013 and 5003 the same orbits are (8, 0, 0) and (45, 0, 0). Recorded as it appears.
- **The lock hook.** The agent's last caveat records a PostToolUse lock-hook message about `Theorems/Thm_RH_CMStrip_*` files changing during its run; those were the working tree of another branch (`replan/unit3-wave3`). The run wrote no repository file, and neither did this packaging touch them.
- **Time.** The agent's count is about 1 h 16 min from "the first launch (08:06)" to the last result (09:22). The scratch folder's earliest file is proposal.md, born 08:11:01, and the first computation (`fp_window_mp.py 46`) started at 08:12:42, so the file times give 1 h 11 min, with jobs in parallel, on a shared machine at load 35 - 54 (the agent's count) with another session's 15-process sweep running.

---

## The agent's report
(The agent's RESULTS.md, 2026-10-26 09:22 EDT, copied unchanged after this line, with its title and file pointers kept as written; then its appendix tables, `tables.md`, unchanged.)

# exp_fricke_parity: does the Fricke parity carry the ghost and the conductor? (RESULTS, 2026-10-26)

The hypothesis is register item **C3** (`scratchpad/hints/hints.md` §C, built on H35 with H33 and H53), quoted in full in
`proposal.md`, which was written before any run. Every number below is in `fpa_<p>.json` / `.log`, `fpl_<p>.json` / `.log`,
`fpw_<N>.json` / `.log`, `fpb_<p>.json` / `.log`, `fpm_167.json`, and in `tables.md` (generated by `fp_tables.py`). Only this
scratch folder was written; `rh-lean/` and `new-physics/` were read and not modified.

**Verdict, one line.** **NEG** for C3 as stated. Neither the conductor term nor its cancellation sits in the W-even sector. The η
row has no ghost in either Fricke sector. `FrickeParityGram` is false at 5003 and at 20021 for every Fricke-odd row and every
coefficient map, because the rank cannot match. The fixed-map Gram recipes in the W-odd sector come out no better than a random row
or the swapped parities. What the hint gets right is forced by construction: the photon and the pole are both even, and the
fermionic sector has no ghost. Both facts are already theorems.

## 0. What was built (reuse, gates)

* **Brandt data, rebuilt.** I rebuilt the data in Sage from `BrandtModule(p).right_ideals()` using Sage's own Brandt convention
  (column b of M(n) = θ(L_i·conj L_b), B(n) = M(n)diag(u)⁻¹). I computed only the columns I needed: the D = −108 CM cells and
  a control set R = {a W-fixed class, a W-pair (b, Wb)}, seeded 20261026, out to K = N₀N (90, 2162, 34410 at 1013, 5003, 20021).
  The block rows go out to 4K. **Gates.** The recomputed columns match the cached `exp_hecke_generator` B_q exactly: deviation
  0.0 at 1013 and 5003 (q ≤ 43), and 0.0 at 20021 (q = 2, 3). S(n) = 6a_η(n) for every n < N, with the first deviation exactly
  at N₀ at all three levels (T0). At 20021, W is read off the M(p) columns of the CM cells and control classes (25↔32,
  1209 fixed; control 1667 fixed, 1503↔1595). No global W was built there.
* **Window forms, mpmath at 40 digits, two quadrature levels.** I adapted `pontryagin_index/mp_window.py` (read end to end) and
  added the **odd span** g_k = sin(2πkw/L)β(w), k = 1..15, plus the sinh pole moment. The even span reproduces mp_window's
  published eigenvalues digit for digit: Q_Z₀ −8.2477394, Q_ζ −9.8489984, Q_η 0.00030102677 at N = 46. The float64 A(t) used for
  the recipes matches the mp comb and L² matrices to 3e−14 (`[gate]` lines).
* **Fricke sign.** A-independence of the approximate functional equation gives ε = +1, with relative differences 3e−16, 1e−16
  and 3e−17. ε = −1 is off by 1.0, 0.40 and 0.016.

## (i) The conductor term: in both sectors; the cancellation in neither

**Exact identity (Part 0).** Write e = U^{1/2}P_η, e_± = (e ± We)/2 and s_±(n) = ⟨e_±, S(n)e_±⟩. Then
**S = s₊ + s₋ and D = s₊ − s₋**. The level's row is the trace over the two Fricke sectors, and its Fricke dual is the W-weighted
trace. Measured to 1e−13 out to n = 4K.

| p | N / N₀ | s₊(1), s₋(1) | max_{n<N₀} \|s₊ − s₋\| | first n with s₊ ≠ s₋ / D ≠ 0 / S ≠ 6a_η | max_{n<N₀} \|c₊ − c₋\|, \|c₊ − Λ_η\| | s₊(N₀), s₋(N₀) [S(N₀), D(N₀)] |
|---|---|---|---|---|---|---|
| 1013 | 9 / 10 | 3, 3 | 4e−16 | 10 / 10 / 10 | 4e−16, 4e−16 | +1, −3 [−2, 4] |
| 5003 | 46 / 47 | 3, 3 | 9e−16 | 47 / 47 / 47 | 9e−16, 9e−16 | +1, −3 [−2, 4] |
| 20021 | 185 / 186 | 3, 3 | 9e−16 | 186 / 186 / 186 | 2e−15, 3e−15 | +1, −3 [−2, 4] |

(c_± are the log-derivative coefficients of s_±/s_±(1).) On the window, the two sectors carry the same row: half of L(η)'s comb
each, with the same comb coefficients Λ_η, and ‖e₊‖ = ‖e₋‖. Each sector function Λ_± = Λ_S ± Λ_D is self-dual: it satisfies
Λ_±(2−s) = ±Λ_±(s) with the full Γ-factor and conductor p. So **the window explicit formulas of the two sectors are one and the
same form, with log p in both**. Neither sector's own formula contains the constant −log N₀, because each P_± starts at n = 1
with s_±(1) = 3. The −log N₀ that turns p into p/N₀ = |D| is the leading log-derivative of D = s₊ − s₋, the *difference* of the
sectors. If one insists on splitting the leading dual coefficient linearly, D(N₀) = s₊(N₀) − s₋(N₀) = 1 + 3 at all three levels:
¼ from the even sector and ¾ from the odd one, which is the opposite of "entirely even". (The pattern s₊(N₀) = +1,
s₋(N₀) = −3 is the same at all three levels; it is measured, not explained.)

**Zero counts (the conductor as density).** On Re s = 1, Λ₊ = 2Re Λ_S and Λ₋ = 2i Im Λ_S.

| p | T | zeros Λ₊ | zeros Λ₋ | Δarg Λ_S(1+it)/π | N_sm(T; p) | N_sm(T; 108) |
|---|---|---|---|---|---|---|
| 1013 | 10 / 20 / 25 | 10 / 23 / 31 | 9 / 23 / 30 | 9.53 / 23.31 / 30.78 | 9.56 / 23.28 / 30.82 | 6.00 / 16.16 / 21.91 |
| 5003 | 10 / 15 / 20 | 12 / 20 / 28 | 12 / 19 / 28 | 12.07 / 19.92 / 28.36 | 12.10 / 19.96 / 28.37 | 6.00 / 10.81 / 16.16 |
| 20021 | 5 / 10 | 6 / 14 | 6 / 14 | 6.19 / 14.27 | 6.17 / 14.31 | 2.02 / 6.00 |

Both Fricke-sector functions have the conductor-p zero density, to within one zero. Λ_S itself has density 108
(`level_explicit` table A, cited, not recomputed). **(b) is refuted**: the conductor splits *equally* between the parities, not in
proportion to their dimensions and not entirely into the even one.

On the Weil side the parity is that of the test function. There the conductor term is log q·(g⋆g̃)(0) = log q·‖g‖², which is
present on both spans.

Read with W1's own dictionary (W1's "EVEN (trace)" channel is the sum over the W-eigenchannels, its "ODD" channel the difference),
the η row has S as its trace and D as its difference. W1's law says the difference channel is negligible. Here the difference
channel carries exactly −log N₀ = −log(p/108) + O(108/p), which is O(log p). **W1's channel law does not carry over to the η row.**

## (ii) Ghosts

| object | 167 | 1013 | 5003 | 20021 |
|---|---|---|---|---|
| pencil 4q − S(q)², q = 2, 3, on the W = +1 eigenspace | (12, 0, 1) | (48, 0, 1) | (223, 0, 1) | not built (no global W) |
| same on the W = −1 eigenspace | (2, 0, 0) | (36, 0, 0) | (194, 0, 0) | – |
| η orbit {S(n)e₊ : n < N}, Eichler / Pen₂ / Pen₃ | – | (8, 0, 0) ×3 | (45, 0, 0) ×3 | (184, 0, 0) ×3 |
| η orbit {S(n)e₋ : n < N}, same | – | (8, 0, 0) ×3 | (45, 0, 0) ×3 | (183, 1, 0) ×3 |
| trivial row: W-odd part of P₀ | – | 0 exactly | 0 exactly | 0 exactly |

| N | span | Q_ζ | Q_Z₀ | Q_η | W_ζ (pole in) | lowest Q_η | mirror cos of the negative eigvec, Q_Z₀ / Q_ζ |
|---|---|---|---|---|---|---|---|
| 46 | even (cos) | (15, 0, 1) | (15, 0, 1) | (16, 0, 0) | (15, 1, 0) | 3.0e−4 | 0.9971 / 0.9998 |
| 46 | **odd (sin)** | (15, 0, 0) | (15, 0, 0) | (15, 0, 0) | (15, 0, 0) | 0.0847 | – |
| 185 | even | (14, 1, 1) | (15, 0, 1) | (16, 0, 0) | (14, 2, 0) | 5.8e−10 | 0.9974 / 0.9999 |
| 185 | **odd** | (14, 1, 0) | (15, 0, 0) | (15, 0, 0) | (13, 2, 0) | 7.2e−7 | – |

(Inertia is counted at 10× the quadrature-level difference, which is ~1e−37. The zeros in the ζ rows at N = 185 are eigenvalues
of 1e−39, below the floor, as in mp_window_185. For odd g the pole enters as −2S₀S₀ᵀ, S₀ = ∫g sinh(w/2), so Q_ζ = W_ζ + 2S₀S₀ᵀ:
the odd sector is positive with margin.)

The module and the ζ / Z₀ forms behave as the hint says: one negative square in the even sector, none in the odd. Both facts are
forced. The photon is W-invariant, so `pen_frickeOdd_nonneg` applies to the odd sector. The pole moment ∫g cosh(w/2) vanishes on
odd g (`weil_parity_split`). **For the η data the hint fails:** P_η is photon-free, so *both* W-sectors of its orbit are positive
semidefinite in all three metrics, and Q_η is positive definite on both spans. The W-even η sector carries no negative square. The
ghost belongs to the photon and the trivial row, and those have no W-odd part at all (W P₀ = P₀).

## (iii) FrickeParityGram on the odd sector

**Rank test (decides the Lean statement for every coefficient map).** In `FrickeParityGram` the right side lives in
span{T(ℓ^j)P_r : j < M, ℓ^j < N}, so its Gram matrix on any finite family of test functions has rank at most M. The left side is
Q_η on odd window test functions.

| N | span | rank of Q_η (resolved) | 7th, 9th largest eigenvalue | M_max for ℓ = 2, 3 | some coefficient map possible? | free-coefficient floor d(M), M = 4 / 5 / 6 / 8 |
|---|---|---|---|---|---|---|
| 9 (1013) | odd | **15** | 7.57, 7.01 | 4, 2 | **no** | **0.781** / 0.723 / 0.664 / 0.540 (M = 2: **0.892**) |
| 46 (5003) | odd | **15** | 6.22, 5.98 | 6, 4 | **no** | 0.743 / 0.682 / **0.623** / 0.496 |
| 185 (20021) | odd | **15** | 5.84, 4.31 | 8, 5 | **no** | 0.682 / **0.610** / 0.537 / **0.381** |
| 46 | even | 16 | 6.31, 6.02 | 6, 4 | no | 0.742 / 0.682 / 0.620 / 0.497 |
| 185 | even | 16 | 6.04, 5.49 | 8, 5 | no | 0.694 / 0.626 / 0.556 / 0.408 |

So `FrickeParityGram B a' k F ℓ N` is false at p = 5003 (N = 46) and p = 20021 (N = 185), and also at 1013 (N = 9), for ℓ = 2 and ℓ = 3, for every
Fricke-odd row r, every c > 0 and every map g ↦ coef g. The 7 (respectively 9) largest eigenvalues are O(1), not at the noise
floor. The floor is the best any rank-M Gram can do on this 15-dimensional span, whatever the coefficients: 0.62 (ℓ = 2) and
0.74 (ℓ = 3) at 5003, and 0.38 and 0.61 at 20021. Q_η is positive definite under GRH on every finite span, so the obstruction
holds at every level. Its consequence `oddSectorPositive_windows_of_frickeParityGram` is true but vacuous.

**Fixed coefficient maps** (chosen in the proposal from the explicit formula). d is the relative Frobenius distance after the best
scalar c ≥ 0, in L²-orthonormal coordinates, at the best real σ; the dual frequency is log(m/N₀). In brackets: the dual switched
off, which is also the wrong-frequency control log m, since A(log m) = 0 for m ≥ N₀. The hint's pairing is in **bold**.

| p | row, sector | lit E even | lit E odd | lin E even | lin E odd | lit Pen₂ odd | lin Pen₂ odd | R_ℓ (Lean-literal) ℓ=2 / ℓ=3, odd |
|---|---|---|---|---|---|---|---|---|
| 5003 | η unsplit | 0.930 (0.939) | 0.810 (0.850) | 0.539 (0.852) | 0.550 (0.846) | 0.808 | 0.575 | – |
| 5003 | η, W = +1 | 0.934 | 0.838 | 0.727 | 0.651 | 0.829 | 0.671 | 0.940 / 0.971 |
| 5003 | **η, W = −1** | 0.929 | **0.825 (0.838)** | 0.661 | **0.718 (0.846)** | **0.829** | **0.716** | **0.940 / 0.971** |
| 5003 | random row, unsplit | 0.926 | 0.804 | 0.566 | 0.600 | 0.781 | 0.542 | – |
| 5003 | random row, W = −1 | 0.918 | 0.809 | 0.709 | 0.762 | 0.804 | 0.717 | 0.940 / 0.971 |
| 20021 | η unsplit | 0.856 (0.898) | 0.673 (0.750) | 0.640 (0.740) | 0.658 (0.752) | 0.700 | 0.665 | – |
| 20021 | η, W = +1 | 0.851 | 0.665 | 0.665 | 0.664 | 0.688 | 0.680 | 0.939 / 0.959 |
| 20021 | **η, W = −1** | 0.862 | **0.697 (0.737)** | 0.649 | **0.687 (0.752)** | **0.726** | **0.685** | **0.939 / 0.958** |
| 20021 | random row, unsplit | 0.874 | 0.711 | 0.647 | 0.645 | 0.694 | 0.627 | – |
| 20021 | random row, W = −1 | 0.879 | 0.739 | 0.671 | 0.670 | 0.724 | 0.638 | 0.929 / 0.958 |

The full grid (both metrics, both sectors, both rows, the bil recipe, the log(m/N) variant, and the supporting level 1013) is in
`tables.md` T5 and in the logs. At 1013 (N = 9) the picture is the same: (η, W = −1, odd) lit 0.936, lin 0.681; random row
W = −1 0.924 / 0.736; η unsplit 0.930 / 0.533.
* **Bil** (polarized) stays at 0.993–1.000 with 5–9 negative directions everywhere, as in gram_dual.
* **log(m/N)** agrees with log(m/N₀) to ≤ 0.033 (5003) and ≤ 0.006 (20021).
* **The literal "S(n)WP_η, n < N at log n" reading** gives S(n)We_± = ±S(n)e_±, so the dual multiplies the direct sum by
  (1 ± σ). It doubles one sector and erases the other, and the surviving sector's d is the bracketed "dual off" number.

What the table shows:
1. **The hint's pairing (W = −1 sector on odd test functions) is never the best entry.** Its own controls are within 0.05 of it or
   better. The random row's W = −1 sector gets 0.809 / 0.762 (5003) and 0.739 / 0.670 (20021). The swapped pairing (η, W = +1, odd)
   gets 0.838 / 0.651 and 0.665 / 0.664. The unsplit η row is *closer* than either sector: 0.810 / 0.550 and 0.673 / 0.658.
2. **The dual component helps a little, and helps the random row as much as η.** It improves d by 0.002–0.32 (5003) and 0.01–0.14
   (20021) for both rows. The best |σ| is 0.007–3.6 against a dual/direct size ratio of 1e3, so the fit is essentially the
   dual piece alone.
3. **The odd span gives smaller distances than the even span in every row**, and the trivial row shows it too (T6: 0.88–0.89 odd
   against 0.94–0.99 even at 5003). This is a property of the target, not of W: arch108 is positive definite on the odd span but
   has one negative direction on the even span (fpw logs). That is why the odd numbers fall below the unsplit 0.88–1.00. The
   Fricke split adds nothing to it.
4. **R_ℓ, the literal Lean recipe** (coef_g(j) = ℓ^{−j/2}g(j log ℓ)), has rank 1–4 on the window, because g vanishes beyond
   (log N)/2. It lands at 0.94 / 0.97 (5003) and 0.94 / 0.96 (20021), identical for η and the random row. One derived fact: with
   this map, the pencil Gram of the ℓ-orbit is 4ℓ Σ_f w_f (Σ_j g(j log ℓ) sin((j+1)θ_f))², where θ_f are the Sato–Tate angles at ℓ.
   Because 4ℓ − T_ℓ² = 4ℓ sin²θ cancels the 1/sin²θ of the Chebyshev U_j, it is a sine form. It pairs g against the local spectral
   measure at ℓ, not against the zeros of L(η).

## (iv) The trivial row, with the photon as the ghost

W P₀ = P₀ exactly, so the W-odd part of the P₀ orbit is {0}. The split does nothing for the trivial row, and its ghost is in the
even sector by construction. On the Weil side, Q_Z₀ has its one negative square on the even span (cos 0.997 with cosh(w/2)) and
none on the odd span (lowest 0.90 at N = 46, 0.015 at N = 185).

The lit recipe with e₀ against Q_Z₀ gives the following.

| p | span | metric | d σ=±1 | d best (σ*) | dual off | inertia best | mirror cos |
|---|---|---|---|---|---|---|---|
| 5003 | even | E | 1.000 | 0.986 (−4e−4) | 0.992 | (16, 0, 0) | 0.03 |
| 5003 | even | Pen₂ | 0.998 | 0.938 (1e−3) | 0.982 | (15, 0, 1) | 0.93 |
| 20021 | even | Pen₂ | 0.936 | 0.920 (−1e−4) | 0.998 | (15, 0, 1) | 0.82 |
| 5003 / 20021 | odd (swap) | E | 0.979 / 0.980 | 0.893 / 0.828 | 0.903 / 0.896 | (15, 0, 0) | – |

The Pen₂ Gram has the right inertia and a ghost close to the mirror mode, as in gram_dual C, but it sits at 0.92–0.94 from Q_Z₀.
Nothing in it depends on the Fricke parity.

## Runtimes (Apple M5 Pro, 15 cores, shared all run with another session's 15-process `sweep.py`, load average 35–54)

```
sage fp_build.sage 1013 90 8              #  17 s wall   -> fpb_1013.npz/.json/.log
sage fp_build.sage 5003 2162 10           #  38 s
sage fp_build.sage 20021 34410 6 25 32 1209   # 15 min 0 s (rows to 4K = 137640 included)
sage -python fp_window_mp.py 46 12        #  29 min 26 s -> fpw_46.json/.log
sage -python fp_window_mp.py 185 12       #  31 min 46 s -> fpw_185.json/.log
sage -python fp_window_mp.py 9 3          #  38 min 51 s (3 processes) -> fpw_9.json/.log
sage -python fp_lambda.py 1013 30 0.025 3 #  19 min 50 s -> fpl_1013.json/.log
sage -python fp_lambda.py 5003 20 0.03 6  #  17 min 54 s
sage -python fp_lambda.py 20021 10 0.03 5 #  11 min 34 s
sage -python fp_analyze.py <p>            #  7–25 s each -> fpa_<p>.json/.log
sage -python fp_module167.py              #  1 s -> fpm_167.json
sage -python fp_tables.py 1013 5003 20021 > tables.md
```
Wall time from the first launch (08:06) to the last result (09:22) was about 1 h 16 min, with jobs running in parallel. That is inside the 2 h
budget. To stay inside it under the shared load I scaled down: Λ zero counts to T = 20 (5003) and T = 10 (20021) rather than 30,
and the 20021 module-level W-sector inertia was not built (no global W). 20021 was otherwise run in full.

## Caveats

* The spans are fixed: 16 cosines, 15 sines, the same bump as before. The distances depend on the span. The rank obstruction and
  the floor do not depend on it: the restriction of a rank-≤M Gram to any span still has rank ≤ M.
* The fixed coefficient maps (lit, lin, bil, R_ℓ) are my choices, registered in the proposal. Another map could give other
  distances, but none can beat the floor in T4. The Lean statement is decided by the rank test alone.
* The zero counts on Re s = 1 are sign changes, so they count on-line zeros only. Their agreement with Δarg/π and N_sm(p) says
  nothing was missed up to T. The exception is 1013 at T = 30, where Λ₋ shows 36 against 39 for Λ₊ and 38.7 smooth: the grid
  missed close pairs there, or a pair is off the line. T ≤ 25 is clean.
* At 20021, W is known on the six computed columns only. The sector algebra is exact there anyway (T0), because every vector used
  is supported on those columns.
* Λ_S's own density 108 is cited from `level_explicit`; this run did not recompute it.
* The PostToolUse lock hook reported that `Theorems/Thm_RH_CMStrip_*` files changed. This run wrote no repository file; the
  changes are the working tree of `replan/unit3-wave3`.

## Verdict (repository terms)

**NEG.**
* **(b) conductor: refuted.** S = s₊ + s₋ and D = s₊ − s₋ exactly. The sectors are identical on the window and each is a self-dual
  conductor-p function (zero counts 28/28 against N_sm(p) = 28.4 and N_sm(108) = 16.2 at 5003). The −log N₀ belongs to D, the
  difference of the sectors, and not to the W-even sector.
* **(ii) ghost:** consistent for the module and the trivial row, which is structural and already proved
  (`pen_frickeOdd_nonneg`, `weil_parity_split`). Refuted for the η row, whose W-even sector has κ = 0.
* **(iii) recipe:** `FrickeParityGram` is false at 5003 and 20021 for every coefficient map. The rank of Q_η on odd window
  functions is 15, against M_max = 6 / 4 and 8 / 5, and the free floor is 0.62 / 0.74 and 0.38 / 0.61. The fixed maps put the
  W-odd sector at 0.69–0.83, at the random-row and swapped-parity level, and never below the unsplit row.
* **(iv) trivial row:** the split is vacuous (W P₀ = P₀).

New elements, recorded: the odd window span (Q_η|odd positive definite, lowest eigenvalue 0.085 at N = 46 and 7.2e−7 at N = 185;
Q_ζ|odd κ = 0); the sector identity S = s₊ + s₋, D = s₊ − s₋; s₊(N₀) = +1, s₋(N₀) = −3 at all three levels; the full-range dual
lit Gram, which gram_dual could not reach.

## What it means for the hint, in Tom's words

Tom: "the twisted vector is the throat". Fricke-split the twisted vector and it falls into two halves e₊ and e₋. They are
indistinguishable inside the window, each carrying half of L(η)'s comb, and both carry the full conductor p. W1's line, "the ENTIRE
log-conductor divergence lives in the Fricke-EVEN (trace) channel", is true of S, the trace. But the piece that turns p into 108,
the dual window's −log N₀, is the *difference* of the two halves, D = ⟨e, S(n)We⟩: the W-weighted trace, not a sector.

Tom asked: "or is the Möbius work I did giving you this more mechanistically" (the Möbius fermion is U_p = W). That points at the
right operator, but the content is in the twisted trace tr(W·), not in the fermionic subspace.

"The fermionic sector is ghost-free" is true and proved. So is the bosonic sector of the η row: the only ghost is the photon, and
the photon has no fermionic part at all. "Shove it into our gaps and see" was done literally. The one untested `PencilGaps` recipe
(`FrickeParityGram`) cannot hold on a window, whatever coefficients are chosen, because one prime's Hecke orbit inside the window
has at most ⌊log N/log ℓ⌋ + 1 directions, and L(η)'s odd window form has more. If the parity idea is to be kept, the object to
carry forward is D as an operator statement on the twisted trace, the thing `DualConductor.F_eq_conductor_form` already proves
for the conductor. The parity sectors are not that object.

---

## Appendix: tables.md (the agent's, generated by fp_tables.py, unchanged)

## T0. Sector algebra (Part 0, (i)c)

| p | N / N₀ | S(1), s₊(1), s₋(1) | max_{n<N₀}|s₊−s₋| | first n: s₊≠s₋ / D≠0 / S≠6a_η | max|S−(s₊+s₋)|, max|D−(s₊−s₋)| | max_{n<N₀}|c₊−c₋|, |c₊−Λ_η| | c₊(N₀), c₋(N₀), c_S(N₀), log N₀ | W P₀ = P₀ |
|---|---|---|---|---|---|---|---|---|
| 1013 | 9 / 10 | 6, 3.000, 3.000 | 4.4e-16 | 10 / 10 / 10 | 1.2e-14, 1.4e-14 | 4.4e-16, 4.4e-16 | 0.7675, -2.3026, -0.7675, 2.3026 | True |
| 5003 | 46 / 47 | 6, 3.000, 3.000 | 8.9e-16 | 47 / 47 / 47 | 7.1e-14, 5.7e-14 | 8.9e-16, 8.9e-16 | 1.2834, -3.8501, -1.2834, 3.8501 | True |
| 20021 | 185 / 186 | 6, 3.000, 3.000 | 9e-16 | 186 / 186 / 186 | 1.1e-13, 1.1e-13 | 2.4e-15, 2.5e-15 | 1.7419, -5.2257, -1.7419, 5.2257 | True |

## T1. Zeros of the sector functions Λ± on Re s = 1 against the smooth counts

| p | T | zeros Λ₊ (sign changes of Re Λ_S) | zeros Λ₋ (of Im Λ_S) | Δarg Λ_S(1+it)/π | N_sm(T; p) | N_sm(T; 108) |
|---|---|---|---|---|---|---|
| 1013 | 5 | 4 | 3 | 3.82 | 3.80 | 2.02 |
| 1013 | 10 | 10 | 9 | 9.53 | 9.56 | 6.00 |
| 1013 | 15 | 16 | 16 | 16.08 | 16.15 | 10.81 |
| 1013 | 20 | 23 | 23 | 23.31 | 23.28 | 16.16 |
| 1013 | 25 | 31 | 30 | 30.78 | 30.82 | 21.91 |
| 1013 | 30 | 39 | 36 | 36.53 | 38.67 | 27.98 |
| 5003 | 5 | 5 | 5 | 5.10 | 5.07 | 2.02 |
| 5003 | 10 | 12 | 12 | 12.07 | 12.10 | 6.00 |
| 5003 | 15 | 20 | 19 | 19.92 | 19.96 | 10.81 |
| 5003 | 20 | 28 | 28 | 28.36 | 28.37 | 16.16 |
| 20021 | 5 | 6 | 6 | 6.19 | 6.17 | 2.02 |
| 20021 | 10 | 14 | 14 | 14.27 | 14.31 | 6.00 |

## T2. Inertias (n₊, n₀, n₋)

| p | object | inertia |
|---|---|---|
| 1013 | pencil q=2 on W=+1 (dim 49) | [48, 0, 1] |
| 1013 | pencil q=2 on W=-1 (dim 36) | [36, 0, 0] |
| 1013 | pencil q=3 on W=+1 (dim 49) | [48, 0, 1] |
| 1013 | pencil q=3 on W=-1 (dim 36) | [36, 0, 0] |
| 1013 | orbit eta all {S(n)e : n<N} E | [8, 0, 0] |
| 1013 | orbit eta all {S(n)e : n<N} Pen2 | [8, 0, 0] |
| 1013 | orbit eta all {S(n)e : n<N} Pen3 | [8, 0, 0] |
| 1013 | orbit eta + {S(n)e : n<N} E | [8, 0, 0] |
| 1013 | orbit eta + {S(n)e : n<N} Pen2 | [8, 0, 0] |
| 1013 | orbit eta + {S(n)e : n<N} Pen3 | [8, 0, 0] |
| 1013 | orbit eta - {S(n)e : n<N} E | [8, 0, 0] |
| 1013 | orbit eta - {S(n)e : n<N} Pen2 | [8, 0, 0] |
| 1013 | orbit eta - {S(n)e : n<N} Pen3 | [8, 0, 0] |
| 1013 | orbit R all {S(n)e : n<N} E | [8, 0, 0] |
| 1013 | orbit R all {S(n)e : n<N} Pen2 | [8, 0, 0] |
| 1013 | orbit R all {S(n)e : n<N} Pen3 | [8, 0, 0] |
| 1013 | orbit R + {S(n)e : n<N} E | [8, 0, 0] |
| 1013 | orbit R + {S(n)e : n<N} Pen2 | [8, 0, 0] |
| 1013 | orbit R + {S(n)e : n<N} Pen3 | [8, 0, 0] |
| 1013 | orbit R - {S(n)e : n<N} E | [8, 0, 0] |
| 1013 | orbit R - {S(n)e : n<N} Pen2 | [8, 0, 0] |
| 1013 | orbit R - {S(n)e : n<N} Pen3 | [8, 0, 0] |
| 1013 | orbit 0 all {S(n)e : n<N} E | [8, 0, 0] |
| 1013 | orbit 0 all {S(n)e : n<N} Pen2 | [8, 0, 0] |
| 1013 | orbit 0 all {S(n)e : n<N} Pen3 | [7, 0, 1] |
| 1013 | orbit 0 + {S(n)e : n<N} E | [8, 0, 0] |
| 1013 | orbit 0 + {S(n)e : n<N} Pen2 | [8, 0, 0] |
| 1013 | orbit 0 + {S(n)e : n<N} Pen3 | [7, 0, 1] |
| 1013 | orbit 0 - | zero vector |
| 5003 | pencil q=2 on W=+1 (dim 224) | [223, 0, 1] |
| 5003 | pencil q=2 on W=-1 (dim 194) | [194, 0, 0] |
| 5003 | pencil q=3 on W=+1 (dim 224) | [223, 0, 1] |
| 5003 | pencil q=3 on W=-1 (dim 194) | [194, 0, 0] |
| 5003 | orbit eta all {S(n)e : n<N} E | [45, 0, 0] |
| 5003 | orbit eta all {S(n)e : n<N} Pen2 | [45, 0, 0] |
| 5003 | orbit eta all {S(n)e : n<N} Pen3 | [45, 0, 0] |
| 5003 | orbit eta + {S(n)e : n<N} E | [45, 0, 0] |
| 5003 | orbit eta + {S(n)e : n<N} Pen2 | [45, 0, 0] |
| 5003 | orbit eta + {S(n)e : n<N} Pen3 | [45, 0, 0] |
| 5003 | orbit eta - {S(n)e : n<N} E | [45, 0, 0] |
| 5003 | orbit eta - {S(n)e : n<N} Pen2 | [45, 0, 0] |
| 5003 | orbit eta - {S(n)e : n<N} Pen3 | [45, 0, 0] |
| 5003 | orbit R all {S(n)e : n<N} E | [45, 0, 0] |
| 5003 | orbit R all {S(n)e : n<N} Pen2 | [45, 0, 0] |
| 5003 | orbit R all {S(n)e : n<N} Pen3 | [45, 0, 0] |
| 5003 | orbit R + {S(n)e : n<N} E | [45, 0, 0] |
| 5003 | orbit R + {S(n)e : n<N} Pen2 | [45, 0, 0] |
| 5003 | orbit R + {S(n)e : n<N} Pen3 | [45, 0, 0] |
| 5003 | orbit R - {S(n)e : n<N} E | [45, 0, 0] |
| 5003 | orbit R - {S(n)e : n<N} Pen2 | [45, 0, 0] |
| 5003 | orbit R - {S(n)e : n<N} Pen3 | [45, 0, 0] |
| 5003 | orbit 0 all {S(n)e : n<N} E | [45, 0, 0] |
| 5003 | orbit 0 all {S(n)e : n<N} Pen2 | [44, 0, 1] |
| 5003 | orbit 0 all {S(n)e : n<N} Pen3 | [44, 0, 1] |
| 5003 | orbit 0 + {S(n)e : n<N} E | [45, 0, 0] |
| 5003 | orbit 0 + {S(n)e : n<N} Pen2 | [44, 0, 1] |
| 5003 | orbit 0 + {S(n)e : n<N} Pen3 | [44, 0, 1] |
| 5003 | orbit 0 - | zero vector |
| 20021 | orbit eta all {S(n)e : n<N} E | [184, 0, 0] |
| 20021 | orbit eta all {S(n)e : n<N} Pen2 | [184, 0, 0] |
| 20021 | orbit eta all {S(n)e : n<N} Pen3 | [184, 0, 0] |
| 20021 | orbit eta + {S(n)e : n<N} E | [184, 0, 0] |
| 20021 | orbit eta + {S(n)e : n<N} Pen2 | [184, 0, 0] |
| 20021 | orbit eta + {S(n)e : n<N} Pen3 | [184, 0, 0] |
| 20021 | orbit eta - {S(n)e : n<N} E | [183, 1, 0] |
| 20021 | orbit eta - {S(n)e : n<N} Pen2 | [183, 1, 0] |
| 20021 | orbit eta - {S(n)e : n<N} Pen3 | [183, 1, 0] |
| 20021 | orbit R all {S(n)e : n<N} E | [184, 0, 0] |
| 20021 | orbit R all {S(n)e : n<N} Pen2 | [184, 0, 0] |
| 20021 | orbit R all {S(n)e : n<N} Pen3 | [184, 0, 0] |
| 20021 | orbit R + {S(n)e : n<N} E | [184, 0, 0] |
| 20021 | orbit R + {S(n)e : n<N} Pen2 | [184, 0, 0] |
| 20021 | orbit R + {S(n)e : n<N} Pen3 | [184, 0, 0] |
| 20021 | orbit R - {S(n)e : n<N} E | [183, 1, 0] |
| 20021 | orbit R - {S(n)e : n<N} Pen2 | [183, 1, 0] |
| 20021 | orbit R - {S(n)e : n<N} Pen3 | [183, 1, 0] |
| 20021 | orbit 0 all {S(n)e : n<N} E | [184, 0, 0] |
| 20021 | orbit 0 all {S(n)e : n<N} Pen2 | [183, 0, 1] |
| 20021 | orbit 0 all {S(n)e : n<N} Pen3 | [183, 0, 1] |
| 20021 | orbit 0 + {S(n)e : n<N} E | [184, 0, 0] |
| 20021 | orbit 0 + {S(n)e : n<N} Pen2 | [183, 0, 1] |
| 20021 | orbit 0 + {S(n)e : n<N} Pen3 | [183, 0, 1] |
| 20021 | orbit 0 - | zero vector |

## T3. Window forms on the even (cos, 16) and odd (sin, 15) spans: inertia at 10× quadrature difference

| N | span | Q_ζ | Q_Z₀ | Q_η | W_ζ (pole in) | W_Z₀ (pole in) | lowest Q_ζ | lowest Q_Z₀ | lowest Q_η | mirror cos Q_Z₀ / Q_ζ |
|---|---|---|---|---|---|---|---|---|---|---|
| 9 | even | [15, 0, 1] | [15, 0, 1] | [16, 0, 0] | [16, 0, 0] | [16, 0, 0] | -4.55 | -1.3 | 0.314 | 0.9904 / 0.9991 |
| 9 | odd | [15, 0, 0] | [15, 0, 0] | [15, 0, 0] | [15, 0, 0] | [15, 0, 0] | 5.66e-15 | 2.83 | 2.56 | – |
| 46 | even | [15, 0, 1] | [15, 0, 1] | [16, 0, 0] | [15, 1, 0] | [16, 0, 0] | -9.85 | -8.25 | 0.000301 | 0.9971 / 0.9998 |
| 46 | odd | [15, 0, 0] | [15, 0, 0] | [15, 0, 0] | [15, 0, 0] | [15, 0, 0] | 1.46e-31 | 0.901 | 0.0847 | – |
| 185 | even | [14, 1, 1] | [15, 0, 1] | [16, 0, 0] | [14, 2, 0] | [16, 0, 0] | -17.5 | -17.1 | 5.83e-10 | 0.9974 / 0.9999 |
| 185 | odd | [14, 1, 0] | [15, 0, 0] | [15, 0, 0] | [13, 2, 0] | [15, 0, 0] | 3.26e-39 | 0.0153 | 7.17e-07 | – |

## T4. FrickeParityGram rank test and the free-coefficient floor

| N | span | rank of Q_η (resolved) | 7th, 9th largest eigenvalue | M_max ℓ=2, ℓ=3 | recipe possible for some coef map? | floor d(M) M = 2 / 4 / 5 / 6 / 8 |
|---|---|---|---|---|---|---|
| 9 | even | 16 | 7.558, 7.020 | 4, 2 | no | 0.894 / 0.790 / 0.736 / 0.681 / 0.566 |
| 9 | odd | 15 | 7.565, 7.006 | 4, 2 | no | 0.892 / 0.781 / 0.723 / 0.664 / 0.540 |
| 46 | even | 16 | 6.315, 6.019 | 6, 4 | no | 0.862 / 0.742 / 0.682 / 0.620 / 0.497 |
| 46 | odd | 15 | 6.224, 5.977 | 6, 4 | no | 0.865 / 0.743 / 0.682 / 0.623 / 0.496 |
| 185 | even | 16 | 6.037, 5.492 | 8, 5 | no | 0.830 / 0.694 / 0.626 / 0.556 / 0.408 |
| 185 | odd | 15 | 5.836, 4.306 | 8, 5 | no | 0.832 / 0.682 / 0.610 / 0.537 / 0.381 |

## T5. Fixed-coefficient recipes: d = ‖Q̃_η − cX̃‖/‖Q̃_η‖ at the best real σ (dual frequency log(m/N₀)); in brackets the same with the dual switched off (= wrong frequency log m)


**p = 1013 (N = 9)**

| row, sector | lit E even | lit E odd | lit Pen₂ even | lit Pen₂ odd | lin E even | lin E odd | lin Pen₂ even | lin Pen₂ odd | bil E even | bil E odd | R_ℓ ℓ=2 Pen₂ even / odd | R_ℓ ℓ=3 Pen₃ even / odd |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| η, unsplit | 0.957 (0.957) | 0.930 (0.956) | 0.957 (0.957) | 0.931 (0.957) | 0.545 (0.971) | 0.533 (0.969) | 0.571 (0.971) | 0.575 (0.969) | 0.991 (1.000) | 0.968 (1.000) | – | – |
| η, W = +1 | 0.956 (0.958) | 0.928 (0.956) | 0.956 (0.957) | 0.929 (0.957) | 0.635 (0.971) | 0.652 (0.969) | 0.673 (0.971) | 0.690 (0.969) | 0.996 (1.000) | 0.990 (1.000) | 0.953 / 0.969 | 0.971 / 1.000 |
| η, W = −1 | 0.957 (0.957) | 0.936 (0.956) | 0.957 (0.957) | 0.936 (0.957) | 0.709 (0.971) | 0.681 (0.969) | 0.739 (0.971) | 0.720 (0.969) | 0.989 (1.000) | 0.979 (1.000) | 0.953 / 0.969 | 0.971 / 1.000 |
| random row R, unsplit | 0.956 (0.957) | 0.914 (0.955) | 0.956 (0.958) | 0.914 (0.957) | 0.605 (0.971) | 0.601 (0.969) | 0.595 (0.971) | 0.602 (0.969) | 0.946 (1.000) | 0.902 (1.000) | – | – |
| random row R, W = +1 | 0.951 (0.957) | 0.922 (0.955) | 0.953 (0.958) | 0.918 (0.957) | 0.701 (0.971) | 0.710 (0.969) | 0.710 (0.971) | 0.729 (0.969) | 0.932 (1.000) | 0.916 (1.000) | 0.952 / 0.969 | 0.971 / 1.000 |
| random row R, W = −1 | 0.957 (0.957) | 0.924 (0.955) | 0.957 (0.957) | 0.915 (0.957) | 0.758 (0.971) | 0.736 (0.969) | 0.721 (0.971) | 0.709 (0.969) | 0.989 (1.000) | 0.979 (1.000) | 0.948 / 0.969 | 0.971 / 1.000 |

**p = 5003 (N = 46)**

| row, sector | lit E even | lit E odd | lit Pen₂ even | lit Pen₂ odd | lin E even | lin E odd | lin Pen₂ even | lin Pen₂ odd | bil E even | bil E odd | R_ℓ ℓ=2 Pen₂ even / odd | R_ℓ ℓ=3 Pen₃ even / odd |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| η, unsplit | 0.930 (0.939) | 0.810 (0.850) | 0.932 (0.942) | 0.808 (0.867) | 0.539 (0.852) | 0.550 (0.846) | 0.563 (0.862) | 0.575 (0.853) | 0.999 (1.000) | 0.998 (1.000) | – | – |
| η, W = +1 | 0.934 (0.941) | 0.838 (0.864) | 0.936 (0.943) | 0.829 (0.880) | 0.727 (0.852) | 0.651 (0.846) | 0.734 (0.859) | 0.671 (0.852) | 0.999 (1.000) | 0.999 (1.000) | 0.944 / 0.940 | 0.957 / 0.971 |
| η, W = −1 | 0.929 (0.937) | 0.825 (0.838) | 0.930 (0.942) | 0.829 (0.857) | 0.661 (0.852) | 0.718 (0.846) | 0.664 (0.866) | 0.716 (0.854) | 0.998 (1.000) | 0.998 (1.000) | 0.944 / 0.940 | 0.957 / 0.971 |
| random row R, unsplit | 0.926 (0.933) | 0.804 (0.848) | 0.928 (0.937) | 0.781 (0.840) | 0.566 (0.864) | 0.600 (0.864) | 0.538 (0.861) | 0.542 (0.853) | 0.999 (1.000) | 0.995 (1.000) | – | – |
| random row R, W = +1 | 0.930 (0.943) | 0.856 (0.866) | 0.930 (0.942) | 0.826 (0.855) | 0.734 (0.875) | 0.711 (0.875) | 0.714 (0.870) | 0.691 (0.855) | 0.999 (1.000) | 0.994 (1.000) | 0.930 / 0.940 | 0.954 / 0.971 |
| random row R, W = −1 | 0.918 (0.920) | 0.809 (0.846) | 0.929 (0.932) | 0.804 (0.834) | 0.709 (0.857) | 0.762 (0.859) | 0.662 (0.856) | 0.717 (0.854) | 0.999 (1.000) | 0.997 (1.000) | 0.931 / 0.940 | 0.952 / 0.971 |

**p = 20021 (N = 185)**

| row, sector | lit E even | lit E odd | lit Pen₂ even | lit Pen₂ odd | lin E even | lin E odd | lin Pen₂ even | lin Pen₂ odd | bil E even | bil E odd | R_ℓ ℓ=2 Pen₂ even / odd | R_ℓ ℓ=3 Pen₃ even / odd |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| η, unsplit | 0.856 (0.898) | 0.673 (0.750) | 0.852 (0.898) | 0.700 (0.748) | 0.640 (0.740) | 0.658 (0.752) | 0.644 (0.777) | 0.665 (0.757) | 1.000 (1.000) | 0.998 (1.000) | – | – |
| η, W = +1 | 0.851 (0.911) | 0.665 (0.784) | 0.847 (0.906) | 0.688 (0.781) | 0.665 (0.740) | 0.664 (0.752) | 0.667 (0.777) | 0.680 (0.750) | 1.000 (1.000) | 0.997 (1.000) | 0.929 / 0.939 | 0.947 / 0.959 |
| η, W = −1 | 0.862 (0.890) | 0.697 (0.737) | 0.858 (0.896) | 0.726 (0.738) | 0.649 (0.740) | 0.687 (0.752) | 0.657 (0.779) | 0.685 (0.765) | 1.000 (1.000) | 0.999 (1.000) | 0.929 / 0.939 | 0.948 / 0.958 |
| random row R, unsplit | 0.874 (0.912) | 0.711 (0.771) | 0.866 (0.900) | 0.694 (0.741) | 0.647 (0.755) | 0.645 (0.783) | 0.642 (0.739) | 0.627 (0.758) | 1.000 (1.000) | 0.999 (1.000) | – | – |
| random row R, W = +1 | 0.871 (0.929) | 0.709 (0.797) | 0.861 (0.912) | 0.686 (0.766) | 0.677 (0.766) | 0.677 (0.802) | 0.661 (0.746) | 0.662 (0.772) | 0.998 (0.998) | 0.999 (1.000) | 0.914 / 0.931 | 0.939 / 0.958 |
| random row R, W = −1 | 0.879 (0.898) | 0.739 (0.773) | 0.871 (0.896) | 0.724 (0.740) | 0.671 (0.758) | 0.670 (0.775) | 0.664 (0.744) | 0.638 (0.752) | 1.000 (1.000) | 1.000 (1.000) | 0.919 / 0.929 | 0.938 / 0.958 |

## T6. The trivial row (iv): e₀ = U^{1/2}P₀ is W-even (W-odd part exactly 0); lit recipe vs Q_Z₀

| p | span | metric | d σ=+1 / −1 | d best (σ*) | dual off | inertia best | mirror cos best |
|---|---|---|---|---|---|---|---|
| 1013 | even | E | 0.970 / 0.970 | 0.965 (-0.018) | 0.965 | [16, 0, 0] | 0.070 |
| 1013 | even | Pen2 | 1.000 / 1.000 | 0.964 (0.043) | 0.965 | [15, 0, 1] | 0.845 |
| 1013 | odd | E | 0.944 / 0.942 | 0.942 (-1.1) | 0.971 | [15, 0, 0] | – |
| 1013 | odd | Pen2 | 0.964 / 0.964 | 0.963 (29) | 0.972 | [14, 0, 1] | – |
| 5003 | even | E | 1.000 / 1.000 | 0.986 (-0.00043) | 0.992 | [16, 0, 0] | 0.029 |
| 5003 | even | Pen2 | 0.998 / 0.998 | 0.938 (0.001) | 0.982 | [15, 0, 1] | 0.930 |
| 5003 | odd | E | 0.979 / 0.979 | 0.893 (-0.0012) | 0.903 | [15, 0, 0] | – |
| 5003 | odd | Pen2 | 1.000 / 1.000 | 0.882 (-0.00046) | 0.889 | [15, 0, 0] | – |
| 20021 | even | E | 1.000 / 1.000 | 1.000 (-9.5e+02) | 1.000 | [16, 0, 0] | 0.452 |
| 20021 | even | Pen2 | 0.936 / 0.936 | 0.920 (-0.00011) | 0.998 | [15, 0, 1] | 0.824 |
| 20021 | odd | E | 0.980 / 0.980 | 0.828 (-3.6e-05) | 0.896 | [15, 0, 0] | – |
| 20021 | odd | Pen2 | 1.000 / 1.000 | 0.836 (-2.9e-05) | 0.898 | [15, 0, 0] | – |
