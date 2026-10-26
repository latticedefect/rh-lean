VERDICT: negative
identity: holds (TEST), with one sign corrected: the Brandt W = B(p) has eigenvalue +eps_f on a newform, so Lambda_S(s) = +Lambda_D(2 - s) with D as Sage stores it (the Lean's minus is D_Lean = -D)

The VERDICT line is for the hint readings the run was built to test: "each colour of the colour-balanced split has L(eta)'s zeros, zeros moving to 1/2" (sector zeros at 1/2 + i gamma_eta; hints H14 / H10 / H6) and "a positive combination with one root number is Davenport-Heilbronn above the front" (H42, LIVE_PROOF 0.4 item 3): both refuted in the range tried (every sector zero in 0 < Re s < 2, 0 < Im s <= 40 is on Re s = 1, at all five levels). The second line is the other half: the sector identity of the derivation holds in exact arithmetic at 167 and 1013 and numerically at 5003 to 50021, with the one sign corrected. Interlacing (Hermite-Biehler) holds but is generic for photon-free Brandt vectors, and the squeezed signal matches the TIGHTEN rates for both sectors without either sector's signal being 1/L(eta)'s.

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **Identity: TEST, sign corrected.** S = Sum_f w_f lambda_f with w_f >= 0, Eisenstein weight 0, Sum w_f = 6; D = Sum_f w_f a_f^W lambda_f; S = S+ + S-, D = S+ - S-. The eigenvalue of the Brandt W = B(p) on each newform is a_p = -w_p = **+eps_f**, not -eps_f (exact match to Sage's modular symbols at 167 and 1013; measured sector functional equations at all five levels: Lambda+ even, Lambda- odd). So **Lambda_S(s) = +Lambda_D(2 - s)** with D as Sage stores it; the minus in the Lean (`completed_swap`) and in the derivation corresponds to **D_Lean = -D**: the Lean is not wrong, the convention differs. The forced central zero is in the W = -1 sector (eps = -1): Lambda-(1) = 0 to machine zero at every level.
- **Gross weights.** Gross's trivial row (the W-fixed vector e_D) has weight exactly 0 on the W = -1 forms (the L(f,1) = 0 forms): 0 exactly at 167 and 1013, 3.4e-24 at 5003. The eta row is photon-free, w_f >= 0, Sum w_f = 6, with mass **3 / 3** on the W = +1 / W = -1 forms (automatic: D(1) = <P_eta, W P_eta> = 1 + omega + omega^2 = 0). S+ = S- = 3 a_eta(n) for n <= N (n < N + 1) at all five levels. On Re s = 1: **Lambda+ = Re Lambda_S and Lambda- = i Im Lambda_S**, the unnamed pair (A, B) of `forward_zeros` (65/74/80 zeros each).
- **(A) NEG: no sector zero at 1/2 + i gamma_eta or at 1 + i gamma_eta.** Every sector zero in 0 < Re s < 2, 0 < Im s <= 40 is ON Re s = 1 at all five levels: 44/43, 55/55, 65/65, 74/74, 80/80 (against L(eta)'s 41). The sector zeros are pinned to L(eta)'s phase on the 1-line (the zeros of the real / imaginary part of 6 Gamma(1+it)(sqrt p/2pi)^(1+it) L(eta, 1+it)) up to a sector front that grows with p (first deviation above 1e-6, Lambda+ / Lambda-: 5003 0.69 / 5.77; 20021 6.50 / 19.11; 50021 14.5 / 38.3; 1013 off by 4e-3 at the first zero; 167 none).
- **(B) Interlacing of A(t) = Lambda+(1+it), B(t) = Lambda-(1+it)/i on (0, 40]** fails only at 167 (12 failures), exactly bracketing the 6 zeros of Lambda_S with Re >= 1; zero failures at 1013, 5003, 20021, 50021. No failure at the collided Xi_p pairs (11.25 / 11.33 at 5003, 15.70 / 15.86 at 20021). Random photon-free controls also interlace (5003: 4 of 4; at 1013 they fail on 4 of 7 supports, always at a zero of their own Lambda_S right of the line), so Hermite-Biehler is generic, not a window effect; what the eta window does is keep Lambda_S's zeros off the line (max Re 0.903 against controls 0.946-1.031 at 1013; 0.716 against 0.888-0.953 at 5003).
- **(C) Rate only.** The sectors reproduce the TIGHTEN exponents (0.255 / 0.337 / 0.407 / 0.468 for the row at N = 9, 46, 185, 463) in rate, but neither sector's squeezed signal is 1/L(eta)'s (median relative deviation 0.6-1.6 at every level, not shrinking with p); only the balanced sum converges (0.44, 0.38, 0.087, 0.0026). The sector zeros are not resolved in T (|rho| <= 0.11 for N >= 46).
- **(D) Controls.** The trivial row is W-fixed: one sector, Lambda- = 0, all zeros on the line. 17 random photon-free vectors (1 + 12 + 4 distinct at 167 / 1013 / 5003): every sector has all zeros on Re s = 1. The structural claim "a positive combination with one root number is Davenport-Heilbronn above the front" is **NEG up to t = 40 across 44 sectors** (2 eta sectors x 5 levels + 34 control sectors). If DH zeros exist for these sectors they lie above t = 40.
- **Observation, untested (H58).** At 167 the eta vector puts exactly half its mass on the golden pair (the eps = -1 sector, dimension 2), with weights (3/2)(1 +- 1/sqrt 5) = 2.1708, 0.8292; Gross's e_D puts 0 there. Recorded as it appeared; no test was made of it.

## Meaning for the hints (the agent's section 8 below has the full text; register entries in dag/plans/2026-10-26_hints_register.md)
- **"Its the photon.. it perfectly colour balanced" (H14): exact and structural.** The two colours (the W = +1 and W = -1 root-number sectors) carry equal mass (3 / 3) and equal Hecke moments on the whole window (S+ = S- = 3 a_eta), and on the level's own line they are the **real and imaginary parts of one function**, Lambda_S(1 + it). L(eta)'s zeros are **produced by the balanced sum and carried by neither colour**: each colour has all its zeros on Re s = 1 with the conductor-p count; the sum has L(eta)'s zeros (pinned at 1/2 + i gamma_eta inside the front) and L(eta)'s squeezed signal.
- **"zeros moving to 1/2" (H10) is a property of the sum, not of a sector.** The colours' zeros stay on Re s = 1 and only move along it, toward the phase points of L(eta). The collided pairs belong to Xi_p and leave no mark on the sectors.
- **Hermite-Biehler (H2, H5)** across the level's line is the interlacing of the two colours; it is generic for photon-free Brandt vectors at these heights and fails only where a zero of Lambda_S crosses the line. It does not distinguish the CM row; the pinning does.
- **H6, H31, H7** (where they vanish; the 1/L work; complex time) pass to the sectors on the window (mu+ = mu- = mu_L for n < N + 1) and the un-hidden exponent climbs at one rate for both colours, but only the balanced row's signal is 1/L(eta)'s.
- **H42 / LIVE_PROOF 0.4 item 3 (Gross-Waldspurger, one root number):** the weights are nonnegative and Gross's e_D has weight 0 on every eps = -1 form (now with exact numbers at 167, 1013 and 5003); but the eta row's own mass is 3 / 3 over the two root numbers, so "a positive combination with a common sign" holds for e_D and not for the eta row, and the "Davenport-Heilbronn shape" is NEG for the one-root-number sectors to t = 40.
- **H35 (Fricke parity):** for W = B(p) the Fricke-odd sector (W = -1) is the eps = -1 sector (Atkin-Lehner eigenvalue w_p = +1 on those forms). Equal mass and equal conductor-p zero counts in both sectors were measured; the `FrickeParityGram` recipe and the explicit-formula conductor channels were not evaluated.

## Packaging notes (not part of the agent's text)
- **What was and was not rerun at packaging.** Only part 0, the exact identity: `compute/sage/sector_split.sage` was executed from the repository root at p = 167 and 1013 (output to a scratch folder) and gives `ss_exact_<p>.json` equal to the agent's except the `seconds` field, a log equal except timings and one added line, and `rows_<p>.npz` byte-identical (sha256 in RUN.md). Its verdict rule returns "holds" and "sign W = a_p = -w_p = +eps_f: True" at both levels. Parts (A) to (D) were **not** rerun: the numbers below are the agent's, from the run of 2026-10-26 08:36 to 09:14 EDT; the scripts are copied unchanged into `compute/sage/sector_split/`.
- **Where things are.** json: `data/` (`ss_exact_<p>.json` p = 167, 1013; `eigen_<p>.json` 167, 1013, 5003; `zeros_<p>.json` and `signal_<p>.json` all five levels; `front.json`; `ctrl_<p>.json` and `ctrlz_<p>.json` 1013, 5003). The agent's `ss_exact.sage` is the body of the driver; `ss_leta.sage`, `ss_control.sage` and the `ss_*.py` scripts are in `compute/sage/sector_split/`. Logs: `log.txt`. Tables: the appendix below and `tables.md`. The `.npz` files are gitignored and listed in RUN.md.
- **The 5003 / 20021 / 50021 rows were read from new-physics, not copied** (paths in RUN.md and in `compute/sage/sector_split/README.md`). At 20021 and 50021 W is not cached; the dual D is the A-independence choice of `rows_afe.sage`, confirmed here only through the sector functional-equation signs.
- **No Sage modular-symbols match at p >= 5003** (the modular-symbols space is too large; the match is exact at 167 and 1013 and rests at larger p on the same theorem, Jacquet-Langlands B(p) <-> T_p = U_p, and on the measured functional-equation signs). Controls stop at 5003 because no W is cached at 20021.
- **Precision.** The grids and zero lists use the float64 rotated-split quadrature (`fz_common.QR`), checked against the mpmath incomplete-Gamma split (dps 30 + height) to <= 2.5e-13 at 6 points per sector (`qrcheck.log` in log.txt); mpmath was used for the functional-equation signs and the spot checks, not for every grid point. Exact (Q, Q(omega)) at 167 and 1013 for the Hecke decomposition and the W-signs; float64 eigenbasis at 5003.
- **The one sign the agent corrected.** The derivation handed to the agent had eps_f = -a_f^W; the agent's pre-run prior (proposal.md section 1, claim 3) was a_f^W = +eps_f, and the run confirms the prior. The proposal.md in this folder is the agent's, copied as written before any run (file mtime 2026-10-26 08:36).
- Wall time: about 40 minutes of compute on a shared machine at load about 50 (the agent's count; per script in section 6 below), far under the proposal's 2 h budget.
- Scope notes: the proposal made 20021, 50021 and the 5003 control conditional on cost; all three were run. The 5003 control used 3 seeds (3 supports, NMAX 8000), the 1013 control 6 seeds (7 supports with the 4-class vector, NMAX 4000), 167 only the 4-class vector of part 0.

---

## The agent's report
(The agent's RESULTS.md, 2026-10-26 09:17 EDT, with its title and file pointers kept as written; its section 0 follows, then sections 1 to 8. Sections are numbered as the agent numbered them.)

# exp_sector_split -- RESULTS (agent's text)

The η row of the Brandt level split by the Fricke involution W into its two root-number sectors; the proposal
(`proposal.md`) was written before any run. Scripts, logs and json are in this folder; every number names its file.
Tables in full: `tables.md` (`ss_tables.py`). Levels: 167, 1013 (theta rows built here to n = 16000), 5003, 20021,
50021 (rows read from `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_<p>.npz`, read-only; the
repo copy of `brandt_rows/` has no npz). W at 167/1013: `hecke_matrix(p)`; at 5003: the cached left-order pairing
(`exp_hecke_generator/level_5003.npz`); at 20021/50021: the Frobenius-fixed cell of `rows_afe.sage`
(FIXCELL 2, 2), validated here by the sectors' functional equations.

## 0. Verdict

**Identity: TEST, with one sign corrected. The four-part test: NEG for the hint readings it was built to test;
(C) consistent but not in the way the hints say.** The identity holds line by line in exact arithmetic at
167 and 1013 and numerically at 5003–50021, except that the eigenvalue of the Brandt W = B(p) on a newform
is a_p = −w_p = **+ε_f**, not −ε_f. So the W = +1 sector has root number +1, Λ_S(s) = **+**Λ_D(2 − s) with D as
Sage stores it, and the central zero is forced in the W = −1 sector. On the level's line the two sectors are
exactly Re Λ_S(1 + it) and i·Im Λ_S(1 + it). (A) Neither sector has its low zeros at ½ + iγ_η. Each sector has
all its zeros in the box on Re s = 1 (none off the line at any level), with the conductor-p count. Below a sector
front that grows with p, the zeros sit exactly where the phase of Γ(1+it)(√p/2π)^{1+it}·L(η, 1+it) crosses
(π/2)ℤ. (B) The sectors interlace at 1013, 5003, 20021 and 50021 with no failure at all. At 167 (window N = 1)
there are 12 failures, all at the heights of the six zeros of Λ_S that lie to the right of Re s = 1. Nothing
fails at the collided-pair heights; those pairs belong to Ξ_p, a different function. Interlacing is not caused
by the window: random photon-free vectors also interlace at 5003 (4/4), and fail at 1013 on 4 of 7 supports,
always at a zero of their Λ_S right of the line. (C) The squeezed exponents of the two sectors climb at the same
rate (0.30/0.26 → 0.23/0.36 → 0.44/0.46 → 0.53/0.52 for N = 9, 46, 185, 463), but neither sector's signal is
1/L(η)'s. Their median relative deviation stays at 0.6–1.6 at every level. Only the balanced sum (the row)
converges to 1/L(η)'s signal (0.44 → 0.38 → 0.087 → 0.0026). (D) The trivial row is a single sector (S⁻ ≡ 0
exactly). The controls' sectors are again on the line, but their Λ_S zeros are not pinned (Re up to 0.95–1.03,
against 0.58–0.72 for η at N ≥ 46).

## 1. The identity, verified (`ss_exact.sage` → `ss_exact_<p>.{log,json}`; `ss_eigen.py` → `eigen_<p>.{log,json}`; FE: `zeros_<p>.log`)

Conventions: B(n) = Sage `hecke_matrix` acting on columns, ⟨x, y⟩ = x^T U⁻¹ ȳ (B(n) self-adjoint), x_η = U P_η,
P_η = Σ_k ω^k e_{x_k} on the sorted CM cells, W = B(p). Sectors x^± = ½(1 ± W)x_η, S^±(n) = ⟨x^±, B(n)x^±⟩.

| p | H | N | n₀ (first D ≠ 0) | W² = 1, WB_q = B_qW, W s.a. | photon weight ⟨𝟙, x_η⟩ | Gross mass W=+1 / W=−1 | cusp dims W=+1 / W=−1 | W = a_p = −w_p on every newform factor (Sage MS) | S⁺ = S⁻ = 3a_η for n < n₀ | trivial row (Gross's e_D) weight W=+1 / W=−1 | method |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 167 | 15 | 1 | 2 | True | 0 | 3 / 3 | 12 / 2 | True (2 factors) | True | 390/83 / **0** | exact ℚ, ℚ(ω) |
| 1013 | 85 | 9 | 10 | True | 0 | 3 / 3 | 48 / 36 | True (2 factors) | True | 1464/253 / **0** | exact ℚ, ℚ(ω) |
| 5003 | 418 | 46 | 47 | cache: W T_q = T_q W (q ≤ 43) | 1.3e−29 | 3.000000000000001 / 3.0 | 223 / 194 | not run (MS too large) | True (rows) | 5.956817 / 3.4e−24 | float64 eigenbasis (q ≤ 43); S^± = Σ_{W=±} w_f λ_f(n) on 1936 smooth n ≤ 7560: 2.7e−12 |
| 20021, 50021 | – | 185, 463 | 186, 464 | – | 0 (rows) | 3 / 3 (S^±(1)) | – | – | True (rows) | – | rows only; FE below |

Line by line:
1. **S = Σ_f w_f λ_f, w_f ≥ 0, no Eisenstein part, Σ w_f = 6. Holds.** Exact at 167, 1013: orbit weights
   w_A = ⟨Π_A x, Π_A x⟩ are rational and ≥ 0; the Eisenstein weight is 0; the sum is 6. At 167 and 1013 no
   cusp factor has zero weight. At 5003, 3 of 417 eigenforms have w_f < 1e−10. At 167 the golden pair (W = −1)
   carries w = (3/2)(1 ± 1/√5) = 2.1708, 0.8292 (`eigen_167.log`).
2. **D = Σ_f w_f a_f^W λ_f. Holds.** D = S⁺ − S⁻ and S = S⁺ + S⁻ exactly for n < 61 (167) and n < 31 (1013), from
   the full module. The theta rows match the full-module rows exactly on those ranges.
3. **ε_f = −a_f^W: wrong sign for the Brandt W.** On every Q-irreducible factor, the W-eigenvalue equals
   Sage's T_p eigenvalue a_p and equals minus Sage's Atkin–Lehner eigenvalue w_p (167: (dim 2, W = −1, w_p = +1),
   (12, +1, −1); 1013: (36, −1, +1), (48, +1, −1)). The sectors' functional equations, measured by A-independence
   of the split Mellin integral (mpmath, dps 30 + height, A = 1 vs 1.3), give **ε = +1 for W = +1 and ε = −1 for
   W = −1** at every level:

   | p | Λ⁺ (W=+1): assumed ε=+1 / ε=−1 | Λ⁻ (W=−1): assumed ε=+1 / ε=−1 |
   |---|---|---|
   | 167 | 2.8e−17 / 1.9 | 1.3 / 1.6e−17 |
   | 1013 | 3.4e−17 / 1.8 | 1.3 / 1.2e−17 |
   | 5003 | 1.3e−17 / 1.6 | 1.2 / 2.8e−17 |
   | 20021 | 1.5e−17 / 1.2 | 1.1 / 2.6e−17 |
   | 50021 | 4.7e−18 / 0.97 | 1.1 / 1.5e−17 |

   So ε_f = a_f^W = a_p(f) = −w_p(f). The orchestrator's "ε_f = −a_f^W" is right if a_f^W means the
   Atkin–Lehner eigenvalue w_p. It is wrong for W = B(p), the Brandt Fricke permutation that defines D. An
   independent check agrees: Gross's vector e_D (the trivial row, W-fixed) has weight exactly 0 on the
   W = −1 forms, which are the ε = −1 forms where L(f, 1) = 0.
4. **Sectors, S = S⁺ + S⁻, D = S⁺ − S⁻. Hold.** ⟨x⁺, x⁻⟩ = 0 exactly.
5. **Completed functions. Hold, with corrected signs:** Λ⁺(2 − s) = +Λ⁺(s), Λ⁻(2 − s) = −Λ⁻(s), and
   **Λ_S(s) = +Λ_D(2 − s)** with D = ⟨x_η, B(n)Wx_η⟩. This is the `forward_zeros` / `level_explicit` (i) sign. The
   Lean/orchestrator "−" corresponds to D_Lean = −D. The forced central zero is in **Λ⁻** (the W = −1, ε = −1
   sector): Λ⁻(1) = 0 to machine zero at every level. Λ⁺(1) = Λ_S(1) = 11.43, 24.64, 55.02, 110.07, 173.98, which
   is 6Γ(1)(√p/2π)L(η, 1) × (1.137, 0.99534, 0.999955, 0.99999999, 1.0000000000007) (L(η, 1) = 0.814624, PARI).
   On Re s = 1: **Λ⁺(1 + it) = Re Λ_S(1 + it) and Λ⁻(1 + it) = i·Im Λ_S(1 + it).** Λ⁺ is real and Λ⁻ purely
   imaginary there (other part 0 to machine precision); the zero lists of Re/Im Λ_S and of Λ^± agree to
   2–6e−6, the interpolation step (`front.log`). The pair (A, B) of `forward_zeros` §3 is this pair.
6. **Window ⟺ colour balance. Holds:** S⁺(n) = S⁻(n) = 3a_η(n) exactly for n < n₀ = N + 1 at all five levels,
   and the first failure of each is at n₀. The equal mass 3/3 is the case n = 1, which is automatic for any cubic
   character: D(1) = ⟨P_η, WP_η⟩ = 1 + ω + ω² = 0. `inverse_window` passes to the sectors: μ⁺ = μ⁻ = μ_L for n < n₀,
   first difference at n₀ (`signal_<p>.log`).

## 2. (A) The sectors' zeros (`ss_zeros.py` → `zeros_<p>.{log,json}`; fronts `ss_front.py` → `front.{log,json}`)

Grid argument principle on [−0.993, 2.987] × [0.011, 40.3] (step 0.02), Newton, boundary winding of
[0.001, 1.999] × [0.001, 40] (step 0.004). The float64 rotated-split quadrature (`fz_common.QR`) agrees with the
mpmath incomplete-Γ split (dps 30 + height) to ≤ 2.5e−13 at 6 points per sector (`qrcheck.log`). "Predicted" means
the zeros on Re s = 1 of Re (resp. Im) of Φ(t) = 6Γ(1+it)(√p/2π)^{1+it}L(η, 1+it), from PARI values at step 0.001
with spline roots. The sector front at tol is the first sector zero whose distance to its (one-to-one) predicted
zero exceeds tol. The normalisation is the level's own: line Re s = 1, conductor p; L(η)'s zeros are at ½ + iγ_η in
the same s.

| p | N | object | zeros in box (winding) | on Re s = 1 | off | smooth count θ(40)/π + 1, cond. p | Λ(1) | sector front at 1e−6 / 1e−3 / 1e−2 | median dist. to nearest γ_η / mean spacing |
|---|---|---|---|---|---|---|---|---|---|
| 167 | 1 | Λ⁺ | 44 (44.000) | 44 | 0 | 44.7 | 11.43 | 2.36 / 2.36 / 2.36 (no front) | 0.213 / 0.909 |
| 167 | 1 | Λ⁻ | 43 (43.000) | 43 | 0 | 44.7 | 0 | 2.86 / 2.86 / 2.86 (no front) | 0.190 / 0.930 |
| 1013 | 9 | Λ⁺ | 55 (55.000) | 55 | 0 | 56.1 | 24.64 | 1.04 / 1.04 / 3.64 | 0.217 / 0.727 |
| 1013 | 9 | Λ⁻ | 55 (55.000) | 55 | 0 | 56.1 | 0 | 1.97 / 1.97 / 6.19 | 0.252 / 0.727 |
| 5003 | 46 | Λ⁺ | 65 (65.000) | 65 | 0 | 66.3 | 55.02 | 0.69 / 5.34 / 25.20 | 0.188 / 0.615 |
| 5003 | 46 | Λ⁻ | 65 (65.000) | 65 | 0 | 66.3 | 0 | 5.77 / 11.95 / 15.66 | 0.256 / 0.615 |
| 20021 | 185 | Λ⁺ | 74 (74.000) | 74 | 0 | 75.1 | 110.07 | 6.50 / 15.13 / none ≤ 40 | 0.234 / 0.541 |
| 20021 | 185 | Λ⁻ | 74 (74.000) | 74 | 0 | 75.1 | 0 | 19.11 / 28.60 / 33.90 | 0.223 / 0.541 |
| 50021 | 463 | Λ⁺ | 80 (80.000) | 80 | 0 | 81.0 | 173.98 | 14.53 / 24.17 / none | 0.204 / 0.500 |
| 50021 | 463 | Λ⁻ | 80 (80.000) | 80 | 0 | 81.0 | 0 | 38.29 / none / none | 0.238 / 0.500 |
| (ref.) | | Λ_S (row) | 39, 39, 39, 40, 41 | 0 | all | L(η): 41 | | Re ranges [0.537, 1.095], [0.226, 0.903], [0.387, 0.716], [0.409, 0.687], [0.397, 0.584] | |

* **Not pinned to L(η)'s zeros.** Every sector zero in the box is on Re s = 1, so none is at ½ + iγ_η. The heights
  are not γ_η either: the median distance to the nearest γ_η is 0.19–0.26, about the value for unrelated points
  at this spacing. (At 1 + iγ_η there is nothing, as the proposal expected.) The counts are the conductor-p count
  (44–80, smooth 44.7–81.0), not L(η)'s 41.
* **Pinned to L(η)'s phase on the 1-line.** The predicted zeros match the sector zeros one-to-one at every level.
  The fronts grow with p. Below 10 the median |dev| is 1.7e−3 / 4.6e−7 / 8.1e−11 for Λ⁺ and
  6.9e−6 / 4.3e−13 / 1.2e−14 for Λ⁻ at 5003 / 20021 / 50021. At 1013 the first zero is already off by 4e−3, and
  167 has no front.
* **The W = −1 sector tracks L(η) far longer than the W = +1 sector.** At 50021 every Λ⁻ zero up to 38.3 is
  within 1e−6, while Λ⁺ fails 1e−6 at 14.5. Reason: on Re s = 1 each window-edge error term
  c_n Γ(1+it, x_n)x_n^{−1−it} (x_n = 2πn/√p ≥ x_{n₀} ≈ 2π√p/108) equals c_n e^{−x_n}/x_n·(1 + it/x_n + …), which is
  real to leading order. So the edge error moves the zeros of the real part (Λ⁺) first and those of the imaginary
  part (Λ⁻) only at relative order t/x_{n₀}. The coefficient errors are the same size in both sectors (Σ_{N<n<4N}
  |S^± − 3a_η| = 244/252, 1003/1005, 2520/2532).
* **The central zero.** It is forced in Λ⁻ and carried there. Apart from it the two sectors match L(η) in the same
  way, as the real and imaginary parts of one phase.

## 3. (B) Interlacing on Re s = 1 (`zeros_<p>.log` "INTERLACE"; table T3 of `tables.md`)

A(t) = Λ⁺(1 + it), B(t) = Λ⁻(1 + it)/i, zeros on (0, 40] (the central zero t = 0 of B excluded).

| p | N | zeros A / B | failures | failure heights | min gap / mean spacing (t) | min_t d/dt arg Λ_S(1+it) | zeros of Λ_S with Re ≥ 1 | collided pairs of Ξ_p (§7.12.5) | at the pair |
|---|---|---|---|---|---|---|---|---|---|
| 167 | 1 | 44 / 43 | **12** | 15.25, 16.09, 20.05, 20.89, 24.78, 25.26, 29.63, 30.41, 33.88, 34.74, 38.49, 39.16 | 0.079 (29.00) | −80.3 | 6: 1.064+15.36i, 1.039+20.10i, 1.023+24.80i, 1.095+29.71i, 1.033+33.91i, 1.012+38.53i | – | – |
| 1013 | 9 | 55 / 55 | 0 | – | 0.421 (29.61) | 1.483 | 0 | – | – |
| 5003 | 46 | 65 / 65 | 0 | – | 0.735 (29.56) | 2.276 | 0 | 11.25 / 11.33 (off-line in Ξ_5003) | 10 zeros on [9.75, 12.83], alternating, min gap 0.289 |
| 20021 | 185 | 74 / 74 | 0 | – | 0.753 (34.11) | 2.969 | 0 | 15.70 / 15.86 (off-line in Ξ_20021) | 12 zeros on [14.20, 17.36], alternating, min gap 0.253 |
| 50021 | 463 | 80 / 80 | 0 | – | 0.794 (31.91) | 3.427 | 0 | – (all on line in Ξ_50021) | – |

* At 5003, 20021 and 50021 this reproduces `forward_zeros` T5 (65/65, 74/74, 80/80, interlacing). 1013 and 167 are
  new.
* **Interlacing fails exactly where a zero of Λ_S crosses the level's line.** At 167 each of the six zeros with
  Re > 1 produces one pair of failures that brackets its height, and the phase derivative of Λ_S(1+it) turns
  negative there. Where Λ_S is zero-free on Re s ≥ 1, the phase is monotone (min derivative 1.5–3.4, rising with p)
  and the zeros alternate. The minimal gap grows with p: 0.42 → 0.74 → 0.75 → 0.79 of the mean spacing.
* **No failure at the collided pairs.** The pairs 11.25/11.33 (5003) and 15.70/15.86 (20021) are zeros of the
  symmetric photon level Ξ_p, a different function. The η row's sectors alternate cleanly across those heights.

## 4. (C) The squeezed signal of the Möbius-inverted sectors (`ss_signal.py` → `signal_<p>.{log,json}`; `ss_sigzero.py` → `sigzero.log`)

tighten.sage's statistic: x = 30 log-spaced points on [2, N], n ≤ 160N + 200, T = 0 … 30 (step 0.25); exponent =
slope of log|s(x; T)|; median over T ≥ 3. The row reproduces TIGHTEN_RESULTS: 0.255, 0.337, 0.407, 0.468 against
0.26, 0.34, 0.41, 0.47.

| p | N | 1/L(η) itself | row (S) | sector W=+1 | sector W=−1 | Δ(+ − −) per T: median / max | row: median \|s − s_L\|/\|s_L\| | sectors: same |
|---|---|---|---|---|---|---|---|---|
| 1013 | 9 | 0.191 | 0.255 | 0.300 | 0.256 | +0.017 / 1.58 | 0.44 | 0.57 / 0.77 |
| 5003 | 46 | 0.289 | 0.337 | 0.231 | 0.359 | −0.134 / 1.20 | 0.38 | 0.82 / 1.03 |
| 20021 | 185 | 0.404 | 0.407 | 0.436 | 0.463 | −0.005 / 0.66 | 0.087 | 1.21 / 1.30 |
| 50021 | 463 | 0.469 | 0.468 | 0.526 | 0.521 | −0.005 / 0.39 | 0.0026 | 1.56 / 1.25 |

Exponent at T = 0 (the hidden direction): row and 1/L(η) 0.45, 0.28, 0.20, 0.16. **Both sectors 0.99–1.07 at every
level.** Beyond the window (x ∈ [N, 100], n ≤ 16000; 1013 and 167): 1/L(η) 0.58 / 0.39, row 0.70 / 0.88, sectors
0.88–0.95 (`tables.md` T4).

* Both sectors climb at the same rate within the scatter, and the per-T difference shrinks with N (max 1.58 →
  0.39). By 50021 both are past ½ (0.52–0.53), while the row and 1/L(η) sit at 0.47.
* **Neither sector's squeezed signal is 1/L(η)'s.** Inside the window the inputs are identical (μ^± = μ_L for
  n < n₀). But the n ≥ n₀ terms carry the sector's own zeros at Re s = 1 (exponent ≈ 1 at T = 0, where the
  Gaussian sees Λ⁻'s central zero and Λ⁺'s lowest zero), and the deviation does not shrink with p. The balanced
  sum S⁺ + S⁻ is the one whose signal converges to 1/L(η)'s. In Tom's terms: the colour balance is what makes the
  squeezed signal see L(η), not either colour.
* **The sector zeros of (A) do show up, but only collectively.** They give exponent ≈ 1 at T = 0 inside the window
  and 0.88–0.95 beyond it. They are not resolved in T: the Gaussian width in T (≈ 1) exceeds the sector spacing
  (0.5–0.9), and the Spearman correlation of the per-T exponent with the distance to the nearest sector zero is
  |ρ| ≤ 0.11 at N ≥ 46, ≤ 0.31 at 167/1013 (`sigzero.log`).

## 5. (D) Controls (`ss_control.sage` → `ctrl_<p>.*`; `ss_ctrl_zeros.py` → `ctrlz_<p>.*`; the 4-class control in `ss_exact`)

Random photon-free vectors: 6 random non-CM classes, Gaussian coefficients, Σ P_b = 0. "bal" rescales the two
W-components to equal mass (D(1) = 0, as for η) with no further window. Seeds whose support has no W-fixed class
already have D(1) = 0 (raw = bal).

| p | vectors (distinct) | Λ_S zeros in box | Re range of Λ_S zeros (max) | sectors: all zeros on Re s = 1? | interlacing failures | first n with D ≠ 0 |
|---|---|---|---|---|---|---|
| 167 | 1 (4-class) | 43 | [0.960, 1.001] | 43/43, 43/43 yes | 4 (17.08, 17.67, 37.16, 38.00), at its 2 zeros with Re > 1 | – |
| 1013 | 12 (7 supports: 6 seeds raw/bal, 4-class) | 43–56 | max Re 0.946–1.031 | yes in all (55/55 each) | 4 of 7 supports fail, 6 of 12 vectors (seeds 3, 4, 5 raw and bal, 4-class; 2–4 failures each, first 15.14, 15.20, 24.72, 37.79), always at a Λ_S zero with Re > 1 | 1–3 |
| 5003 | 4 (3 supports) | 51–65 | max Re 0.888–0.953 | yes in all (65/65) | 0 of 4 | 1, 2, 5 |
| η row, same levels | | 39 / 39 / 39 | 1.095 / 0.903 / 0.716 | yes | 12 / 0 / 0 | 2 / 10 / 47 |

* **The sectors of every vector tested have all their zeros in the box on Re s = 1**, with the conductor-p count:
  2 η-sectors × 5 levels plus 34 control sectors (17 distinct vectors at 167, 1013, 5003). At these heights a positive combination with
  one root number behaves like a single L-function.
* **Interlacing / Hermite–Biehler is not produced by the window.** It holds for every random vector at 5003 and
  for 3 of 7 supports at 1013. It fails only where a zero of that vector's Λ_S crosses Re s = 1. What the η window does
  is keep Λ_S's zeros away from the line: η's max Re is 0.903 at 1013 against 0.946–1.031 for the controls, and
  0.716 at 5003 against 0.888–0.953. As a result η interlaces at 1013, where most controls do not. Small dual
  windows (D = 0 for n < 2–5) are generic for vectors whose support is disjoint from its W-image. They lower the
  Λ_S zero count (43–51 against 55–65) roughly as an effective conductor p/n₀. The CM-specific content is
  S/6 = a_η on the window, which is what pins Λ_S's zeros to ½ + iγ_η.
* **Trivial row P₀:** W x₀ = x₀ exactly, so S⁻ ≡ 0, D = S, Λ⁻ ≡ 0. Λ⁺ = Λ_S has all its zeros on Re s = 1 (167: 44/44,
  1013: 55/55; `forward_zeros`: 65/74/80) and FE sign +1 (7.6e−9, 4.1e−10). There is nothing to interlace.

## 6. Runtimes (M-series, shared machine at load ≈ 50; wall clock)

ss_exact 167: 71 s, 1013: 59 s (Hecke q ≤ 61 / 31, theta pairs to 16000). ss_leta 6 s. ss_zeros: 167 200 s,
1013 ≈ 420 s (η + controls + trivial), 5003 275 s, 20021 509 s, 50021 689 s (most of it the mpmath FE checks).
ss_control < 10 s per level (+ Sage start-up); ss_ctrl_zeros 1013 215 s, 5003 135 s. ss_signal ≤ 5 s per level.
ss_eigen < 10 s. ss_qrcheck ≈ 4 min. About 40 min of compute in total, far under the 2 h budget. 20021 was not
rebuilt (no W cached there), so the controls stop at 5003.

## 7. Caveats

* Heights ≤ 40 only, where GRH for L(η) is numerically known. Nothing here is information about high zeros.
* Grids and zeros use the float64 rotated split (validated against mpmath dps 30 to ≤ 2.5e−13). The mpmath 30-digit
  evaluation was used for the FE signs and the spot checks, not for every grid point.
* Exactness: 167 and 1013 are exact for the Hecke decomposition over ℚ and its W-signs (orbit weights only;
  individual w_f are float). 5003 is float64 from B_q, q ≤ 43, with W from the left-order pairing. At 20021/50021 W
  is the A-independence choice of `rows_afe.sage`, confirmed here only through the sector FE signs.
* The newform match (W = a_p = −w_p) was made with Sage's modular symbols at 167 and 1013 only. At larger p it
  rests on the same theorem (Jacquet–Langlands: B(p) ↔ T_p = U_p) and on the measured FE signs.
* "On Re s = 1" means |Re ρ − 1| < 1e−8 after Newton. The sectors' realness on the line is structural (A real,
  B imaginary exactly), so the line zeros are sign changes and cannot sit off the line by a small amount.
* The controls are few: 1 + 12 + 4 distinct vectors on 1 + 7 + 3 supports. "4 of 7 supports fail at 1013" is a count, not a rate.
* The collided pairs belong to Ξ_p (photon level); this experiment never evaluates Ξ_p.

## 8. What it means for the hints, in Tom's words, and for the structural claim

**"Its the photon.. it perfectly colour balanced" (H14).** Read on the η row, the balance is exact and structural.
The two root-number colours carry equal mass (3/3, automatically) and have identical Hecke moments on the whole
window (S⁺ = S⁻ = 3a_η, n ≤ N). On the level's own line they are the real and imaginary parts of one function.
Neither colour has L(η)'s zeros; each has all its zeros on Re s = 1, as an L-function of conductor p would. The
balanced sum is what has L(η)'s zeros (pinned at ½ + iγ_η inside the front) and L(η)'s squeezed signal (deviation
0.0026 at 50021, against ≥ 1.2 for either colour). So the balance does not *carry* the zeros. It *produces* them, as
the zeros of Re + i·Im, a phase phenomenon. One more observation, not in the hints, that fits H58: at 167 the
η vector puts exactly half its mass on the golden pair (the ε = −1 "matter" sector), where Gross's e_D puts 0.
**"zeros moving to ½" (H10).** The zeros that move to ½ as p grows are the zeros of the balanced sum. The colours'
zeros stay on Re s = 1 and only move along it, toward the phase points of L(η). The collided pairs are a Ξ_p
phenomenon and leave no mark on the η sectors' interlacing. **"where they vanish is the zeros" (H6), the 1/L work
(H31), complex time (H7)** pass to the sectors (μ^± = μ_L on the window). The un-hidden exponent climbs for both
colours at one rate, but only the balanced row's signal is 1/L(η)'s. **Stitch (2), HB + pinning (H2).** HB across
Re s = 1 here is the interlacing of the two colours. The controls show it is generic for photon-free Brandt vectors
at these heights. It fails only where a zero of Λ_S crosses the line, and the η window helps only by keeping
Λ_S's zeros away from the line. So HB alone does not distinguish the CM row; the pinning does.
**Structural claim, "a positive combination of L-functions with a common root number sector is
Davenport–Heilbronn above the front": not seen.** Every sector tested (2 η-sectors at five levels, 34 control
sectors) has all its zeros in 0 < Re s < 2, 0 < Im s ≤ 40 on its own line Re s = 1, including far above the sector
fronts (1–38). Above the front the sector zeros stay on the line and only drift off the L(η)-phase prediction
(by ≤ 0.36 at 167, ≤ 0.0038 at 50021). So the claim is NEG in this range. If Davenport–Heilbronn zeros exist for
these sectors, they lie above t = 40. The off-½ zeros of Λ_S above the front are the HB function's zeros (all left
of Re s = 1), not sector zeros leaving their line.

---

## Appendix: tables.md (`ss_tables.py`, verbatim)

### T1. Identity verification

| p | H | N | n0 (first D != 0) | W^2=1, [W,T_q]=0, W s.a. | photon weight | mass W=+1 / W=-1 | dims W=+1 / W=-1 | W = a_p = -w_p on every factor | S+ = S- = 3a_eta, n < n0 | trivial row weight W=+1 / W=-1 | method |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 167 | 15 | 1 | 2 | True | 0 | 3 / 3 | 12 / 2 | True | True | 390/83 / 0 | exact (Q, Q(omega)) |
| 1013 | 85 | 9 | 10 | True | 0 | 3 / 3 | 48 / 36 | True | True | 1464/253 / 0 | exact (Q, Q(omega)) |
| 5003 | 418 | 46 | 47 | W from left-order pairing, W T_q = T_q W (cache) | 1.3e-29 | 3.000000000000001 / 3.000000000000000 | 223 / 194 | (Sage MS at 5003 not run) | True (rows) | 5.956817 / 3.4e-24 | float64 eigenbasis, q <= 43; sector rows vs (S+-D)/2 on 1936 smooth n: 2.7e-12 |

FE sign of each sector by A-independence of the split Mellin integral (mpmath, dps 30 + height, A = 1 vs 1.3, max over 3 points):

| p | object | assumed eps = +1 | assumed eps = -1 | measured eps |
|---|---|---|---|---|
| 167 | Lambda+ (W=+1) | 2.8e-17 | 1.9e+00 | +1 |
| 167 | Lambda- (W=-1) | 1.3e+00 | 1.6e-17 | -1 |
| 167 | control W=+1 | 5.5e-09 | 1.9e+00 | +1 |
| 167 | control W=-1 | 1.3e+00 | 1.5e-07 | -1 |
| 167 | trivial row | 7.6e-09 | 1.8e+00 | +1 |
| 1013 | Lambda+ (W=+1) | 3.4e-17 | 1.8e+00 | +1 |
| 1013 | Lambda- (W=-1) | 1.3e+00 | 1.2e-17 | -1 |
| 1013 | control W=+1 | 4.7e-11 | 1.8e+00 | +1 |
| 1013 | control W=-1 | 1.3e+00 | 3.1e-08 | -1 |
| 1013 | trivial row | 4.1e-10 | 1.8e+00 | +1 |
| 5003 | Lambda+ (W=+1) | 1.3e-17 | 1.6e+00 | +1 |
| 5003 | Lambda- (W=-1) | 1.2e+00 | 2.8e-17 | -1 |
| 20021 | Lambda+ (W=+1) | 1.5e-17 | 1.2e+00 | +1 |
| 20021 | Lambda- (W=-1) | 1.1e+00 | 2.6e-17 | -1 |
| 50021 | Lambda+ (W=+1) | 4.7e-18 | 9.7e-01 | +1 |
| 50021 | Lambda- (W=-1) | 1.1e+00 | 1.5e-17 | -1 |

### T2. Zeros in 0 < Re s < 2, 0 < Im s <= 40 (grid AP step 0.02 + Newton; boundary winding step 0.004)

| p | N | object | zeros (winding) | on Re s = 1 | off the line | Re range | smooth count theta(40)/pi+1 (conductor p) | Lambda(1) | sector front: first zero off the L(eta)-phase prediction (spline-refined, front.json) by > 1e-6 / 1e-3 / 1e-2 | median dist. to gamma_eta / mean spacing |
|---|---|---|---|---|---|---|---|---|---|---|
| 167 | 1 | row | 39 (39.000) | 0 | 39 | [0.5370, 1.0948] | 44.7 | - | - | - |
| 167 | 1 | plus | 44 (44.000) | 44 | 0 | [1.0000, 1.0000] | 44.7 | (11.432379663979248+0j) | 2.36 / 2.36 / 2.36 | 0.213 / 0.909 |
| 167 | 1 | minus | 43 (43.000) | 43 | 0 | [1.0000, 1.0000] | 44.7 | 0j | 2.86 / 2.86 / 2.86 | 0.190 / 0.930 |
| 167 | 1 | triv | 44 (44.000) | 44 | 0 | [1.0000, 1.0000] | 44.7 | (14.233761950677497+0j) | - | - |
| 167 | 1 | crow | 43 (43.000) | 0 | 43 | [0.9597, 1.0013] | 44.7 | (7.012016689418468+0j) | - | - |
| 167 | 1 | cplus | 43 (43.000) | 43 | 0 | [1.0000, 1.0000] | 44.7 | (7.01201668941847+0j) | - | - |
| 167 | 1 | cminus | 43 (43.000) | 43 | 0 | [1.0000, 1.0000] | 44.7 | 0j | - | - |
| 1013 | 9 | row | 39 (39.000) | 0 | 39 | [0.2264, 0.9028] | 56.1 | - | - | - |
| 1013 | 9 | plus | 55 (55.000) | 55 | 0 | [1.0000, 1.0000] | 56.1 | (24.643714720872282+0j) | 1.04 / 1.04 / 3.64 | 0.217 / 0.727 |
| 1013 | 9 | minus | 55 (55.000) | 55 | 0 | [1.0000, 1.0000] | 56.1 | 0j | 1.97 / 1.97 / 6.19 | 0.252 / 0.727 |
| 1013 | 9 | triv | 55 (55.000) | 55 | 0 | [1.0000, 1.0000] | 56.1 | (67.72338088059774+0j) | - | - |
| 1013 | 9 | crow | 49 (49.000) | 0 | 49 | [0.1458, 1.0116] | 56.1 | (9.732764378424864+0j) | - | - |
| 1013 | 9 | cplus | 55 (55.000) | 55 | 0 | [1.0000, 1.0000] | 56.1 | (9.732764378424857+0j) | - | - |
| 1013 | 9 | cminus | 55 (55.000) | 55 | 0 | [1.0000, 1.0000] | 56.1 | 0j | - | - |
| 5003 | 46 | row | 39 (39.000) | 0 | 39 | [0.3872, 0.7160] | 66.3 | - | - | - |
| 5003 | 46 | plus | 65 (65.000) | 65 | 0 | [1.0000, 1.0000] | 66.3 | (55.02047317573604+0j) | 0.69 / 5.34 / 25.20 | 0.188 / 0.615 |
| 5003 | 46 | minus | 65 (65.000) | 65 | 0 | [1.0000, 1.0000] | 66.3 | 0j | 5.77 / 11.95 / 15.66 | 0.256 / 0.615 |
| 20021 | 185 | row | 40 (40.000) | 0 | 40 | [0.4086, 0.6865] | 75.1 | - | - | - |
| 20021 | 185 | plus | 74 (74.000) | 74 | 0 | [1.0000, 1.0000] | 75.1 | (110.07064075432498+0j) | 6.50 / 15.13 / none | 0.234 / 0.541 |
| 20021 | 185 | minus | 74 (74.000) | 74 | 0 | [1.0000, 1.0000] | 75.1 | 0j | 19.11 / 28.60 / 33.90 | 0.223 / 0.541 |
| 50021 | 463 | row | 41 (41.000) | 0 | 41 | [0.3967, 0.5843] | 81.0 | - | - | - |
| 50021 | 463 | plus | 80 (80.000) | 80 | 0 | [1.0000, 1.0000] | 81.0 | (173.98219246020713+0j) | 14.53 / 24.17 / none | 0.204 / 0.500 |
| 50021 | 463 | minus | 80 (80.000) | 80 | 0 | [1.0000, 1.0000] | 81.0 | 0j | 38.29 / none / none | 0.238 / 0.500 |

### T3. Interlacing of the sector zeros on Re s = 1 (A = Lambda+(1+it), B = Lambda-(1+it)/i = Re, Im of Lambda_S(1+it)), t in (0, 40]

| p | N | zeros A / B | failures | first failure | min gap / mean spacing (at t) | min_t d/dt arg Lambda_S(1+it) | Lambda_S zeros with Re >= 1 (t) | collided pairs of Xi_p (PHOTON_RESULTS) | local check at the pair |
|---|---|---|---|---|---|---|---|---|---|
| 167 | 1 | 44 / 43 | 12 | 15.254313559866064 | 0.079 (29.00) | -80.255 (t = 38.525) | 6 ['1.064+15.36i', '1.039+20.10i', '1.023+24.80i', '1.095+29.71i', '1.033+33.91i', '1.012+38.53i'] | - | - |
| 1013 | 9 | 55 / 55 | 0 | None | 0.421 (29.61) | 1.483 (t = 0.001) | 0  | - | - |
| 5003 | 46 | 65 / 65 | 0 | None | 0.735 (29.56) | 2.276 (t = 0.001) | 0  | 11.25 / 11.33 | 11.25/11.33 on [9.75, 12.83]: 10 zeros, alternate True, min gap 0.289 |
| 20021 | 185 | 74 / 74 | 0 | None | 0.753 (34.11) | 2.969 (t = 0.001) | 0  | 15.70 / 15.86 | 15.70/15.86 on [14.20, 17.36]: 12 zeros, alternate True, min gap 0.253 |
| 50021 | 463 | 80 / 80 | 0 | None | 0.794 (31.91) | 3.427 (t = 0.001) | 0  | - | - |

### T4. Squeezed (complex-time) c = 0 signal of the Moebius-inverted rows (tighten.sage statistic)

| p | N | x range | object | exponent T = 0 | median exponent T >= 3 (IQR) | max R(1/2) | max R(0.4) | max R(0.3) | median |s - s_L|/|s_L| |
|---|---|---|---|---|---|---|---|---|---|
| 167 | 1 | [2, 100] | L | +0.231 | +0.388 (+0.153..+0.517) | 0.696 | 1.104 | 1.749 | 0.00e+00 |
| 167 | 1 | [2, 100] | row | +0.216 | +0.880 (+0.772..+1.002) | 3.199 | 5.070 | 8.036 | 7.05e+00 |
| 167 | 1 | [2, 100] | plus | +0.152 | +0.944 (+0.735..+1.186) | 4.730 | 7.496 | 11.881 | 1.03e+01 |
| 167 | 1 | [2, 100] | minus | +1.056 | +0.954 (+0.755..+1.120) | 4.551 | 7.213 | 11.432 | 1.18e+01 |
| 167 | 1 | [2, 100] | crow | +0.108 | +0.874 (+0.684..+1.037) | 3.948 | 6.258 | 9.918 | 9.60e+00 |
| 167 | 1 | [2, 100] | cplus | +0.121 | +0.899 (+0.695..+1.055) | 4.674 | 7.407 | 11.740 | 1.05e+01 |
| 167 | 1 | [2, 100] | cminus | +1.056 | +0.941 (+0.712..+1.121) | 3.252 | 5.154 | 8.169 | 1.05e+01 |
| 1013 | 9 | [2, N] | L | +0.444 | +0.191 (-0.054..+0.357) | 0.467 | 0.582 | 0.725 | 0.00e+00 |
| 1013 | 9 | [2, N] | row | +0.447 | +0.255 (+0.003..+0.431) | 0.565 | 0.704 | 0.877 | 4.39e-01 |
| 1013 | 9 | [2, N] | plus | +1.046 | +0.300 (+0.041..+0.440) | 0.634 | 0.790 | 0.984 | 5.71e-01 |
| 1013 | 9 | [2, N] | minus | +1.065 | +0.256 (+0.112..+0.458) | 0.656 | 0.817 | 1.018 | 7.74e-01 |
| 1013 | 9 | [2, N] | crow | -0.091 | +0.346 (+0.174..+0.534) | 0.613 | 0.764 | 0.952 | 1.18e+00 |
| 1013 | 9 | [2, N] | cplus | +2.650 | +0.345 (+0.089..+0.515) | 0.586 | 0.730 | 0.909 | 1.05e+00 |
| 1013 | 9 | [2, N] | cminus | +1.060 | +0.524 (+0.364..+0.793) | 1.051 | 1.309 | 1.631 | 1.70e+00 |
| 1013 | 9 | [9, 100] | L | +0.120 | +0.576 (+0.189..+0.800) | 0.696 | 1.104 | 1.749 | 0.00e+00 |
| 1013 | 9 | [9, 100] | row | +0.121 | +0.699 (+0.480..+0.987) | 1.310 | 2.075 | 3.289 | 2.35e+00 |
| 1013 | 9 | [9, 100] | plus | +0.010 | +0.876 (+0.536..+1.191) | 2.454 | 3.889 | 6.164 | 3.88e+00 |
| 1013 | 9 | [9, 100] | minus | +0.986 | +0.935 (+0.585..+1.186) | 2.619 | 4.150 | 6.578 | 5.31e+00 |
| 1013 | 9 | [9, 100] | crow | +0.371 | +0.914 (+0.686..+1.119) | 1.688 | 2.675 | 4.240 | 3.80e+00 |
| 1013 | 9 | [9, 100] | cplus | +1.179 | +0.993 (+0.676..+1.195) | 2.833 | 4.490 | 7.117 | 4.65e+00 |
| 1013 | 9 | [9, 100] | cminus | +0.983 | +0.911 (+0.680..+1.132) | 2.586 | 4.099 | 6.496 | 5.94e+00 |
| 5003 | 46 | [2, N] | L | +0.284 | +0.289 (+0.052..+0.433) | 0.616 | 0.903 | 1.324 | 0.00e+00 |
| 5003 | 46 | [2, N] | row | +0.284 | +0.337 (+0.151..+0.423) | 0.587 | 0.860 | 1.262 | 3.80e-01 |
| 5003 | 46 | [2, N] | plus | +1.009 | +0.231 (-0.004..+0.452) | 0.526 | 0.772 | 1.132 | 8.23e-01 |
| 5003 | 46 | [2, N] | minus | +1.057 | +0.359 (+0.114..+0.538) | 0.721 | 1.057 | 1.550 | 1.03e+00 |
| 20021 | 185 | [2, N] | L | +0.198 | +0.404 (+0.223..+0.530) | 0.743 | 1.251 | 2.109 | 0.00e+00 |
| 20021 | 185 | [2, N] | row | +0.198 | +0.407 (+0.245..+0.523) | 0.702 | 1.184 | 1.995 | 8.72e-02 |
| 20021 | 185 | [2, N] | plus | +0.992 | +0.436 (+0.279..+0.619) | 0.948 | 1.598 | 2.693 | 1.21e+00 |
| 20021 | 185 | [2, N] | minus | +1.039 | +0.463 (+0.223..+0.594) | 0.966 | 1.627 | 2.743 | 1.30e+00 |
| 50021 | 463 | [2, N] | L | +0.158 | +0.469 (+0.316..+0.517) | 0.779 | 1.439 | 2.659 | 0.00e+00 |
| 50021 | 463 | [2, N] | row | +0.158 | +0.468 (+0.317..+0.523) | 0.776 | 1.433 | 2.648 | 2.57e-03 |
| 50021 | 463 | [2, N] | plus | +0.990 | +0.526 (+0.418..+0.610) | 1.329 | 2.456 | 4.536 | 1.56e+00 |
| 50021 | 463 | [2, N] | minus | +1.026 | +0.521 (+0.420..+0.626) | 1.377 | 2.544 | 4.700 | 1.25e+00 |

### T5. Random photon-free controls (ss_control.sage, ss_ctrl_zeros.py)

| p | seed | kind | D(1)/S(1) | first n with D != 0 | Lambda_S zeros in box | Re quartiles (min, 25, 50, 75, max) | Re >= 1 | sector zeros +/- (all, on line) | interlacing failures (first) | min d/dt arg |
|---|---|---|---|---|---|---|---|---|---|---|
| 167 | 4-class (ss_exact) | raw | - | - | 43 | [0.960, 1.001] | 2 | (43, 43), (43, 43) | 4 (17.08307876070912) | -2.45e+03 |
| 1013 | 0 | raw | +0.089 | 1 | 56 | 0.042 0.687 0.769 0.867 0.967 | 0 | (55, 55), (55, 55) | 0 (-) | 0.984 |
| 1013 | 0 | bal | +0.000 | 2 | 49 | 0.353 0.652 0.776 0.862 0.971 | 0 | (55, 55), (55, 55) | 0 (-) | 1.18 |
| 1013 | 1 | raw | +0.424 | 1 | 55 | 0.739 0.883 0.909 0.944 0.973 | 0 | (55, 55), (55, 55) | 0 (-) | 0.417 |
| 1013 | 1 | bal | -0.000 | 3 | 48 | 0.217 0.694 0.809 0.884 0.963 | 0 | (55, 55), (55, 55) | 0 (-) | 1.03 |
| 1013 | 2 | raw | +0.000 | 1 | 48 | 0.118 0.750 0.812 0.882 0.946 | 0 | (55, 55), (55, 55) | 0 (-) | 0.983 |
| 1013 | 2 | bal | -0.000 | 2 | 49 | 0.001 0.749 0.806 0.882 0.946 | 0 | (55, 55), (55, 55) | 0 (-) | 0.983 |
| 1013 | 3 | raw | +0.088 | 1 | 51 | 0.507 0.819 0.888 0.928 1.029 | 2 | (55, 55), (55, 55) | 4 (24.72) | -130 |
| 1013 | 3 | bal | +0.000 | 2 | 51 | 0.599 0.829 0.877 0.923 1.029 | 2 | (55, 55), (55, 55) | 4 (24.72) | -126 |
| 1013 | 4 | raw | +0.051 | 1 | 48 | 0.117 0.757 0.874 0.924 1.014 | 1 | (55, 55), (55, 55) | 2 (37.79) | -69.8 |
| 1013 | 4 | bal | +0.000 | 2 | 43 | 0.326 0.825 0.875 0.939 1.014 | 1 | (55, 55), (55, 55) | 2 (37.79) | -69.8 |
| 1013 | 5 | raw | +0.000 | 2 | 51 | 0.463 0.819 0.882 0.929 1.031 | 2 | (55, 55), (55, 55) | 4 (15.14) | -545 |
| 1013 | 5 | bal | +0.000 | 2 | 51 | 0.463 0.819 0.882 0.929 1.031 | 2 | (55, 55), (55, 55) | 4 (15.14) | -545 |
| 1013 | 4-class (ss_exact) | raw | - | - | 49 | [0.146, 1.012] | 1 | (55, 55), (55, 55) | 2 (15.20211778909207) | -84.6 |
| 5003 | 0 | raw | +0.233 | 1 | 65 | 0.693 0.833 0.867 0.897 0.948 | 0 | (65, 65), (65, 65) | 0 (-) | 0.811 |
| 5003 | 0 | bal | -0.000 | 2 | 55 | 0.403 0.704 0.803 0.860 0.934 | 0 | (65, 65), (65, 65) | 0 (-) | 1.3 |
| 5003 | 1 | raw | +0.000 | 5 | 51 | 0.091 0.694 0.780 0.813 0.888 | 0 | (65, 65), (65, 65) | 0 (-) | 1.59 |
| 5003 | 1 | bal | +0.000 | 5 | 51 | 0.091 0.694 0.780 0.813 0.888 | 0 | (65, 65), (65, 65) | 0 (-) | 1.59 |
| 5003 | 2 | raw | +0.000 | 2 | 61 | 0.708 0.877 0.903 0.913 0.953 | 0 | (65, 65), (65, 65) | 0 (-) | 1.04 |
| 5003 | 2 | bal | +0.000 | 2 | 61 | 0.708 0.877 0.903 0.913 0.953 | 0 | (65, 65), (65, 65) | 0 (-) | 1.04 |
