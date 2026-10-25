# Step 1: exact optimum of OpenAI's full Part-II system with free lengths (2026-10-20)

Scripts: `theta_star_sage/` (Sage 10.9, PPL exact LP, exact QQ certificate).

## Result

- **θ* = 0.87495706980** (RealField(200) cutting plane, converged to < 1e-22), i.e. **7/8 − 4.29·10⁻⁵**.
- Optimal lengths: l_x ≈ 0.3548781, l_y ≈ 0.4782835, ℓ ≈ 0.1668384, b ≈ 0.1234054, h ≈ 0.8119603,
  **M + ℓ = 1 exactly** (OpenAI's own family; OpenAI: 17/48, 23/48, 1/6, 1/8, 13/16).
- Exact certificate (`certify.sage`): θ = 87496/100000 with l_x = 0.35488, l_y = 0.47828, ℓ = 0.16684
  satisfies every constraint in exact rationals; high side checked on all of δ ∈ [1/50, 5/6], y ∈ [0, 1/2]
  by Bernstein subdivision (28 boxes), margin ≈ 1.2·10⁻⁶; low-side margin 1/300000.

## Binding constraints at θ*

1. Low side base: θ ≥ 1 − h/6 + b/12 = 5/6 − ℓ/6 + M/12.
2. **Row-norm case-2 penalty** θ ≥ base + (M + ℓ − 1)/2, i.e. it forces M + ℓ ≤ 1 (see below).
3. High exponent E(h) ≤ 0 at δ* ≈ 0.3885837, y = 0 (x = 1/2, full amplitude q = δ/2), R = R_*(δ*, 0).

Slack: Gram (11b/6 ≤ l_y − ℓ, slack 0.086), supply 7h ≤ 37ℓ (0.49), small rows (0.098),
floor bin (0.006), row-norm loss (1+3ℓ−2M)/8 (0.021), X' ≥ 1, Q ≥ 1. OpenAI's d ≤ 1/2 no-slot
range does not bind either.

## The penalty in the task is wrong in the same way as the retracted row-norm loss

The task's "M − 1 penalty P ≥ (l_x + l_y − 1)/2" is the unmarked Part-I moment (z_a = ℓ' = 0,
N_* = 1, eq:completed-moment). In the compensated row norm (lem:probe-row-norm) the paper
discards the branch max(H, v + ℓ_b) = v + ℓ_b using T_d ≤ H − 3d, which is M' + ℓ' − 1 = −3d, true
only when M + ℓ = 1. In general T_d ≤ H + (M + ℓ − 1) − 3d. An exact LP over all dyad parameters
of lem:reflected-energy (eq. 4.6; `rownorm_lp.sage`, matches a closed form on 300 random points) gives

  energy − M' ≤ max(0, (1+3ℓ'−2M')/4, (3+5ℓ'−6M')/12, **M'+ℓ'−1**, min(ℓ'−M'/2, (3ℓ'−1)/2), (M'+4ℓ'−2)/3),

attained, e.g., at O = 0, H = M', z_a = ℓ', v = T_d = 2M' + ℓ' − 1 (dual longer than the rows; the
hybrid large sieve then pays N·B, not K). With f(d) = −d all branches peak at d = 0, so the θ loss is
½·max(...) at (M, ℓ). The M'+ℓ'−1 branch gives **P ≥ (M + ℓ − 1)/2**, not (M − 1)/2.

Consequences:
- The 31/36 design (l_x = l_y = 1/2, ℓ = 1/3, M + ℓ = 4/3) has energy excess 1/3, so θ there is
  31/36 + 1/6 = 37/36. With the task's penalty the full system's optimum is exactly 31/36 at that point
  (the high side is slack there), so 31/36 hinges entirely on the z_a = 0 slip.
- Low-side-only wall with the general row norm: **13/15** at ℓ = 1/5, M = 4/5 (l_x = 13/40, l_y = 19/40).
- With the high side included, the optimum is pulled back to θ* = 0.8749571.

## Other notes

- Row counts (Lean `SevenEighths.Endpoint.balancedRowCount`) do not depend on the lengths. Lengths
  enter the count only through the supply condition ℓ/h > 7/37. They depend on θ only via the plain
  capacity baseline 2/9 = 1/(6·3/4). For θ ≤ 7/8, OpenAI's Δ/4 comparison stays valid, and using
  1/(6(2θ−1)) instead changes θ* by ~1e-6.
- Any meaningful gain needs one of these:
  (a) better high-side counts at δ ≈ 0.39, x = 1/2 (e.g. the α, c_M inputs of `Bridge.GoldenEndpoint`,
  which are hypotheses);
  (b) a new bound for the case-2 dyads (dual length > row length), which would make the 13/15 low wall
  reachable.
  Neither is a re-proof of an existing OpenAI lemma.

Status: stopped before Lean work, per the task ("if θ* is not meaningfully below 7/8, stop and
report"). No repo files changed.

## Lean progress (same day, after Tom: "work in Lean")

Compiled, standard axioms only (lean-lsp diagnostics), not committed:
- `OAI/Bridge/GeneralRowNorm.lean`
  - `general_reflected_exponent`: OpenAI's row-norm core (`ProbeLowReflected.compensated_reflected_exponent_with_length`)
    for any M, ℓ with M + ℓ ≤ 1. Bound: M' + ((1+3ℓ'−2M')/4)₊ + 40ε.
  - `long_dual_breaks_row_norm`: M + ℓ > 1 gives exponent ≥ M + (M+ℓ−1), refuting the (M−1)/2 model.
- `OAI/Bridge/EndpointTheta.lean`
  - narrow geometry: l_x = 17/48, h = 13/16, ℓ = 1/6, c = −11/16 unchanged; l_y = 5747/12000,
    θ = 41999/48000 = 7/8 − 1/48000.
  - `new_endpoint_margin`: E < −1/40000 on δ ∈ [0, 5/6], y ∈ [0, 1/2], by a completed square with a
    positive-coefficient discriminant.
  - `low_side_new`, `low_tuple_exponent_new`, `new_low_lengths`, `new_row_length`.
- Full system with ℓ fixed at 1/6 (l_x free): θ* = 0.8749755. With l_x = 17/48 too: about 7/8 − 2.0e-5.

Assembly route: `Bridge.ProbeOnly.zeta_ne_zero_of_probe_bounds` (Euler clause filled for θ > 2/3) needs only
the low and high probe bounds at θ. OpenAI's theorem gives β ≤ 7/8, so the high side only has to cover
θ < β ≤ 7/8.

Remaining: the analytic layer. Census (`lean_edit_census_lyonly.txt`): 105 files carry l_y = 23/48, M = 5/6
row/XY exponents, or C(7/8) = 3/16 and must change. 185 files are touched if the hypotheses `7/8 < β` and
the margin literals (49/440640, 63/800, 17/48000, …) are counted. Many `7/8` and `5/6` hits are unrelated
(the `P^(−7/8)` slot error and the Gaussian centre `exp((s−5/6)²)`), so the edits are semantic.

## RESULT (same day): ζ(s) ≠ 0 for Re s > 41999/48000 = 7/8 − 1/48000, sorry-free, in place

Branch thesis-bridge, uncommitted. OpenAI's chain edited directly; no worktree, no copies.
`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re : ∀ {s : ℂ}, 41999/48000 < s.re → riemannZeta s ≠ 0`,
axioms [propext, Classical.choice, Quot.sound]; same for the Dirichlet version.
`QuasiRiemannCheck.lean` adds `Check.zeta_seven_eighths_minus` (hypothesis 7/8 − 1/48000 < Re s), standard axioms.
`lake build OAI.NumberTheory.DirichletL.Nonvanishing` builds all 7061 jobs; all OAI/Bridge modules build too.

Geometry: l_x = 17/48, h = 13/16, ℓ = 1/6, c = −11/16 unchanged; l_y = 5747/12000; M = 9997/12000.

What changed:
- Low side:
  - row-norm core: energy (9997/12000 − 2d) + 3d/4000;
  - `LowUnselectedMass.lowUnselectedMass_bound_rpow` (subset mass at power −1/2 + κ);
  - `LowCentralTuple` absorbs Z^{3d/8000} into L^{3/8000};
  - target 8999/48000.
- High side:
  - boundary 7/8 → 41999/48000 everywhere, including the Euler region; region exponents weakened
    (R 2209/1000 and 2239/1000, K 7749/10000 and 8249/10000, defect 363/200 → 18149/10000);
  - `Endpoint.new_balanced_endpoint_margin` (margin 1/40000);
  - `CentralExponent` with C₀ = −331/16000;
  - floor margin 1137/200000; small rows 789/8000 and 629/8000; B₀ = 207/125;
  - Δ ≤ 6001/48000;
  - `plain_zero_capacity` for κ ≤ 1 + 1/24000.
