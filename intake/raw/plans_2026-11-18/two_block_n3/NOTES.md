# two_block_n3: the two-block test one rung up (widen_core at n = 3)

Tom: "Yes, two-block n = 3". Quick test (not registered; `scratch/`): is the two-block certificate of
`compute/receipts/2026-11-08_level_three_block` (positive at `n = 2` from `N = 10`) numerically feasible at `n = 3`, i.e. for
`0 ≤ weilForm 3 g` on pole-free windows of level 4, the first instance of `RH.Stitch.TransferStep.widen_core_ge_three`?

## Setup
- Level `x = 4`, windows on `[−a, a]`, `a = log 4/2`; primes 2 and 3 (`m = 4` sits at the edge of the autocorrelation support,
  `F(2) = 0`), so the matrices are `weilForm 3` on level-4 windows, pole term dropped and replaced by the constraint `cᵀv = 0`.
- Matrices: `compute/sage/widen_budget/widen_budget.py`'s `level(…, 4, …)`, unchanged (exact w-space archimedean term, even
  Legendre modes `P_{2k}(w/a)`, exact autocorrelation cache `polys 60/80`); `fourier_bound` and `constrained_min` from
  `compute/sage/level_three_block/level_three_block.py`, unchanged, with the prime constant `C = Σ_{m<4} 2Λ(m)m^{−1/2} =
  √2 log 2 + (2/√3) log 3 = 2.2488` in place of `√2 log 2`.
- Two-block: `Q_κ = A + κ c cᵀ`, `V_N` the first `N` modes, `γ = ‖Q_V^{−1/2} B_VH‖²` on the complement truncated at `J′`.
  The certificate needs `γ ≤ μ`, `μ` a lower bound for `A` on the whole complement; the `n = 2` receipt's rule asks `γ ≤ μ/2`
  and a `J′ = 60 → 80` change of `γ` at most 10 %.
- New here, the complement bound in three forms (`scratch/mu_layer.py`). For unit `h ⊥ V_N`, `w = ĥ² dτ/(π‖h‖²)` on `τ > 0`
  is a probability measure with `w([0, T)) ≤ ε_N(T)` (Cauchy–Schwarz on the Legendre tail), and `A(h) = ∫ Ex dw`,
  `Ex(τ) = k(τ) − Σ_{m<4} 2Λ(m)m^{−1/2} cos(τ log m)`:
  (a) one threshold, `Ex ≥ k − C` (the `n = 2` receipt's `μ_F`): `max_T k(T) − C − (k(T) − k(0)) ε_N(T)`;
  (b) layer cake, `Ex ≥ k − C`: `k(0) − C + ∫ max(0, 1 − ε_N(T)) k′(T) dT`;
  (c) layer cake on the nondecreasing envelope `K̃(T) = inf_{τ≥T} Ex(τ)`: `K̃(0) + ∫ max(0, 1 − ε_N(T)) dK̃(T)`.
  (b) and (c) are `∫ Ex dw ≥ ∫ K̃ dw = K̃(0) + ∫ w((T, ∞)) dK̃(T)`; they are never below (a). Floats on a grid (step 0.02,
  envelope to `τ = 4000`); not enclosures.

## Numbers (`scratch/results.txt`; `J = 80`, dps 150)
- Photon-free minimum on `V_80`: `λ(4) = 9.8549·10⁻⁸` (widen_budget `9.855·10⁻⁸`). The low block is positive from `N = 12`,
  `λ₀ ≈ 1.0·10⁻⁷` (vs `9.8·10⁻⁴` at `n = 2`).

  | N | γ(80) | γ(60) | β₀²/λ₀ | μ (a) | μ (b) | μ (c) | γ/μ (a) | γ/μ (c) |
  |---:|---:|---:|---:|---:|---:|---:|---:|---:|
  | 16 | 0.423 | 0.419 | 0.166 | −0.364 | −0.141 | 0.096 | — | 4.4 |
  | 20 | 0.403 | 0.389 | 0.139 | −0.129 | 0.068 | 0.371 | — | 1.09 |
  | 24 | 0.367 | 0.355 | 0.110 | 0.062 | 0.240 | 0.558 | 5.9 | 0.66 |
  | 30 | 0.294 | 0.281 | 0.072 | 0.294 | 0.451 | 0.592 | 1.00 | 0.50 |
  | 40 | 0.233 | 0.220 | 0.033 | 0.593 | 0.726 | 0.960 | 0.39 | 0.24 |

- By the `n = 2` rule: passes at `N = 40` with the receipt's bound (a); with (c) at `N = 30` (0.496, on the edge) and `N = 40`.
  `N = 24` has `γ < μ` (c) but not `γ ≤ μ/2`.
- Control (prime weights × 1.01): the low block is not positive at any `N` or `κ` (constrained minimum `−4.13·10⁻³`), so it
  passes nowhere. Checks: (a) reproduces the `n = 2` receipt at level 3 (`0.6400, 1.1374, 2.0942` at `N = 10, 16, 40`, against
  `0.6398, 1.1371, 2.0942`); `Σ_j φ̂_j² = a + sin(2aτ)/(2τ)` to `2.9·10⁻¹⁵`; dps 100 against 150: `λ` agrees to `1.7·10⁻⁷`
  relative, `γ` to the printed digits.

## Reading
- The coupling is about the same as at `n = 2` (`γ ≈ 0.23–0.29` at `N = 30–40`; `0.19–0.22` there), and it is not carried by the
  ground direction (`β₀²/λ₀ = 0.03–0.07`) although `λ₀` is 10⁴ times smaller. What changes is the complement bound: the
  prime constant is `2.25` against `0.98`, so the receipt's bound (a) needs `N = 40`, and the layer-cake bound on the actual
  kernel (c) brings it to `N = 30`.
- Not converged: `γ` still grows with the truncation, `+4.5 %` (`N = 30`) and `+5.7 %` (`N = 40`) from `J′ = 60` to 80, by
  decreasing steps (`N = 30`: `0.247, 0.272, 0.281, 0.294` at `J′ = 40, 50, 60, 80`). The certificate needs `γ` over the
  infinite complement; the margin at `N = 40` (`γ/μ = 0.24` with (c)) is what that bound has to fit in.
- For Lean this route carries the obstacle `plans_2026-11-08/level_three/NOTES.md` records at `n = 2` ("Coupling"): the low
  block is polynomial pieces with a jump at the window edge, so the infinite-complement coupling needs an exact computation of
  `(I − P)Aφᵢ`, not Cauchy–Schwarz. Level 3 was closed in the kernel by the band route instead (`kernel_block/`,
  `RH.LevelThree.KernelBlock.pfLevel_three_kernel`); its level-4 run, `compute/receipts/2026-11-16_band_level_four`
  (registered, `data/` empty), has not been made.
- LMFDB not used: the level-4 form needs only the primes 2 and 3.

## The shell coupling: `CrossBound n` at n = 3, 4, 5 (Tom: "Measure it")
Today's split does not use the hypothesis `PFLevel n` of `widen_core_ge_three`; the split that does is the sealed shell door
`RH.Connections.WidenShell.posAt_succ_iff_crossBound_of_shell` (given `PFLevel n` and shell positivity, the step at `n` ⇔
`CrossBound n`: `B_n(a, e)² ≤ W_n(a) W_n(e)` for pole-free level-`n` windows `a` and pole-free shell windows `e`). Quick test
`scratch/shell_coupling.py` (output `scratch/shell_coupling.txt`):
- Pieces with disjoint supports: interior `P_{2j}(w/r)` on `|w| ≤ r = log(n)/2`, shell Legendre polynomials in `|w|` on
  `r ≤ |w| ≤ R = log(n + 1)/2`, each pole-free separately. The Lean shell starts at `log(n − ½)/2`; its overlap with the
  interior adds the pairs `a = φ`, `e = −φ`, whose ratio is exactly 1, so the disjoint pairs are the part with content.
- The form: the sealed Lévy form, `A(g, h) = k(0) f(0) + ∫₀^∞ ρ(u)(f(0) − f(u)) du − 2Σ_{m≤n} Λ(m)m^{−1/2} f(log m)`,
  `ρ(u) = 2e^{−u/2}/(1 − e^{−2u})`, by composite Gauss quadrature exact for the pieces; the interior block from
  `widen_budget.level(n)` at dps 60. Checks: the quadrature's interior block equals widen_budget's to `4·10⁻¹⁴`; the interior
  minimum is `λ(n)` (`9.455·10⁻⁴`, `9.907·10⁻⁸`, `3.17·10⁻¹²`); the joint split with one pole constraint gives
  `9.86·10⁻⁸` and `3.15·10⁻¹²` at `n = 3, 4` (widen_budget `λ(4) = 9.855·10⁻⁸`, `λ(5) = 3.126·10⁻¹²`).

  | n | ρ² = sup B²/(W(a)W(e)) | 1 − ρ² | next eigenvalue | ground direction alone | shell minimum |
  |---:|---:|---:|---:|---:|---:|
  | 3 | 0.990639 | 9.36·10⁻³ | 0.303 | 0.590 | 1.661 |
  | 4 | 0.999789 | 2.11·10⁻⁴ | 0.913 | 0.725 | 1.915 |
  | 5 | 0.9999902 | 9.8·10⁻⁶ | 0.9936 | 0.521 | 2.117 |

  (basis `N_i = 50` interior, `N_s = 40` shell; `1 − ρ²` changes by 0.3 %, 3 %, 4 % from `30/20` to `50/40`, downward.)
- Reading: `CrossBound n` holds at `n = 3, 4, 5` (`ρ² < 1`), and the shell's own positivity, open in Lean below `10¹⁰`, has
  room (`1.66 → 2.12`). The coupling saturates: the slack falls by a factor 44 and then 22 per step, and the second direction
  approaches 1 as well (`0.30, 0.91, 0.994`), so it is not one bad direction. The ground direction alone accounts for about
  half of `ρ²`. An all-`n` proof of the step in these coordinates cannot be Cauchy–Schwarz with a fixed loss. It has to be an
  identity, or use structure, that keeps `1 − ρ²` positive as it shrinks.
- The guess `1 − ρ ≲ λ(n + 1)/λ(n)` made before the run does not hold: `1 − ρ ≈ (1 − ρ²)/2` is about 45, 3 and 0.2 times that
  ratio (`1.0·10⁻⁴`, `3.2·10⁻⁵`, `2.6·10⁻⁵`). The argument behind it split the level-`(n+1)` ground state into two pole-free
  pieces, which the separate pole constraints do not allow.


### The step, direction by direction (`scratch/shell_spectrum.py`, output `scratch/shell_spectrum.out`; Tom: "Yes, the step")
The same coupling with its whole top printed (`N_i = 40`, `N_s = 30`, dps 60; `shell_coupling.py` with one print added). The slack
`1 − ρ_j²` of the eight most coupled directions:

| n | j = 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 9.37·10⁻³ | 0.697 | 0.870 | 0.901 | 0.916 | 0.929 | 0.941 | 0.959 |
| 4 | 2.12·10⁻⁴ | 0.0873 | 0.800 | 0.929 | 0.948 | 0.974 | 0.986 | 0.990 |
| 5 | 1.01·10⁻⁵ | 6.52·10⁻³ | 0.371 | 0.881 | 0.944 | 0.954 | 0.958 | 0.964 |

- Each step turns one more direction tight (slack below 0.5: one direction at `n = 3`, two at 4, three at 5). The directions that are
  already tight get tighter, by 44 and 21 (`j = 1`) and by 8 and 13 (`j = 2`) per step. So the level below, used through a
  Cauchy–Schwarz inequality, loses room in a growing number of directions at once.
- With three points the count of tight directions is not tied to the zeros. It matches the number of zeros below about `6n`
  (14.1 | 21.0 | 25.0, 30.4); `zero_model`'s reach `13x − 20` does not match it.
- `n = 6` is not run: the shell and cross blocks are floats, and the interior minimum there (`8·10⁻¹⁷`) is below their error.
- Levinson's `Cross L L′` (`RH.LevinsonStep`) has no room by its definition: for `u = v` supported in the overlap of the two copies,
  `weilSB u u² = weilS u · weilS u`, so the ratio 1 is attained at every `n`. The shell's overlap pairs `a = φ, e = −φ` (above) are
  the same equality. Each of the record's three splittings is a Cauchy–Schwarz inequality whose ratio is 1 or tends to 1.

## The prime-side sum of squares at n = 2, 3 (Tom: "try the prime side sum of squares at n = 3")
`scratch/zeta_magicW.py` (outputs `scratch/zeta_magicW_*.json`): the weighted dual certificate of `golden_four_magicW` /
`qi_four_magicW`, with ζ's own kernel `K = k(τ) − Σ_{m≤n} 2Λ(m)m^{−1/2} cos(τ log m)`, photon `Π_{log(n+1)}`, far frequencies
`s_j = log(n + 1) + δj`, and the certificate shape `(τ² + ¼)²(K + cΠ) + Σ d_j cos(τ s_j) ≥ m(τ² + ¼)²`. It is a sum of squares
for exactly `PFLevel (n + 1)`, because windows are even (`IsWindow.even`) and the pole moment is the pairing with `cosh(w/2)`,
the zero mode of `¼ − d²`. So every pole-free window `h` is `(¼ − d²)g` of a window `g`, `ĥ = (τ² + ¼)ĝ`, the far cosines
integrate to zero against `ĝ²`, and `W(h) − m‖h‖² = (1/π)∫ ĝ²·[certificate] ≥ 0`. By duality `m ≤ λ(n + 1)`.

| step | true optimum `λ(n+1)` | best LP `m` (D = 10⁴, 10⁵, 10⁶) | fine-grid min at D = 10⁶ | Σ\|d\| at 10⁶ | control × 1.01 (true optimum) |
|---|---|---|---|---|---|
| n = 2 (proved) | `+9.45·10⁻⁴` | `−0.104, −0.039, −0.020` | `−0.021` | `2.6·10⁸` (tail τ ≥ 40 fails) | `−0.024` (`−5.4·10⁻⁴`) |
| n = 3 | `+9.9·10⁻⁸` | `−0.112, −0.071, −0.045` | `−0.050` | `2.4·10⁸` (tail τ ≥ 120 fails) | `−0.053` (`−4.1·10⁻³`) |

(Best over the configurations run, `J ≤ 320`, `δ ≥ 0.025`; LP grid 0.005 / 0.01 on `[0, 40]` / `[0, 120]`, fine grid 10× finer;
HiGHS tolerances `10⁻¹⁰`; `J = 640` at `D = 10⁶` did not solve.)
- No certificate, even at the proved step n = 2. The margin creeps toward 0 as the coefficient cap grows (by a factor 1.6
  to 2.7 per decade of `D`), and by `D = 10⁶` the coefficients (`Σ|d| ≈ 2.5·10⁸`) break the tail bound.
- The family does not resolve the arithmetic. Prime weights × 1.01 make the form genuinely negative (`−5.4·10⁻⁴`,
  `−4.1·10⁻³`), yet the control lands only `0.004` and `0.008` below ζ. The family's own shortfall (`0.02–0.05`) is 20–50
  times the whole ζ-versus-control signal at n = 2 and `5·10⁵` times `λ(4)`.
- Contrast: the same family proves the golden and `ℚ(i)` forms at level 4 because their margins are `1.30` and `1.44`. ζ's
  form at level 4 has `10⁻⁷`; the finite-dimensional SOS (the 80-mode block above: `+9.855·10⁻⁸` for ζ, `−4.13·10⁻³` for the
  control) is the one that sees it.
- Reading: the dual function certificate, the prime-side SOS in Fourier form, has to approximate the zero measure
  `πΣδ(τ − γ)` modulo far frequencies (the explicit formula) and stay `≥ m` between the zeros. The closer `m` is to `λ(n+1)`,
  the larger the coefficients; with `λ` at `10⁻³, 10⁻⁷, 10⁻¹²` the sizes needed grow with the level. Same lesson as
  `2026-11-07_rung_two_magic` (unweighted, ℓ¹-capped, `−0.23`); the weight removes the cap but not the size.

## Is level 4 degenerate? (Tom: "level 4 is degenerate")
Quick tests `scratch/low_spectrum.py` (integer levels, `low_spectrum.txt`) and `scratch/level_scan.py` (real `x`, the body of
`widen_budget.level` with `a = log(x)/2` and the prime powers `m < x`; `level_scan.txt`; at `x = 4` it equals `level(4)`):
the lowest photon-free eigenvalues of the even form.

| x | μ₀ | μ₁ | μ₂ | μ₃ | μ₄ | μ₁/μ₀ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 9.451·10⁻⁴ | 0.663 | 1.063 | | | 702 |
| 4 | 9.855·10⁻⁸ | 2.057·10⁻³ | 0.528 | 0.877 | | 2.1·10⁴ |
| 5 | 3.126·10⁻¹² | 3.126·10⁻⁷ | 2.090·10⁻³ | 0.597 | | 1.0·10⁵ |
| 6 | 8.18·10⁻¹⁷ | 1.814·10⁻¹¹ | 5.61·10⁻⁷ | 3.48·10⁻³ | 0.505 | 2.2·10⁵ |
| 8 | 1.37·10⁻²⁶ | 1.44·10⁻²⁰ | 3.0·10⁻¹⁵ | 1.27·10⁻¹⁰ | 1.43·10⁻⁶ | 1.1·10⁶ |

(`J = 80`, dps 150; `J = 60` agrees to 3–4 digits.)
- The bottom is simple at every level 3–8. At level 4 two states sit below the band (`9.9·10⁻⁸` and `2.1·10⁻³`, with the
  band at `0.53`), a factor `2·10⁴` apart; no level has two nearly equal low eigenvalues.
- Real `x` from 3 to 6 in steps of 0.1: every eigenvalue falls smoothly, about a factor 2.5–3 per 0.1 in `x`, with no crossing
  and no visible kink at `x = 4` (`μ₀`: `2.96·10⁻⁷, 9.88·10⁻⁸, 3.42·10⁻⁸` at 3.9, 4.0, 4.1; `μ₁`: `4.35·10⁻³, 2.06·10⁻³,
  1.00·10⁻³`), nor where the prime powers 3, 4, 5 switch on.
- The structure that is visible: about one new state leaves the band per unit of `x` (at `x = 7`, where no new prime power
  enters, as well). At each integer level the newest small state sits near `2–5·10⁻³` and the band bottom near `0.5–0.6`, and
  each state then falls 4–5 decades per unit of `x`.
- Where 4 is degenerate in the record: rung 4 of the Hecke/fold ladder, `RH.HornWick.Cusp.ladderS_four` (`ladderS 4 = 2`, the
  edge `t² = 4d` where the Hecke polynomial's two roots coincide), the photon rung of `RH.FoldStepChase`
  (`foldStepAt_four_iff_quasiRH`). That ladder indexes rungs, not the window level `x`; nothing here connects the two.
  At window level 4 the half-width is `log 2`, the prime-2 shift, and the spectrum shows nothing special there.

## Put together: the ℚ(i) route (Tom: "put it all toegther and solve", "it already exists you are not connecting this")
The route the record already has: `RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_four` (sealed whole,
`Vendor/Whole/Nov16/QiCriterion.lean`, `WeilCriterionK` discharged) needs `PFLevelK n` for every `n ≥ 4`, where
`weilFormK = weilForm + weilFormChi` is the form of `ζ·L(·, χ₋₄)`, the Dedekind zeta of `ℚ(i)`.
- Levels ≤ 5 are kernel-checked (`RH.QiCheck.pfLevelK_four`, `RH.QiCheck5.pfLevelK_five`, intake).
- The level-6 dual certificate exists (`2026-11-16_qi_six_budget`), but the kernel check is about 12,000 pieces.
- Open input after level 5: `PFLevelK n`, `n ≥ 6`.
Quick test `scratch/kform.py` (output `scratch/kform.txt`): the `ℚ(i)` form on even Legendre modes by the Lévy form, with
`ρ_K(u) = (2e^{−u/2} + 2e^{−3u/2})/(1 − e^{−2u})`, `k₀ + k₀χ = ψ(¼) + ψ(¾) + log 4 − 2 log π`, and primes weighted
`Λ(m)(1 + χ₋₄(m))`. Then this folder's two-block test, with the layer-cake complement bound on the `ℚ(i)` kernel's envelope.
- The form reproduces the record: `λK = 1.507, 1.441, 0.367, 0.0216, 1.73·10⁻⁴` at levels 3, 4, 6, 8, 12 (record `1.51`,
  `1.44`, `0.37`, `0.0216`, `1.7·10⁻⁴`).
- Spectrum: `μ₀ = 1.18, 0.367, 0.093, 0.022, 5.5·10⁻³, 1.8·10⁻³, 6.5·10⁻⁴, 1.7·10⁻⁴, 2.7·10⁻⁵, 5.5·10⁻⁶, 4.8·10⁻⁷, 5.5·10⁻⁹,
  8.4·10⁻¹¹` at levels 5–14, 16, 20, 24. `μ₁` stays at 1.3–1.5 to level 8, then `1.0, 0.60, 0.29, 0.14` at levels 9–12 and
  `9.2·10⁻⁵` at level 20. So there is one small state to level 8, a second from level 9–12, a third near 16–24, against `ζ`'s
  one more per unit of level. The bottom falls about half a decade per unit of level (`ζ`: 4–5).
- Two-block (complements of 50 and 60 modes at levels 6–8, 100 and 120 at 10, 12):

  | level | low-block minimum | N where `γ ≤ μ/2` begins | `γ/μ` at N = 30 | at N = 60 |
  |---:|---:|---:|---:|---:|
  | 6 | 0.367 | 16 | 0.201 | |
  | 7 | 0.093 | 20 | 0.216 | |
  | 8 | 0.022 | 20 | 0.257 | |
  | 10 | 1.8·10⁻³ | 40 (0.383) | 1.70 | 0.317 |
  | 12 | 1.7·10⁻⁴ | 40 (0.464) | — (μ < 0) | 0.438 |

  `γ` changes by 1–4 % between the two complement sizes, except at `N = 40` for levels 6–8, where only 20 complement modes
  are left (9–13 %). No control: a 1 % change in the prime weights leaves this form positive, so it decides nothing here.
- Reading: on the `ℚ(i)` ladder the primal (matrix) certificate is cheap where `ζ`'s is not. The low block is positive by
  `O(10⁻¹–10⁻⁴)`, not `10⁻⁷`, so an exact `LDLᵀ` has room, and the shape works at every level tested from 6 to 12. It is
  a candidate replacement for the 12,000-piece dual check at level 6 and the way up the next rungs. For Lean it needs this
  folder's open items: the block entries as enclosures, a rigorous `ε_N(T)`, and the coupling over the infinite complement
  (the polynomial-piece edge obstacle of `plans_2026-11-08/level_three/`). Not RH: the route asks `PFLevelK n` at every `n`,
  and the margin still falls (half a decade per level, a new small state every few levels).

## Where the Hodge and code doors are decided (Tom: "we have this we hodge", "the photon ghost and now the code")
The record's Hodge doors are equivalences:
- `RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation`: one photon `H` with `B(H, H) > 0`, `B ≤ 0` on `H^⊥`, and
  `weilForm = −B(U g, U g)` on pole-free windows.
- `RH.CodeHodge.riemannHypothesis_iff_code_cells` (`plans_2026-11-18/hamming_hodge/`, intake): every Reed–Muller cube cell
  at every level `n ≥ 3` is `PFMat`, certified one cell at a time by code-basis dominance after the photon's payment.
That session found dominance holds on narrow cells and fails on broad ones, where the form is nearly null. The measurements
here say how many such directions there are:
- For `ζ`'s pole-free form at integer level `x = 3 … 8`, the eigenvalues below `5·10⁻³` number exactly `x − 2` (table
  above). The rest start near 0.5. The two-block test puts all of them in the first 12–30 even modes.
- For the `ℚ(i)` form, one to level 8, a second from 9–12.
Outside that cluster the two-block coupling has room (`γ/μ = 0.2–0.4`). So a Hodge or code certificate is needed only on
an `(x − 2)`-dimensional cluster per level for `ζ`, and on a 1-dimensional one to level 8 for `ℚ(i)`. A certificate by
dominance in a fixed basis has to align with that cluster, since a dominant matrix with a `10⁻⁷` eigenvalue needs a basis
vector along its near-null direction. Not tested: code cells on the `ℚ(i)` form; a code basis built from the cluster.

## The code-cell certificate on the ℚ(i) form (Tom: "Test it on ℚ(i)")
Quick test `scratch/qi_code_cells.py` (output `scratch/qi_code_cells.out`). `hamming_hodge`'s certificate (`RH.CodeHodge`:
photon-paid diagonal dominance in the RM(1, m) Hadamard basis) on its divisor-cube cells, for `weilFormK = weilForm +
weilFormChi` (record definitions: `archKernelChi = archOdd + log 4`, prime weights `Λ(n)χ₋₄(n)`), next to `ζ` on the
same cells. The cell's body is re-typed from `code_decoder.cell` with the kernel as a parameter; `gram`, `hadamard` and
`offfrac` are imported. The `ζ` rows reproduce `code_broad.out` (for example `2·3·5`, `δ = 0.01`: margin 1.961, `1.479 vs
0.553`).

| cube | δ where paid dominance last holds: ζ / ℚ(i) | photon-free margin at δ = 0.2: ζ / ℚ(i) | at δ = 0.5: ζ / ℚ(i) |
|---|---|---|---|
| 2·3·5 | 0.02 / 0.1 | `9.9·10⁻³` / `0.33` | `9.8·10⁻¹⁰` / `5.9·10⁻⁴` |
| 2·5·13 | 0.02 / 0.05 | `3.1·10⁻³` / `0.19` | `4.0·10⁻¹⁰` / `1.6·10⁻⁴` |
| 2·3·5·7 | fails at 0.02 / 0.02 | `6.0·10⁻⁷` / `0.052` | `1.5·10⁻¹³` / `3.5·10⁻⁸` |
| 2·5·13·17 | fails at 0.02 / 0.02 | `1.0·10⁻⁶` / `0.030` | rounding (`−7·10⁻¹²`, `G` ill-conditioned) / `5.6·10⁻⁸` |

- On `ℚ(i)` the certificate holds on wider windows than on `ζ`: 2–5 times the width on the 3-prime cubes, and at `δ = 0.02`
  on the 4-prime cubes, where it already fails for `ζ`. The margins on broad windows are `10²–10⁵` times `ζ`'s.
- It still fails on broad windows (from `δ = 0.2` on every cube, from 0.05 on the 4-prime ones). There the negative
  code-basis diagonal entries spread from the trivial character outward, as for `ζ`, and the off-diagonal fraction is
  larger than `ζ`'s (`0.57` against `0.33` on `2·3·5` at `δ = 0.5`).
- The Hodge index is 1 on every cell for both forms: one negative direction of the pole-free part, at almost the same
  eigenvalue on broad windows, where the archimedean term dominates.
- The cube on the primes that split or ramify in `ℚ(i)` (`2·5·13`) is not better than `2·3·5` (at `δ = 0.1` it fails,
  `1.09 vs 1.42`, where `2·3·5` holds, `1.61 vs 1.30`).
- Reading: `ℚ(i)` gives the code certificate room, but in the same place as before, the narrow windows. The broad windows,
  where both forms are nearly null and positivity is decided, are not certified by dominance in the code basis for
  either form. That matches the cluster picture above: the code basis is not aligned with the near-null directions.

## The ghost and the photon (Tom: "you not thinking about this corectorly", "the photon ghost")
The record's own coordinates for this:
- `RH.ZQSwitch.OneWindow.mathlibRH_iff_energy` (sealed): RH iff every finite span is photon-free positive and has the
  energy margin. With `A` the pole-free Gram and `c` the pole vector, the photon energy is `R = cᵀA⁻¹c`, and the margin
  says `R ≤ −½`.
- `posM_iff_ge_neg_two`: the whole form `A + 2ccᵀ ⪰ 0` iff `A ≥ −2` on `{c·u = 1}`.
- `widenCore_iff_energy`: the step is "at most one negative square" given a non-positive photon.
- `RH.Hodge.photonFree_of_index_le_one` and `index_le_one_of_photonFree`: photon-free positivity iff index ≤ 1 with
  the photon condition.
- `energy_mono`: the photon energy only grows as windows are added, while the added Schur complement is positive.
In physics words: `A` has one ghost, a single negative direction, and the pole term `2ccᵀ` cancels it exactly when
`1 + 2R ≤ 0` (`W = A + 2ccᵀ` loses `A`'s negative square iff `1 + 2R < 0`).

Quick test `scratch/ghost_index.py` (output `scratch/ghost_index.out`; 60 even modes; ζ at dps 120 from `widen_budget.level`,
ℚ(i) from `kform.matrices`). `e + 2 = inf{weilForm : M₀ = 1}`, so `1 + 2R = R(e + 2) ≈ −(e + 2)/2`.

| level | ghost `μ₁(A)` ζ / ℚ(i) | `μ₂(A)` ζ / ℚ(i) | `e + 2`, ζ | `e + 2`, ℚ(i) |
|---:|---:|---:|---:|---:|
| 2 | −1.29 / −0.85 | 0.582 / 2.56 | `2.4·10⁻³` | 0.725 |
| 3 | −2.17 / −2.08 | `9.46·10⁻⁴` / 1.53 | `8.49·10⁻⁸` | 0.084 |
| 4 | −2.84 / −2.69 | `9.88·10⁻⁸` / 1.47 | `1.10·10⁻¹²` | `7.9·10⁻³` |
| 5 | −3.33 / −3.12 | `3.15·10⁻¹²` / 1.26 | `1.31·10⁻¹⁷` | `4.9·10⁻⁴` |
| 6 | −3.80 / −3.65 | `8.2·10⁻¹⁷` / 0.379 | `1.02·10⁻²²` | `5.4·10⁻⁵` |
| 8 | −4.51 / −4.44 | `1.41·10⁻²⁶` / 0.0217 | `5.87·10⁻³³` | `1.57·10⁻⁶` |

- The index is 1 at every level for both forms: exactly one ghost, growing with the level (`μ₁ ≈ −1.3 → −4.5`).
- The photon energy is pinned at exactly `−½` for both, approached from below. That is the pole term's weight 2, the
  `EnergyMargin` boundary.
- ζ's `1 + 2R` (`−4.2·10⁻⁸, −5.5·10⁻¹³, −6.6·10⁻¹⁸` at 3, 4, 5) is `widen_budget`'s `1 + 2R(n+1)` column (`−4.24·10⁻⁸`,
  `−5.48·10⁻¹³`, `−6.5·10⁻¹⁸`), and `e + 2` is `additive_overdraft`'s pinned photon weight `2 − κ_min` (`8.5·10⁻⁸`,
  `1.1·10⁻¹²`, `1.3·10⁻¹⁷`): three receipts of one number.
- `μ₂(A)` equals the photon-free minimum to the digits shown, so the index is no more robust than photon-free positivity.
  Each level has one delicate number, seen three ways (`μ₂`, `1 + 2R`, `λ`).
- Reading: the ghost and the photon form a pair whose total norm tends to zero, like the scalar-longitudinal null state of
  Gupta–Bleuler. RH is the statement that the cancellation never overshoots (`1 + 2R ≤ 0` at every level). `energy_mono`
  makes `R` rise level by level for as long as no second ghost appears. Nothing here bounds the limit from the prime side.

## The family over the conductor N (Tom: "the gram matrix ... lmfdb ... the l functions ... model ... changing with N")
Quick test `scratch/kfamily.py` (output `scratch/kfamily.out`). The ghost-photon numbers for the Dedekind zetas
`ζ·L(·, χ_D)` of 28 quadratic fields, `N = |D| ≤ 47`, at levels 4, 6, 8, 50 even modes:
- even `χ`: `ψ(¼)`, `ρ = 2e^{−u/2}/(1 − e^{−2u})`;
- odd `χ`: `ψ(¾)`, `ρ = 2e^{−3u/2}/(1 − e^{−2u})`;
- `log N` in the constant, prime weights `Λ(n)(1 + χ_D(n))`;
- `D = −4` reproduces `kform.py`.
LMFDB data (`scratch/lmfdb_quadratic.json`, the SQL in the file): the lowest zero `z₁` and the central value of each
`L(·, χ_D)`, from `lfunc_lfunctions`.
- The index is 1 for every field and level, with one exception: `ℚ(√−43)` at level 4 has index 0. Its pole-free form is
  already positive definite there, because every prime below 43 is inert and drops out of the prime sum.
- The room in the photon cancellation, `|1 + 2R|` at level 8, runs from `9.4·10⁻⁹` (`D = −3`) to `3.3` (`D = −43`). Its
  logarithm against the data:
  - against `z₁`: correlation `−0.988`;
  - against `log N`: `0.933`;
  - against the photon-free minimum: `0.891`;
  - against `log L(½, χ_D)`: `0.461`.
  The lowest zero sets it: `z₁ = 8.04, 6.02, 6.65` (`D = −3, −4, 5`) give `|1 + 2R| = 9·10⁻⁹, 8·10⁻⁷, 1.6·10⁻⁶`, and
  `z₁ = 0.84, 1.32, 1.52` (`D = −43, −40, −19`) give `3.3, 1.3, 0.58`.
- Reading: the closer the field's lowest zero is to the real point, the further the ghost-photon pair is from null, and
  the more room positivity has. It matches `plans_2026-11-17/zero_model/` (a level sees a stretch of zeros). The room is
  a statement about the zeros the level can see, measured here; nothing here derives it from the prime side.

## The codes at the spin-axis levels (Tom: "golay at leech", "different levels of D that it will compress")
Where the Golay code is in the repository: `intake/raw/thesis_rh/lean_rh_final/ClassicalRH/Confluence/GolayLeechChain.lean`
(thesis intake, not in the DAG). It wraps the vendored sphere-packing corpus's
`SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayConcrete` and `Thm15.Lemma21.LeechIsometry`:
- `golay_code_exists`, a length-24 code with `minDist ≥ 8`;
- `equality_case_lattice_is_leech`, the lattice built from it is the Leech lattice;
- `equality_case_shell_is_leech_minvectors`.
`plans_2026-11-07/zq_switch/NOTES.md` notes 23 as the Golay prime and the record's ladder `d = 8, 16, 24, 32`. The sealed
`spinAxis D = (D − 1)/2` puts Hamming/E₈ at level 7/2 (where the sealed band certificate stops), BW₁₆ at 15/2, and
Golay/Leech at 23/2 and 31/2.

Quick test `scratch/d_levels.py` (output `scratch/d_levels.out`): ζ (exact cache, dps 120, 60 modes) at `x = 3.5, 7.5 ± 0.2`;
`ℚ(i)` (floats) at `x = 3.5, 7.5, 11.5, 15.5 ± 0.2`.
- Nothing happens at those levels. Every low eigenvalue falls by a constant factor per step through them: ζ's `μ₀` by
  0.61 per 0.05 at 3.5 and by 0.56 at 7.5, `ℚ(i)`'s by 0.998, 0.929, 0.938, 0.948. There is no kink and no jump.
- The photon cancellation `e + 2` and the count of small states vary smoothly (a count changes only where an eigenvalue
  crosses the chosen threshold).
- So the codes do not show as special levels of the window form. If they compress the form, it has to be through a map or
  a basis, as `hamming_hodge` does with the Reed–Muller cells, not through the form at `x = (D − 1)/2`. Not tested: a
  Golay-code cell, the 24-point analogue of the divisor cube.

## The Golay cell (Tom: "Build the Golay cell")
Quick tests `scratch/golay_basis.sage.py` (`golay_basis.json`) and `scratch/golay_cell.py` (`golay_cell.out`).
- **The code.** Turyn's construction `{(a + x, b + x, a + b + x) : a, b ∈ H, x ∈ H′}` on three extended Hamming codes. `H` is
  RM(1, 3) on the divisor cube of 30, and `H′` a relabelling with `H ∩ H′ = {0, 1}`. Sage gives `[24, 12, 8]`, the Golay code:
  the code side of `E₈³ → Leech`.
- **The basis.** The Paley Hadamard matrix of order 24 (quadratic residues mod 23, rows spanning the extended QR code, also
  `[24, 12, 8]`), carried onto the Turyn coordinates by a permutation equivalence. All 24 rows are Turyn codewords, and
  `M Mᵀ = 24 I`, so this is an orthonormal basis of Golay codewords.
- **The cell.** 24 windows: three divisor cubes of `2·3·5` at bases 1, 7, 11 (`b` at `±log(βd)`, `hamming_hodge`'s bump).
  Inside a block the primes 2, 3, 5 flip coordinates, as in the Hamming cell. Between blocks the prime 7 couples 0 and 1,
  and 11 couples 0 and 2.

| form, δ | margin | Golay basis off-diag / three-Hamming / median over 300 other labellings of the 24 points (seed 20261118) | paid dominance: Golay | three-Hamming |
|---|---|---|---|---|
| ζ, 0.005 | 1.55 | 0.318 / 0.236 / 0.322 | fails (1.29 vs 3.02) | holds (2.02 vs 1.74) |
| ζ, 0.02 | 0.56 | 0.475 / 0.362 / 0.478 | fails | fails |
| ζ, 0.2 | `4.4·10⁻⁹` | 0.884 / 0.724 / 0.906 | fails | fails |
| ℚ(i), 0.005 | 6.48 | 0.171 / 0.069 / 0.172 | holds (7.95 vs 2.79) | holds (6.86 vs 1.25) |
| ℚ(i), 0.02 | 3.41 | 0.272 / 0.170 / 0.277 | holds | holds |
| ℚ(i), 0.05 | 1.30 | 0.422 / 0.346 / 0.439 | fails | fails |

- The Golay basis in this labelling does not organise the form. Its off-diagonal share equals the median over the other labellings of the
  24 points at every width, while the block-diagonal basis of three Hamming codes is better at every width. Paid dominance
  in the Golay basis fails for ζ at every width, even the narrowest, where the three-Hamming basis holds.
- Why, as measured: the form's structure is the prime flips, one coordinate at a time inside each cube. The Hamming
  characters diagonalise that. The Golay codewords mix the three blocks symmetrically, and the primes do not (7 couples
  blocks 0 and 1, 11 couples 0 and 2, nothing couples 1 and 2).
- The labelling is one choice: Sage's permutation equivalence carries the Paley basis onto the Turyn code, and any
  automorphism of the code gives another. The basis tested is derived, but not from the primes.
- What this does not settle: other gluings (other block primes, a cell where the primes act as Golay automorphisms, the
  quadratic-residue labelling on `P¹(F₂₃)` with windows chosen by the residues), and the near-null broad windows, where
  every basis fails.

## The sheet swap: where ζ hides, and what the other sheet does there (Tom: "we have the sheet swap")
The sheets are calculated. `RH.Plans.SheetSwap.parExp = {1, 11, 19, 29}` and `perpExp = {7, 13, 17, 23}` are the eight
E₈ exponents (the units mod 30) split by the quadratic character mod 5 (`±1` against `±2` mod 5), and ×7 swaps them
(`seven_swaps_exps`). In a Dedekind form `W_K = W_ζ + W_χ` the same split is the prime weight `1 + χ(p)`: primes that keep
the sheet (`χ(p) = 1`) count twice, and primes that swap it (`χ(p) = −1`) cancel between the sheets. The Golay code is
the same picture at 23: quadratic-residue multipliers mod 23 are automorphisms of the extended QR code, and non-residues
carry it onto its conjugate.

Quick test `scratch/sheet_fill.py` (output `scratch/sheet_fill.out`; 50 modes, floats). On ζ's photon-free low
eigenvectors `v_k` (unit norm, `μ_k` from `9.5·10⁻⁴` down to the float floor), the other sheet's value `W_χ(v_k)`:

| level | ζ's `μ₀, μ₁` | `W_χ` on them: χ₅ (golden) | χ₋₄ | χ₋₂₃ (Golay) | χ₋₄₃ | K-form minimum: χ₅ / χ₋₄ / χ₋₂₃ / χ₋₄₃ |
|---:|---|---|---|---|---|---|
| 3 | `9.5·10⁻⁴`, 0.66 | 1.91, 3.08 | 1.54, 2.46 | 3.14, 3.80 | 4.06, 5.24 | 1.77 / 1.51 / 3.14 / 3.93 |
| 4 | `9.9·10⁻⁸`, `2.1·10⁻³` | 1.79, 2.33 | 1.49, 2.10 | 3.14, 3.14 | 3.94, 4.48 | 1.30 / 1.44 / 3.14 / 3.45 |
| 5 | `3.2·10⁻¹²`, `3.2·10⁻⁷` | 1.73, 2.09 | 1.48, 1.89 | 3.14, 3.14 | 3.89, 4.24 | 0.76 / 1.18 / 3.14 / 2.91 |
| 6 | `8·10⁻¹⁵`, `1.8·10⁻¹¹` | 1.70, 1.98 | 1.47, 1.80 | 3.14, 3.14 | 3.86, 4.14 | 0.31 / 0.37 / 2.94 / 2.63 |
| 8 | float floor | 0.93, 2.15 | 1.12, 1.62 | 3.26, 3.19 | 3.14, 4.33 | 0.036 / 0.022 / 2.44 / 2.46 |

- On every near-null direction of ζ, the other sheet is positive of order 1, for each of the four characters at each
  level. The sheets do not hide in the same place: ζ's near-null cluster is covered by `L(χ)`'s form.
- The Dedekind form's own small direction is elsewhere: its minimum is below `W_χ` on ζ's states, so it is a direction where
  neither sheet alone is small. That is why these forms have room (the `ℚ(i)` and golden ladders).
- For χ₋₂₃ the other sheet is `3.136` on ζ's low states at levels 4–6, and the `ℚ(√−23)` form's minimum is `3.1358, 3.1355`
  at levels 4, 5, against `log 23 = 3.1355`. Measured, not explained.
- What it is not: the covering gives the Dedekind ladder its room. RH for ζ still needs `W_ζ ≥ 0` itself, and `W_K ≥ 0`
  at every level is RH for ζ and GRH for `L(χ)` together.

## The sheet identity (Tom: "it is pretty importat to chase this")
The `log 23` plateau is an exact identity. For an odd quadratic character `χ` of conductor `N`, on level-`x` windows:

`W_χ(g) = (W_ζ(g) − 2M₀²) + (1/π)∫ĝ² π sech(πτ) + log N·‖g‖² + 2Σ_{n<x} Λ(n)(1 − χ(n)) n^{−½} A_g(log n)`.

- **The kernel half.** ζ's kernel is `contKernel − flipKernel` (`RH.HornWick.Wick.weilForm_wick`, `flipKernel = (π/2)sech(πτ)`).
  The odd character's kernel is `contKernel + flipKernel + log N`: the reflection formula, sealed as
  `RH.Plans.DedekindGaussian.archKernelChi_sub_archKernel` (`π sech(πτ) + log 4`) and
  `RH.EisChain.archKernelChi3_sub_archKernel` (`+ log 3`). The sheet swap reverses the sign of the Wick flip kernel.
- **The prime half.** `1 − χ(n)` is 0 for split prime powers, 2 for inert ones and 1 for ramified ones: only the swapped
  primes separate the sheets.
- **Why `log 23`.** For `χ₋₂₃` every prime power below 5 splits (2 and 3 are quadratic residues mod 23). So at levels 3–5,
  `W_χ = W_ζ − 2M₀² + flip + log 23`, the `ℚ(√−23)` form is `2W_ζ − 2M₀² + flip + log 23`, and its photon-free minimum is
  `log 23` plus ζ's near-null value plus the flip form on it (`3.1358` and `3.1355` against `3.13549`). From level 6, the inert 5 enters.

Checked numerically (`scratch/sheet_identity.py`, `sheet_identity.out`): the residual of the matrix identity is `4·10⁻¹³`
to `1.4·10⁻¹²` (rounding) for `D = −23, −4, −3, −43` at levels 3, 4, 5, 6, 8, 12.

In Lean, for `χ₋₄`: `SheetIdentity.lean` (namespace `RH.Connect.SheetIdentity`, 5 theorems; `SheetIdentity.out`, every
theorem on `[propext, Classical.choice, Quot.sound]`):
- `primeCombChi_eq`: `primeCombChi = primeComb − swapComb`, where `swapComb x g = Σ Λ(n)(1 − χ₋₄(n)) n^{−½} A_g(log n)`.
- `integrableOn_flip`: the flip term is integrable when `ĝ²` is.
- **`weilFormChi_eq_sheet`**: `weilFormChi x g = (weilForm x g − 2 M₀²) + flipFormChi g + log 4·(1/π)∫ĝ² + 2 swapComb x g`,
  given `ĝ²·archKernel` and `ĝ²` integrable on `(0, ∞)`.
- `weilFormK_eq_sheets`: `weilFormK = 2 weilForm − 2M₀² + flipFormChi + log 4·(1/π)∫ĝ² + 2 swapComb`.
- `flipFormChi_nonneg`.

**The door** (Tom: "write the door that applies the sheet identity"; same file, now 8 theorems, all on standard axioms):
- `weilFormK_eq_sheets_of_window`: the identity on any window, with no hypotheses, since windows carry the integrability
  (the sealed `RH.Bet.integrableOn_sq_arch` and `RH.OddPrimeTwo.integrableOn_sq_one`).
- `SheetExcess x`: on every pole-free window of level `x`, `flipFormChi g + log 4·(1/π)∫ĝ² + 2 swapComb x g ≤ weilFormK x g`.
- `pfLevel_iff_sheetExcess`: `PFLevel x ↔ SheetExcess x`, because on a pole-free window the `ℚ(i)` form minus its sheet
  correction is `2 weilForm`.
- **`riemannHypothesis_of_sheetExcess`**: `SheetExcess n` at every integer `n ≥ 4` gives Mathlib's `RiemannHypothesis`,
  onto the sealed `RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four`.
Open input: `SheetExcess n` for `n ≥ 4`. It is `PFLevel n` exactly, so RH-strength; it is the live ladder read through the
`ℚ(i)` form, where the `L(·, χ₋₄)` sheet (the flip term with its sign reversed, the conductor, the swapped primes) has to
cover what ζ's sheet would lack.
Sealed whole with its door (Tom: "seal it with its route"): `Vendor/Whole/Nov18/SheetIdentity.lean`, by
`scripts/seal_whole.py seal SheetIdentity`; `lake build Vendor` passes and all 8 theorems are on
`[propext, Classical.choice, Quot.sound]`.

Reading: the two sheets are one form. They differ by a positive flip term, the conductor, and the primes the swap moves.
The Dedekind ladder's room is that difference. ζ alone is the sheet with the flip term subtracted and no conductor.

## Not in git
`scratch/cache{40,60,80}.json` (`widen_budget.py polys 40|60|80 <cache>`, 22 s, 210 s, 1380 s) and `scratch/mats*.json`
(`two_block_n3.py mats`, 9 s each), regenerable; except `scratch/mats80_dps100.json`, which is in git because
`plans_2026-11-18/hamming_hodge/scratch/code_map.py` reads it.
