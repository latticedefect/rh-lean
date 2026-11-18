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

## Not in git
`scratch/cache{40,60,80}.json` (`widen_budget.py polys 40|60|80 <cache>`, 22 s, 210 s, 1380 s) and `scratch/mats*.json`
(`two_block_n3.py mats`, 9 s each), regenerable.
