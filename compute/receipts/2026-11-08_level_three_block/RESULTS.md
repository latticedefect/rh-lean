# level_three_block — results

VERDICT: positive

The registered rule's report is `data/tables.md` (`VERDICT-RULE: positive`). Precision dps 100 vs 150: identical on γ, μ_fin, λ₀.
Checks: `Σ_j φ̂_j(τ)² = a + sin(2aτ)/(2τ)` to 2.6e−15; scipy against mpmath `t_N` to 1.1e−14; `k(0) = −5.3721834192`.

| N | best κ | λ₀ (Q_κ on V_N) | γ(80) | γ(60) | β₀²/λ₀ | μ_F (T) | γ/μ_F | pass |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 6 | 1e5 | 1.3229e−3 | 0.6156 | 0.6146 | 0.4222 | 0.0904 (20) | 6.81 | no |
| 8 | 1e5 | 9.8438e−4 | 0.2803 | 0.2762 | 0.0839 | 0.4010 (26) | 0.699 | no |
| 10 | 1e5 | 9.7692e−4 | 0.2673 | 0.2621 | 0.0702 | 0.6398 (33) | 0.418 | yes |
| 12 | 1e4 | 9.6569e−4 | 0.2824 | 0.2772 | 0.0519 | 0.8335 (40) | 0.339 | yes |
| 16 | 1e5 | 9.5195e−4 | 0.2743 | 0.2699 | 0.0195 | 1.1371 (54) | 0.241 | yes |
| 20 | 1e4 | 9.4858e−4 | 0.2294 | 0.2248 | 0.0108 | 1.3715 (68) | 0.167 | yes |
| 24 | 1e5 | 9.4791e−4 | 0.2064 | 0.1998 | 0.0092 | 1.5624 (82) | 0.132 | yes |
| 30 | 1e5 | 9.4670e−4 | 0.2238 | 0.2176 | 0.0055 | 1.7953 (103) | 0.125 | yes |
| 40 | 1e5 | 9.4582e−4 | 0.1876 | 0.1758 | 0.0027 | 2.0942 (138) | 0.090 | yes |

Control (prime weight × 1.01): `Q_κ` is not positive on `V_N` for any `N` and any registered `κ` (its constrained minimum on
`V_80` is −5.44e−4), so it passes nowhere.

## Reading (written after the run; the verdict above is the registered rule's)
- The two-block shape works numerically from `N = 10` (ten even Legendre modes, degree ≤ 18): the low block is positive with
  `λ₀ ≈ 9.8e−4`, the coupling to everything above is `γ = 0.27`, and the complement bound is `μ_F = 0.64`, so
  `μ_F − γ ≈ 0.37 > 0`. The margin grows with `N`: `γ/μ_F = 0.42` at 10, 0.24 at 16, 0.09 at 40.
- The coupling is not carried by the ground direction: `β₀²/λ₀ = 0.07` of `γ = 0.27` at `N = 10`. The edge worry of
  `level_three/NOTES.md` (the ground state does not vanish at the edge) does not bite at these sizes.
- What is still numerical: `γ` is computed with the complement truncated to 80 modes (+2 % from 60 to 80 at `N = 10`); `μ_F`
  is the Fourier bound valid on the whole complement, but its `ε_N(T)` is a float quadrature. Both have more than 2× slack
  at `N = 10` and 11× at `N = 40`.
- What the Lean certificate needs, in order: (1) the form on non-smooth even functions on `[−a, a]` (the low block lives on
  polynomials, which are not windows), with the window identities `weilForm_two_fourier`, `arch_eq_levy` extended to it;
  (2) the `N × N` block's entries as rational enclosures and an exact `LDLᵀ`; (3) the complement bound from `archKernel_mono`
  and a rigorous `ε_N(T)` (spherical Bessel tails); (4) a rigorous bound on the coupling `γ` over the infinite complement.
- This is level 3 only, the first open rung of `widen_core`, not RH.
