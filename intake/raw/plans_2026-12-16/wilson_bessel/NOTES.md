# wilson_bessel (2026-12-16)

Tom, 2026-12-16: "Prove the open half", then "Build it" (positivity and the spin-1 case first; Seth Schultz's PDF for
the general step). The open half is `RH.WilsonHecke.WilsonBelowEdge`: `0 < W_k < H_k` for `k ≥ 2` when
`r1 β = sech η`, `β, η > 0`.

## In the tree

`Vendor/Whole/Dec16/WilsonBessel/WilsonBessel.lean`, `RH.WilsonBessel`, 29 theorems and 7 definitions, standard axioms
(axioms.out), on `RH.WilsonHecke` (and through it `RH.HeckeAngleLaw`, `RH.ClassGaugeBridge`, `RH.BoostRotation`) and
Mathlib's `ParametricIntervalIntegral`.

- `bJ n x = ∫₀^π e^{x cos θ} cos nθ dθ` (`= π I_n(x)`); `hasDerivAt_expIntegral` (dominated differentiation under the
  integral); `bJ_rec` (`x(J_n − J_{n+2}) = 2(n+1)J_{n+1}`, by parts); `hasDerivAt_bJ_zero`, `hasDerivAt_bJ_succ`,
  `hasDerivAt_bJ` (`J_n' = J_{n+1} + (n/x)J_n`); `bJ_succ_zero`.
- `bP`, `dfac`, `bP_ibp`, `bJ_poisson` (`(2n−1)!! J_n = xⁿ ∫ e^{x cos θ} sin^{2n}θ`), `bP_pos`, `bJ_pos`.
- `classMoment_eq`, `classZ_eq`, `decayRatio_eq` (`decayRatio k β = J_{k+1}(2β)/J₁(2β)`), `decayRatio_pos`.
- `pos_of_barrier` (if `g a > 0` and `g' > 0` at every zero on `[a, b]`, then `g b > 0`; first zero by `sInf`, the slope
  from the left).
- `mR = J₂/J₁`, `r1_eq_mR`, `mR_pos`, `mR_lt_one`, `hasDerivAt_mR` (Riccati `m' = 1 − m² − 3m/x`).
- `gW = m(4 − m²) − x(1 − m²)`, `gW'`, `hasDerivAt_gW`, `gW'_pos_of_zero` (certificate:
  `x(1 − m²)G' − m³(1 − m²)(2 + m²) = (m − 1)(m + 1)(3 + 2mx − m²)·G`), `gW_pos_small` (`(0, 1]`, from
  `J₃ < xJ₂/6`, `J₂ < xJ₁/4`, `6xJ₁ < J₂(24 + x²)`), `gW_pos`.
- `boostChar_two`, `wilson_two_lt_edge` (`W₂ < H₂`), `sandwich_two` (`0 < W₂ < H₂ < W₁²`).
- `WilsonBelowEdgeFromThree` (open), `wilsonBelowEdge_of_fromThree`: the open half is now exactly `W_k < H_k`, `k ≥ 3`.

## k ≥ 3: the reduction (not proved)

Write `r_n = J_{n+1}/J_n` and `h_n = H_n/H_{n−1} = ((n+1)/n) sinh nη / sinh (n+1)η`; `r_1 = h_1` by the matching. Claim
`r_n < h_n` for `n ≥ 2` (then `W_k = Π r_n < Π h_n = H_k`). By induction on `n`, a barrier in `x`:
`Δ_n = h_n(η(x)) − r_n(x) > 0` near `x = 0` (`r_n < x/(2(n+1))`, `h_n ≥ ((n+1)/(2n)) m`, `m > 6x/(24 + x²)`). At a first
zero, the Riccati equations `r_n' = 1 − r_n² − (2n+1)r_n/x` and `η' = 3/(x tanh η) − sinh η` give `Δ_n' = α + β/x`,
and the previous step with `r_n = 1/r_{n−1} − 2n/x` gives `x ≤ X_n = 2n/(1/h_{n−1} − h_n)`. So it suffices that, for
every `n ≥ 2`, `η > 0`:
- `1/h_{n−1} − h_n > 0` (this is `n tanh η > tanh nη`, `RH.WilsonHecke.tanh_step_lt`);
- `β = (2n+1)h_n + 3h_n' coth η > 0` (tight at leading order as `η → 0`);
- `α + β/X_n > 0`, `α = −h_n' sinh η − (1 − h_n²)`.

`k3_barrier_check.py` (output `k3_barrier_check.out`): all three hold for `n = 2..40`, `η = 10⁻³..10²`, relative margin
at least 0.2. `k3_barrier_poly.py`: times its positive denominators, the last is an antisymmetric Laurent polynomial in
`T = e^{nη}`, `t = e^{η}`, i.e. a sum of eleven `sinh(kη)` (`k ∈ {1, 3, 5, 2n−3, …, 2n+5, 4n−1, 4n+1, 4n+3}`) with
coefficients polynomial in `n`; it does not factor. `k3_taylor.py` (`k3_taylor.out`): its Taylor coefficients in `η`
vanish identically through order `η⁷`; the first nonzero is `4032 n³(n−1)²(n+1)³(n+2)(2n+1)` (order `η⁹`), and the
next four are positive at n = 2, 3, 4, 10. A proof for all `n` by this barrier is open. Seth Schultz's paper proof of
the whole chain (his Wilson-Hecke note, p. 2) takes a different route: an ODE comparison with integrating factor
`x^{k+1} J₁` and the bounds `m ≤ c U_m'(c)/U_m(c) ≤ m(m+2)/3` on `c ≥ 1`. It was read and checked on 2026-12-18 and built
on 2026-12-19 as `RH.WilsonEdgeODE` (`Vendor/Whole/Dec18/SethWilsonNotes/WilsonEdgeODE.lean`), which proves
`WilsonBelowEdgeFromThree`; notes in `plans_2026-12-18/seth_wilson_notes/NOTES.md`.

## A second route, measured (quick test)

`scratch/explore.py` (from a session scratchpad, 2026-12-17; output `scratch/explore.out`, run with `sage -python`):
- Setting: `β = 10^{-3} … 10^{4}` (71 values), with `η` chosen so that `cosh η = I₁(2β)/I₂(2β)`.
- Result: `n ↦ I_n(2β) sinh(nη)/n` is log-concave for `2 ≤ n ≤ 36`, and `r_n/h_n` decreases for `1 ≤ n ≤ 36`. There
  are no failures.

Since `r₁ = h₁` by the choice of `η`, a decreasing `r_n/h_n` gives `r_n < h_n` for `n ≥ 2`, hence `W_k < H_k` for every
`k ≥ 2`. That is a route to `WilsonBelowEdgeFromThree` other than the barrier. It is numerical only.
