# breathing_ladder — proposal (registered 2026-11-12, before any computation)

Tom: "the margin decrease as things move forward is … likely where the RH answer lies", "the things are swapping and
disappearing because of dimensional breathing across the dimensional ladder", "its folding and unfolding.. but the primes
never fold", "write it up this idea then chase it". The idea: `intake/raw/plans_2026-11-12/breathing_ladder/NOTES.md`. This run
measures the low spectrum of the photon-free Weil form as the level moves continuously along the ladder, on rung 1 (`ζ`) and
rung 2 (`ℚ(i)`, `ζ · L(·, χ₋₄)`). It proves nothing.

## Disclosure
Seen before: `2026-10-30_ground_state` (rung 1, the full form with its pole term, `x ≤ 2.99`: the ground state's transform
vanishes near `ζ`'s zeros); `2026-11-01_widen_budget` and `2026-11-08_dedekind_gaussian_ladder` (the minima at integer levels).
Nothing of the low spectrum at non-integer levels, of eigenvectors above the lowest, or of rung 2's eigenvectors has been
computed.

## QUESTION
As the level `x` moves along the ladder, do the low eigenvectors of the photon-free Weil form exchange character at near
crossings (swapping), does each eigenvalue collapse when its eigenvector locks onto a zero (disappearing), and are `ζ`'s
zeros captured on rung 2 as on rung 1 (the primes never fold)?

## Objects (fixed before the run)
* Basis: `widen_budget`'s even Legendre basis `P_{2i}(w/a)`, `i < J`, on `[−a, a]`, `a = ½ log x`, with its exact
  autocorrelation cache (`widen_budget.py polys`) and exact `w`-space archimedean term; prime powers `m < x`.
* Rung 1: `M_ζ = Ar + Σ_{m < x} Pr_m`. Rung 2: `M_K = Ar + Ar_χ + Σ_{m < x} (1 + χ₋₄(m)) Pr_m`, `Ar_χ` by
  `dedekind_gaussian.arch_chi_mats` (both of its ways). Photon-free: on `{c^T v = 0}` (`c` the pole vector), with respect to
  the Gram matrix `G` (`widen_budget.cmin`, extended to return all eigenvectors).
* Grids: rung 2, `x = 2 + 0.025 k`, `k = 0 … 400` (`2 → 12`); rung 1, `x = 1.5 + 0.0125 k`, `k = 0 … 200` (`1.5 → 4`). `J = 48`,
  `dps = 60`, `N = 300` Gauss–Legendre nodes.
* At each `x`: the lowest four photon-free eigenvalues `λ_1 ≤ … ≤ λ_4` and their `G`-normalised eigenvectors; the transform
  `ĝ_k(τ) = Σ_i v_{k,i} ĉ_i(τ)`, `ĉ_i(τ) = 2a (−1)^i j_{2i}(aτ)` (spherical Bessel), and its zeros on `(0, 40]` (grid 0.005,
  bisection).
* Targets: `ζ`'s zeros below 40 (`mpmath.zetazero`) and `L(s, χ₋₄)`'s zeros below 40 (sign changes of the completed real
  function `(4/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ₋₄)` on `s = ½ + it`, refined by `findroot`).
* **Locked**: an eigenvector's transform has a zero within `δ = 0.05` of a target zero. Its **composition** at `x` is the set of
  `ζ` zeros and the set of `L` zeros it has locked.
* **Swap**: between consecutive grid points the assignment of ranks 1–4 maximising the total `G`-overlap is not the identity.
* **Avoided crossing with exchange**: a local minimum in `x` of a gap `λ_{r+1} − λ_r` (`r = 1, 2, 3`) at `x*` such that the
  composition of rank `r` four grid steps below `x*` equals that of rank `r + 1` four steps above, and vice versa, with at
  least one of the two compositions non-empty.

## Controls (any failure makes the verdict inconclusive)
* C1: rung 2 `λ_1` at `x = 3, 4, 5, 6` reproduces the ladder's `λ^K` (1.5075, 1.4407, 1.1820, 0.36647) to relative `2·10⁻³`;
  rung 1 `λ_1` at `x = 3` reproduces `9.4510·10⁻⁴` to `2·10⁻³`.
* C2: at rung 2 `x ∈ {2.5, 5, 8, 12}` and rung 1 `x ∈ {2, 3, 4}`, `λ_1 … λ_4` at `J = 48` and `J = 64` agree to relative
  `10⁻²`, and their transforms' zeros on `(0, 40]` agree to `10⁻²`.
* C3: `Ar_χ` two ways agree to relative `10⁻²⁰` at every rung-2 point.
* C4: the first zero of `L(s, χ₋₄)` is `6.020948904697597` to `10⁻⁹`.
* C5: ten grid points recomputed in a second pass, in reverse order, give the same eigenvalues to `10⁻⁴⁰`.

## HYPOTHESIS
* H1 (swapping): on rung 2 there are at least two avoided crossings with exchange among ranks 1–4 on `[2, 12]`.
* H2 (the primes never fold): on rung 2 each `ζ` zero below 26 (14.13, 21.02, 25.01) is locked by an eigenvector of ranks 1–4
  at some `x ≤ 12`.
* Reported with no verdict: the lock events of rung 2's ground state against the steepest falls of `log λ_1`; rung 1's
  swaps and locks; rung 1's ground state at `x = 2.99` beside `2026-10-30_ground_state` (a different form: with the pole term).

## WHAT WOULD REFUTE IT
* R1: on rung 2 no swap anywhere (consecutive overlaps of ranks 1–4 with themselves all `≥ 0.95`).
* R2: on rung 2 no eigenvector of ranks 1–4 locks `γ₁ = 14.1347…` anywhere on `[2, 12]`.

## Verdict rule
* positive: H1 and H2 hold and every control passes.
* negative: R1 or R2 holds and every control passes.
* inconclusive: anything else.

## NODES
None in the DAG. Context: `RH.ConnesVSQuad.rh_of_toeplitz_kernels`, `riemannHypothesis_of_weil_ground_states` (intake), the
sealed `RH.Plans.DLadder.Low.d2_lines_of_grh`. No statement edited.
