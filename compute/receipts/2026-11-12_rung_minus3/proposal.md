# rung_minus3 — proposal (registered 2026-11-12, before any computation)

Tom: "is the 12 the modular cycles", "Register it". The modular group's two elliptic cycles are the order-2 point `i` (the field
`ℚ(i)`, `D = −4`) and the order-3 point `ρ = e^{2πi/3}` (the field `ℚ(√−3)`, `D = −3`); they are the `¼` and `⅓` corrections of
Eichler's mass formula and give `χ(SL₂(ℤ)) = −1/12 = ζ(−1)`. Rung 2 (`ℚ(i)`) has been measured (`breathing_ladder_2`,
`door_ground_states`, `prolate_harmonics`); `ℚ(√−3)` never. This run puts `ℚ(√−3)` on the same ladder as rung 3 and tests whether
`ℚ(i)`'s findings replicate on the other cycle's field. It proves nothing. The Weil form of `ζ_{ℚ(√−3)}` sees the field only
through its archimedean term (odd character, conductor 3) and its primes (split `p ≡ 1 mod 3`, inert `p ≡ 2 mod 3`, ramified 3); a
difference between the rungs is reported, not attributed to the cycle.

## Objects (fixed before the run)
* `ζ_{ℚ(√−3)} = ζ · L(·, χ₋₃)`, `χ₋₃(m) = 0, 1, −1` for `m ≡ 0, 1, 2 mod 3`. Rung 3's form without its pole term:
  `M = Ar + Ar_{χ₋₃} + Σ_{m<x} (1 + χ₋₃(m)) Pr_m`, with `Ar_{χ₋₃}` as `dedekind_gaussian.arch_chi_mats` with `log 4` replaced by
  `log 3` in both of its ways (the kernel `k_χ(t) = Re ψ(3/4 + it/2) + log 3 − log π` of an odd character of conductor 3).
* As in `door_ground_states` (same basis, caches, `J = 64`, `dps = 70`, `N = 360`): the door's form `F_even = M + 2ccᵀ`,
  `F_odd = M − 2ssᵀ`, the four lowest eigenpairs of each sector and their transforms' zeros on `(0, 40]`; and the photon-free even
  form (`M` on `cᵀv = 0`), its four lowest eigenpairs and their transforms' zeros.
* Grid: `x = 2 + 0.05 k`, `k = 0 … 360` (`2 → 20`).
* Targets: the zeros of `ζ` and of `L(·, χ₋₃)` below 40 (the zeros of `ζ_{ℚ(√−3)}`), the latter by sign changes of
  `(3/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ₋₃)` on `s = ½ + it` (step 0.05), refined by `findroot`. `γ₁` = the lowest of them.
* Persistent lock (as `breathing_ladder_2`): a target `γ` with the photon-free ground state's transform within `0.05` of `γ` on at
  least 9 consecutive levels; its onset is the first level of its first such run.
* The slide (as `door_ground_states`): per door series (even, odd), `d = z − γ₁` with `z` the ground state's transform zero nearest
  `γ₁`, on `D = {|d| ≤ 1, |d| ≥ 10⁻¹⁰}`.

## Disclosure
Seen before: rung 2's results (photon-free plateau on `[2, 4.5]`, near-crossing at 4.575, persistent locks of the first six zeros of
`ζ_{ℚ(i)}` in increasing order, none released; the door's even ground state at every level, `μ₂/μ₁ ≥ 3.3`; the slide above `γ₁`,
never moving up; `C` drifting by 7.4 (even) and 3.7 (odd)). Nothing of `ℚ(√−3)` or `L(·, χ₋₃)` has been computed in this
repository.

## HYPOTHESIS
* **T1** (the ground state takes the zeros in order): the photon-free ground state's persistent locks that last to `x = 20` are the
  lowest `K` zeros of `ζ_{ℚ(√−3)}` for some `K ≥ 3`, with onsets increasing in the zero.
* **T2** (the slide): in both door series of rung 3, `d > 0` at every level of `D` and `d(x_{k+1}) ≤ d(x_k)(1 + 10⁻³)` along `D`;
  each series has at least 20 levels in `D`.
* **T3** (the door's H2, H3): at every rung-3 level the door form's ground state is even and `μ₂ ≥ 1.01 μ₁`.

## WHAT WOULD REFUTE IT
* **RT1**: a zero of `ζ_{ℚ(√−3)}` below the highest lasting lock has no lasting lock (a gap), or two lasting locks have onsets out of
  order, or a lock that held for at least 40 consecutive levels ends before `x = 20` (a release).
* **RT2**: in a door series with at least 20 levels in `D`, `d ≤ 0` somewhere in `D` or `d` increases by more than the tolerance.
* **RT3**: at some level `μ₁^{odd} < 0.99 μ₁^{even}` or `μ₂ < (1 + 10⁻⁶) μ₁`.

## Verdict rule
Positive if T1, T2 and T3 hold and every control passes; negative if RT1, RT2 or RT3 holds and every control passes; inconclusive
otherwise. Reported with no verdict: every lock; `C = μ₁/d` per door series; the photon-free `λ₁` at integer levels beside `ℚ(i)`'s
(`breathing_ladder_2`) and the near-crossings (local minima of `λ₂/λ₁`); the plateau (levels where `λ₁^{pf}` stays within 20% of its
value at `x = 2`); the primes entering, with their weights.

## Controls (any failure makes the verdict inconclusive)
* C1: the generalised code run with conductor 4 and `χ₋₄` reproduces `door_ground_states`' rung-2 rows at `x = 3, 7, 12` (both
  sectors' eigenvalues and the photon-free ones) to relative `10⁻³⁰`.
* C2: `J = 64` against `J = 80` at `x = 5, 10, 15, 20`: eigenvalues of each sector and the photon-free ones to relative `10⁻²`;
  `d` to relative `2·10⁻²` where `|d| ≥ 10⁻¹⁰`.
* C3: `Ar_{χ₋₃}` two ways to relative `10⁻²⁰` at every level, both sectors.
* C4: `k_{χ₋₃}(t) − k(t) − π sech(πt) − log 3` at 20 points to `10⁻³⁰` (50 digits).
* C5: `L(s, χ₋₃)` two ways (`mpmath.dirichlet` and `3^{−s}(ζ(s, 1/3) − ζ(s, 2/3))`) at every target zero: the second is below
  `10⁻¹⁰` there.
* C6: four levels recomputed in reverse order agree to `10⁻⁵⁰`. C7: the Bessel transform against quadrature at `x = 10`, both
  sectors, to relative `10⁻⁸`.

## NODES
None in the DAG. Context: the `ℚ(i)` route (`RH.QiChain`, `RH.QiCheck`, `RH.QiCheck5`, intake), whose analogue over `ℚ(√−3)` is the
"other class-number-one fields" item of `dag/STATE.md` §9; intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states`.
No statement edited.
