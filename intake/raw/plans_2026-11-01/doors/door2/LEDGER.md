# Door 2 LEDGER: even-sector positivity (2026-11-01)

File: `Door2.lean` (this folder). Compiles at the pin through the shared LSP: 0 errors, 2 `sorry` warnings. No `lake build`, no
`lake env lean` (one CLI run by mistake in the first minute: it failed on a name, nothing else). Nothing outside this folder written.

## Verdict in one line
`EvenSectorPositive` is **exactly RH** (proved both ways below), so every statement that implies it and is not about a fixed bounded
level is RH-strength. The skeleton makes the door's shape precise and proves four things that were not in the repo; it contains
no lemma that makes the hard direction easier.

## Shape
```
RiemannHypothesis  <-- sealed riemannHypothesis_of_evenSector'  <--  EvenSectorPositive
                   --> evenSectorPositive_of_rh (new)           -->  EvenSectorPositive      => evenSectorPositive_iff_rh
EvenSectorPositive <-> PhotonFreePositivity                     (evenSector_iff_photonFree)
EvenSectorPositive <-- widen_core (sealed hole)                 (evenSector_of_widen_core)
EvenSectorPositive <-- finite Gram matrices PFMat               (evenSector_of_matrices)
EvenSectorPositive <-- positive-measure (Krein) representation  (evenSector_of_kreinRep; KreinRep x for every x > 1)
                       KreinRep: weilForm x g = integral of ghat^2 d(mu) on level-x windows, one positive mu per level
Fourier side:  weilForm x g = (1/pi) int_0^inf ghat(t)^2 (k(t) - 2 P_x(t)) dt   on pole-free windows (weilForm_fourier)
Dead route:    k - 2 P_x >= 0 pointwise is FALSE at every level (not_kernelNonneg)
```

## Filled (all `[propext, Classical.choice, Quot.sound]`, `lean_verify`)
| name | statement | note |
|---|---|---|
| `isWindow_of_isTest` | an even test function is a window at level `exp (2|R|+2)` | |
| `evenSectorPositive_of_rh` | `RiemannHypothesis -> EvenSectorPositive` | RH -> Stability (hub) -> every even test fn is a window -> bridge identity |
| `evenSectorPositive_iff_rh` | `EvenSectorPositive <-> RiemannHypothesis` | the door cannot be weaker than RH |
| `evenSector_iff_photonFree` | `EvenSectorPositive <-> PhotonFreePositivity` | composite of the hub |
| `evenSector_of_widen_core`, `evenSector_of_matrices` | the sealed widening hole / matrix criterion imply the door | wiring |
| `ft_conv` | `F[conv g g](xi) = ghat(2 pi xi)^2` on a window | extracted from the sealed `cosTransform_conv` proof, complex form |
| `autocorr_inv`, **`autocorr_fourier`** | `A_g(t) = (1/pi) int_0^inf ghat(tau)^2 cos(tau t) dtau` for a window | Mathlib Fourier inversion. The sealed golden-kernel lemmas (`comb_energy_of_kernel`, `combAt_eq_integral`) take exactly this as hypothesis `hinv`; it is now a theorem. |
| `integrable_sq_cos` | `ghat^2 cos(tau t)` integrable on R | |
| **`primeComb_fourier`** | `primeComb x g = (1/pi) int_0^inf ghat^2 P_x` with `P_x(t) = sum_{n<=x} Lambda(n) n^(-1/2) cos(t log n)` | finite sum, interchange |
| **`weilForm_fourier`** | pole-free window: `weilForm x g = (1/pi) int_0^inf ghat^2 (k - 2 P_x)` | one kernel `weilKernel x = k - 2 P_x` |
| `archKernel_zero_neg` | `archKernel 0 < 0` | sealed `hasSum_t0` (all terms `t0 n <= 0`), `log pi + gamma > 0` |
| `weilKernel_zero_neg`, **`not_kernelNonneg`** | `weilKernel x 0 < 0` for every `x`; so `0 <= weilKernel x tau` for all `tau >= 0` is false at every level | the pointwise kernel-domination route is refuted in Lean |
| `evenSector_of_kreinRep` | `(forall x>1, KreinRep x) -> EvenSectorPositive` | `integral_nonneg` of a square |
| `isWindow_mono`, `kreinRep_mono` | windows grow with level; `KreinRep y -> KreinRep x` for `x <= y` (same measure) | sealed `weilForm_eq_of_le` |

## Open sorries
1. `kreinRep_of_rh (h : RiemannHypothesis) (x) (hx : 1 < x) : KreinRep x`.
   Believed **true**; it is the easy half of the Krein equivalence (mu = sum over zero ordinates, with multiplicity). It is
   Weil's explicit formula for compactly supported tests, `weil (g * g~) = sum_rho ghat(gamma_rho)^2`; the repo has only the
   rectangle form (`zeta_explicit_formula_rect`), not the global one. Not RH-strength in the hard direction: given RH it is a formal
   consequence of an unproved-here classical theorem. It is **not used** by the chain (`evenSector_of_kreinRep` needs only KreinRep).
   It is recorded so that "Krein at all levels" is known to be equivalent to the door, not stronger.
2. `photonFree_two_three : forall x, 2 < x -> x <= 3 -> forall g, IsWindow x g -> poleMoment g = 0 -> 0 <= weilForm x g`.
   Believed **true** (receipt `2026-11-01_widen_budget`, K4: level-3 gap `lambda(3) = 9.45e-4`, `mu_1(A_0)/lambda(3) = 1.0003`,
   converged at `n = 2` only). Equivalent to `widen_core 2` (`widen_core_iff`). **Not RH-strength** as a single level, and the
   first level beyond the sealed base case (`photonFree_le_two`). But the receipt also shows the gaps collapse
   (`9.5e-4, 9.9e-8, 3e-12, ...`) and that no inequality built from the O(1) pieces (K1 to K3) survives; so a numerical certificate
   could in principle do `x <= 3` (unit 22's method plus the `n = 2` comb term, with a `~1e-3` margin instead of unit 22's `0.08%`),
   and probably nothing past `x ~ 5`. It says nothing about `forall x`.

Nothing else is `sorry`.

## What I tried and what it showed
* **Archimedean + pole minus primes.** `weilForm_fourier` makes it exact: the only content is `int ghat^2 (k - 2 P_x) >= 0` on
  Paley-Wiener-type `ghat`. Pointwise domination is false (`k(0) < 0`, `P_x(0) = sum Lambda(n)/sqrt(n) >= 0`), so positivity
  has to come from the window constraint. The sealed `Throat.arch_split` / `negBand_le` / `cumulative_bathtub` (band method) is the
  only mechanism the repo has for that constraint, and it is the base-case method (unit 22: up to 2). The methods note says
  it does not extend with a constant: the arch "gain" of widening is negative (`Delta_arch = -0.25, -0.03`).
* **Throat / positive-definiteness.** `throatN_posDef` says `sech(x)^(n/2)` is positive definite, i.e. `|Gamma(a + i t/2)|^2`
  (a = n/4) is a positive spectral measure. The Weil archimedean weight is `Re psi(1/4 + i t/2) = (1/2) d/da log |Gamma(a + i t/2)|^2 |_{a=1/4}`,
  a logarithmic derivative in `a`, not the density itself, and it is negative near 0. So the throat gives a positive form with weight
  `|Gamma|^2`, not with weight `k`; I found no way to turn it into a lower bound for `int ghat^2 k` beyond what `arch_split`
  already does. Not a fill.
* **Krein / positive-definite extension.** `KreinRep` is the correct form of "sector-by-sector Krein": a positive measure per level
  agreeing with the Weil form on level-`x` windows. The easy direction (`KreinRep -> door`) is filled. The hard direction at
  level `x -> y` (extend a positive measure from level `x` to `y`) is the Krein extension problem for the Weil distribution and is
  the content of `widen_core`; Mathlib has no Krein extension theorem. RH-strength.
* **Pointwise kernel domination:** refuted (Lean, above).
* **Even/odd sector.** The odd sector is not needed (sealed). Within the even sector, windows are already even, so the even
  sector adds no further splitting.

## Is anything plausibly attackable?
* Statement 2 (`x <= 3`), by a certified-numerics extension of unit 22. It is finite, true, and uses only sealed pieces
  plus one prime term, but the margin is `~1e-3`, and it does not move the door.
* Everything that quantifies over all levels (`KreinRep` for all `x`, `widen_core` for all `n`, matrices, Fourier-side
  positivity of `k - 2 P_x` on all Paley-Wiener tests) is equivalent to RH; no weaker sufficient condition came out of the
  sources. I would not spend LSP attempts there.

## Round 2
`doors/door1/LEDGER.md` read: its `NoNegPlane` / `GhostApprox` split is another RH-strength decomposition of `widen_core`;
it gives `widen_core` for the same form `Aq`, so it plugs in under `evenSector_of_widen_core` without change. Nothing in it
reaches my two sorries (statement 2 is a fixed-level case of its `noNegPlane_step`, `n = 2`). `door3`, `door4` have no
`LEDGER.md` yet (only `Door3.lean`, `Door4.lean`, scratch files); their headers speak of the zeros (Lee-Yang to Xi) and the
Casimir transfer, neither states a lemma about `weilForm` positivity, so nothing to import. Retried statements 1 and 2: unchanged.
