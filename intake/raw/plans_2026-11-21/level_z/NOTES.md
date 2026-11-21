# level_z (2026-11-21): the integer Stepanov system in N4's auxiliary slot

Tom: "Build the Z skeleton" (after `alpo_skeleton/N4_MECHANICS.md` §6–7: the slot of N4 is an integer `Z` with divisibility,
count and size; "and we know what the determinant is from stepanov", "the ihara determinate is zeta so see if you can use the
stepanov").

`LevelZ.lean` (namespace `RH.LevelZ`), built on the compiled alpo skeleton by `build.sh` (4 s; it runs
`alpo_skeleton/build.sh` first if `Skeleton.olean` is missing). Output `LevelZ.out`: one `declaration uses sorry`
(`system_on_windows`) and nothing else.

## What it states and proves
- `IntSystem ψ x m`: an integer Stepanov system at the cyclic level of `ψ`, point `x`, multiplicity `m`: `A : Matrix (Fin rows)
  (Fin cols) ℤ`, `0 < rows < cols`; `Z : (Fin cols → ℤ) → ℤ`; primes `S`, exponents `mult`, `count : m · levelCount ψ x ≤
  Σ_{p∈S} mult p · log p`.
- The three obligations, as `Prop`s of a system:
  - (a) `Collapse`: `∀ t, A t = 0 → ∀ p ∈ S, p^{mult p} ∣ Z t`;
  - (b) `Nonzero`: `∀ t ≠ 0, A t = 0 → Z t ≠ 0`;
  - (c) `Size E`: `∀ t ≠ 0, A t = 0 → ‖t‖ ≤ siegelBound → log |Z t| ≤ m · levelMain ψ x + E`, with
    `siegelBound = (cols · max 1 ‖A‖)^{rows/(cols − rows)}` (sup norm of the entries).
- Proved (standard axioms, printed in `LevelZ.out`):
  - `IntSystem.exists_siegel`: Mathlib's Siegel lemma for the system;
  - `IntSystem.levelAuxM`: (a)–(c) give `LevelAuxM ψ x m E`;
  - `windowBound_of_systems`, `everyCharacter_of_systems`, `riemannHypothesis_of_systems`: systems with (a)–(c) at excess
    `m x^{1/2+ε}` on windows give the bound on windows (through `windowBound_of_levelAux`), `EveryCharacter` (through the
    proved windowed Landau step `formB_strip_cyc`) and Mathlib's `RiemannHypothesis`;
  - `ofAux`, `ofAux_collapse`, `ofAux_nonzero`, `ofAux_size`: an auxiliary integer `Z₀` is the system `t₀ − t₁ = 0`,
    `Z t = t₀ Z₀`, at excess `E + log 2` (Siegel's bound is `2` there). So a system is no stronger than an auxiliary
    integer: the content is in a construction of `A` and `Z` for which (a)–(c) are proved, not in the shape.
- Node (`sorry`): `system_on_windows ψ ε hε : HasWindows {x | SystemAt ψ ε x} (3/2)`; `everyCharacter_levelZ` is
  `EveryCharacter` from it (`sorryAx` only through the node).

## What a construction has to supply (the node, field by field)
- (a) from a reason, at every counted prime `p ≤ x` at once: the record's over-`ℤ` collapse is
  `RH.StepanovChase.adams_collapse_mod_p` (`hasseDeriv b (X^{p^n}) ≡ 0 mod p`, `0 < b < p^n`) with `adams_lifts_frobenius`
  (`ψ^p = expand p` lifts Frobenius mod every `p`); the analogue over `𝔽_q` is the sealed Stepanov system
  (`Vendor/Nov01/StepanovSystem.lean`: `stepanov_system_has_solution`, the auxiliary vanishing to order `ℓ` at every point);
- (b) the integer form of `stepanov_constructed_nonzero`;
- (c) a degree or height bound for `Z t` in terms of `‖t‖`, `rows`, `cols` and the entries of `A`, so that Siegel's bound
  gives `m · levelMain + m x^{1/2+ε}` with `m ≈ √x` (`MultWindow`);
- the trivial systems fail (c): the factorial (`m = 1`) misses by `γx` (`RH.GzAuxiliary.Gz_le_factorial`), the rounding auxiliary
  (`exists_aux_rounding_once`) has its size only through the count, the CM-point integers miss by more
  (`gz_auxiliary/scratch/cm_integers.out`).

## Quick test: the Vandermonde as the candidate `Z` (Tom: "Yes, try one"; scratch, not a receipt)
At the trivial character (the `Gz` door, `x = N`): Stepanov's interpolation determinant on integer points,
`V_N = Π_{1≤i<j≤N} (j − i)`, with multiplicity `m = N/2`. Divisibility for a reason: for every modulus `q`,
`D_q := Σ_{i<j, q | j−i} 1 = m (N/q − 1) + r(q − r)/(2q)`, `r = N mod q`, so `v_p(V_N) ≥ m s_p` at every prime power with no
knowledge of the primes, and the count condition holds. Size from the construction: `log V_N = Σ_{d<N} (N − d) log d`.
- `scratch/vandermonde.py`, `.out` (`N = 50 … 20000`): the count holds at every `N`; `Σ_p v_p log p = log V_N` to rounding; the
  excess per copy is `E/m = (γ − ½) N + log 2π` to three decimals (`1546.151` at `N = 20000`), against the factorial's `γN`
  (`11550.2`); `E/m = Gz(N) + surplus/m` exactly, with `Gz(N)` between `1.5` and `2.0` (near `log 2π`). An unconditional bound
  `Gz(N) ≤ (γ − ½)N + log 2π + o(1)`, linear.
- Weighted (confluent) Vandermonde `Z_k = Π_{a<b} (b − a)^{k_a k_b}`, integer weights `k_a ≥ 0`: for every `q`,
  `D_q = m (x/q − 1) + ½ Σ_c (K_c − K/q)²` with `m = Σk²/2`, `x = (Σk)²/Σk²`, `K_c` the class sums mod `q`; so every weight
  vector is a valid auxiliary, and its excess per copy is `Gz(x)` plus the residue-class variance.
  `scratch/weighted_vandermonde.py`, `_K0.py`, `.out`: smooth weights cut the coefficient of `x` (`sin`: `E/m = 0.00858 x + 1.84`
  at `x = 405 … 3242`, independent of the weights' integer resolution `K0 = 12 … 1000`; `t(1−t)` and `sin²` slightly worse;
  arcsine weights `0.74 … 0.87`).
- In the continuum the coefficient is a functional of the weights' shape `μ` (a probability density):
  `c(μ) = F(μ) + 1 + γ`, `F(μ) = ∫∫ log|s − t| dμ dμ + log ∫ μ²` (scale invariant; flat `F = −3/2`, `c = γ − ½`; `sin`
  `F = −1.56863`, `c = 0.00859`). PNT (`Gz = o(x)`) forces `F ≥ −(1 + γ) = −1.57722` for every shape. `scratch/min_shape.py`,
  `.out` (sage python, `M = 50 … 800` bins, exact bin-averaged log kernel): `inf F = −1.568927`, converged in `M`, so the best
  coefficient is `c* = 0.008289 > 0` (shape `scratch/min_shape_M800.txt`, close to `sin`: `μ(½) ≈ 1.649`, `μ(¼) ≈ 1.097`,
  `→ 0` at the ends).
- Reading: the integer-point Vandermonde family meets (a) and (b) by construction and (c) only linearly,
  `E/m = c(μ) x + log 2π + o(1)` with `c(μ) ≥ 0.00829` for every shape. That is about 70 times below the factorial's `γ`, but
  not `x^{1/2+ε}`. The excess is the variance of the residue-class sums `Σ_q Λ(q) · ½ Σ_c (K_c − K/q)²`, which no shape on an
  interval removes at the moduli `q` comparable to `x`. A construction that fills (c) needs points or values whose classes
  modulo every prime power up to `x` balance beyond what an interval allows.
