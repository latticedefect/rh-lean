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

## Quick test: Gaussian points (Tom: "Yes, Gaussian points"; scratch, not a receipt)
`Z_k = Π_{z<w} N(w − z)^{k_z k_w}` on Gaussian integers `z` in a disc of radius `R`, integer radial weights `k_z`. Over the ideals
of `ℤ[i]`, `Σ_{N𝔞 = n} Λ_K(𝔞) = Λ(n)(1 + χ₋₄(n))`, so `log Z = Σ_𝔮 Λ_K(𝔮) D_𝔮` counts for `ζ_{ℚ(i)} = ζ · L(χ₋₄)`, and for
every ideal `D_𝔮 = m(X/N𝔮 − 1) + ½ Σ_c (K_c − K/N𝔮)²` (`m = Σk²/2`, `X = (Σk)²/Σk²`): valid for any weights, with
`Gz_K(X) = Gz(X) + gChi(χ₋₄, X) ≤ E/m := log Z/m − (X log X − (1 + γ + L′/L(1, χ₋₄)) X)`, `L′/L(1, χ₋₄) = 0.245610`. In
`RH.FamilyDoor.Gm` this is `a₀ = 2`, `a = 1` (`2 Gz_K`), not the cyclic level's weights.
- `scratch/gaussian_vandermonde.py`, `.out` (`R = 10 … 40`, up to 5,013 points, `K0 = 1000`): `(E/m)/X` tends to `0.1786` (flat
  disc), `0.0886` (Gaussian weight, `s = R/3`), `0.0502` (`(1 − r²)²`), `0.0498` (`(1 − r²)`); the true `Gz_K(X)` stays between
  `0.1` and `5.6`.
- Continuum: `c_K(μ) = F₂(μ) + 1 + γ + L′/L(1, χ₋₄)`, `F₂(μ) = ∫∫ log|u − v|² dμ dμ + log ∫ μ²` over planar densities (flat disc
  `−½ − log π`, `c = 0.1781`; Gaussian `−γ − log π`, `c = 0.1009`). The prime ideal theorem for `ℚ(i)` forces
  `F₂ ≥ −(1 + γ + ℓ) = −1.822825`. `scratch/min_shape_2d.py`, `.out` (radial, by Jensen's formula `log max(r², s²)`, `M = 50 … 800`
  annuli): `inf F₂ = −1.776069` over radial shapes, converged, so `c_K* = 0.04676 > 0` (`(1 − r²)`: `0.04911`); the optimal
  density is about `0.74, 0.49, 0.29, 0.13` at `r² = 0, ¼, ½, ¾`.
- Reading: the lattice structure of `ℤ[i]` does not balance the residue classes better than an interval; the best Gaussian
  coefficient `0.0468` is about six times the integer points' `0.0083`, still linear. Non-radial shapes not tried.

## Quick test: the plaquette readings as distance profiles (Tom: "you're missing something on the plaquette", "try all 3, they might be the same things to be honest"; scratch, not a receipt)
**They are one thing.** Every product of integer differences is `Z = Π_d d^{R(d)}` for a distance profile `R(d)` (the sum of
the exponents of the pairs at distance `d`), and only `R` matters: `log Z = Σ_d R(d) log d`, `v_p(Z) = Σ_k D_{p^k}` with
`D_q = Σ_{j≥1} R(jq)`, and `Z` is an auxiliary for the `Gz` door with no knowledge of the primes when `D_q ≥ m(x/q − 1)⁺` for
every integer `q ≥ 2` (then every `v_p ≥ 0`, so `Z` is an integer even when `R` has signs). The three readings are choices of
`R`: reduced cycles on `ℤ` are straight segments, so the reduced-walk product is the Vandermonde (`R = k⋆k`, tested above);
link phases twist `R(d)` by a phase; a signed pair of products is `R = k⋆k − l⋆l`.

**Unrestricted, the profile problem is exact and circular.** As a linear program in `R` (minimise `log Z − m·main` subject to
the `D_q` inequalities for all `q`), its dual constraints `Σ_{q | d, q ≥ 2} y_q = log d` have the unique solution `y = Λ`, so the
optimum is the Möbius profile `R*(d) = m Σ_j μ(j)(x/(jd) − 1)⁺` with `E = m·Gz(x)` exactly: the method loses nothing, and the
optimal profile is the primes.

**Restricted to a smooth basis** (piecewise-linear hats on `B` knots spaced `s` integers apart, too coarse to see individual
integers; `log Z` then a smooth sum): `scratch/profile_lp.py`, `.out` (`L = 3000`, `x ≈ 3400 … 3600`): `c = E/x = 0.0763,
0.0210, 0.0097, 0.0062, 0.0042` at `B = 5, 10, 20, 40, 80`, below the Vandermonde family's `0.00829` from `B = 40`; the signed
and the `R ≥ 0` programs give the same optimum (signs are not used). `scratch/profile_lp_scaling.py`, `.out` (fixed spacing):
`E/√x = 0.198, 0.185, 0.173, 0.182` at `s = 40`, `x = 1175 … 9600`, and `0.158, 0.148, 0.142` at `s = 20`, `x = 1150 … 4800`;
so `E ≈ 0.03 √(s x)` on this range, with the true `Gz(x)` between `0.8` and `2.5`. Each value is a valid upper bound on
`Gz(x)` at its `x`.

**What the optimal profile is.** `scratch/profile_vs_mobius.py`, `.out` (`s = 20`, `x = 4800`): the program's profile is the
Möbius profile seen through the knots (correlation `0.99992` with the least-squares projection of `R*`, relative difference
`0.74%`); the projection itself fails the `D_q` inequalities at 2,054 of 4,999 moduli (least slack `−0.136`), and the program's
repair costs `E − Gz ≈ 7.5`. Reading: a smooth auxiliary at resolution `s` is `Gz` plus a slack of order `√(s x)` (measured
to `x ≈ 10⁴`), and the profile that achieves it carries `μ(j)` for `j` up to about `√(x/s)`; bounding its size for all large
`x` without the primes is bounding the Möbius profile, of the strength of N4 itself. The auxiliary slot is not where the loss
is; the open input is the same `Gz` bound, now in the form of a bound on a smoothed Möbius profile.

## Precision check (Tom: "precssion error"; scratch, not a receipt)
`scratch/verify_precision.py`, `.out`: every saved profile re-evaluated at 50 digits (the hats are exact rationals, the
coefficients exact binary floats). `E` agrees with the float run to six digits or better (`9.802110588` against `9.802` at
`s = 20`, `x = 4800`; `17.838578297` against `17.839` at `s = 40`, `x = 9600`); the least slack of `D_q − (x/q − 1)⁺` over all
`q` is `−5e−15 … −3e−13` (float rounding of the program's solution) and once `−9.3e−8` (the solver's default tolerance), so
raising `R` by `1e−7` everywhere makes each profile exactly valid at a cost of about `0.01` in `E`; re-solving with tolerance
`1e−10` gives the same `E = 9.802111`. No precision error in these numbers. Not re-checked: the shape minima (`min_shape*.py`)
from other starting shapes.

## ProfileZ.lean: the profile door wired in Lean (Tom: "yes we have twist and mobius everyhwere already in the lean wire it up")
`ProfileZ.lean` (namespace `RH.ProfileZ`, compiled by `build.sh` after `LevelZ`, 4 s; `ProfileZ.out`: one `sorry`, the node).
Proved, standard axioms:
- `size_eq`: `Σ_{d≤D} R d log d = Σ_{q≤D} Λ q · Dq R D q` (Mathlib's `vonMangoldt_sum`).
- `count_le_size` (the door, for any weight `c`): `m c(q)(x/q − 1)⁺ ≤ Dq R D q` for every `2 ≤ q ≤ D`, `x ≤ D`, gives
  `m · SC c x ≤ size R D` (`RH.FamilyDoor.SC`); `gz_le_of_profile` (`c = 1`): `Gz x ≤ size/m − x log x + (1 + γ)x`.
- The twisted form at every cyclic level: `levelWeight ψ` (the level's characters, `RH.FamilyDoor.cfam`), `levelCount_eq`;
  `levelAuxM_of_profile`: a natural-number profile with the level's inequalities is `LevelAuxM` with `Z = Π d^{R d}`
  (`Zof`, `log_Zof`, `mult = Z.factorization`); `windowBound_of_profiles`, `everyCharacter_of_profiles`,
  `riemannHypothesis_of_profiles`.
- The Möbius identity: `vonMangoldt_eq_sum_moebius` (`Λ(n) = Σ_{b∣n} log(n/b) μ(b)`, Mathlib's `log * μ = Λ`),
  `sz_eq_sum_moebius`: `Sz x = Σ_{j≤x} μ(j) Sl(x/j)`, `Sl y = Σ_{d≤y} log d (y/d − 1)`; `gz_eq_moebius`; and
  `riemannHypothesis_of_moebius_bound`: a one-sided bound `Σ_{j≤x} μ(j) Sl(x/j) − x log x + (1 + γ)x ≤ C x^{1/2+ε}` at all large
  `x` gives RH, through the sealed `RH.GzDoor.riemannHypothesis_of_Gz_bound` (beside the sealed Mertens door
  `RH.OneSided.riemannHypothesis_of_oneSided_mertens`).
- Node (`sorry`): `profile_on_windows` (natural-number profiles with the level's inequalities and size at most
  `m(levelMain + x^{1/2+ε})` on windows); `everyCharacter_profileZ` from it.
Reading: by `sz_eq_sum_moebius` the Möbius profile meets the door with equality, so the node is exactly N4, now as a one-sided
bound on a smoothed Möbius sum; the quick tests above say a profile at knot spacing `s` sits `≈ 0.03 √(s x)` above it.

## The rung (Tom: "and it saturates so it jumps and goes to the next rung"; not tested)
The optimal profile at `x` carries `μ(j)` for `j` up to about `√(x/s)`: the information of the rung below, since squaring the
scale (`RH.ChessboardRungs.pairLadder_sq`, `t ↦ t² − 2`) takes `√x` to `x`. A test of the saturation: the program's slack as `x`
crosses squares, and whether the profile at `x²` built from the bound at `x` keeps the constant. Not run.
