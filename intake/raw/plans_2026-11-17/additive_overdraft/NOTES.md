# H105: the thesis's receipt 033 on rh-lean's exact form

Hint H105 (`dag/plans/2026-10-26_hints_register.md`), from the orchestrator's brief on Tom's words "see if there is any number
theory and stuff I had worked out for RH that could be useful that got flattened or disproved in thesis final", "putting stuff
in hints is a good idea", "yeah make tasks for all of these and get them in". The task: re-measure the thesis's receipt 033
("the supercharge residual map") on this record's exact pipeline, and repeat it with each prime entering as its whole Euler
factor (the sections kernel).

## Looked up first

* Thesis (read-only, `~/Developer/new-physics/thesis_final/`): `14_number_theory/README.md` "Receipt 033", the Connes-1999
  section after it and the 032 audit before it (the float engine's archimedean small-`x` quadrature error); `proof_classical_rh.md`
  §9–§13; `experiments/sage/ch14_number_theory/033_supercharge_residual_map.sage` and its `_out/` output, read end to end. Its
  class is 25 bump × trig modes of both parities; its archimedean term is the lag-kernel quadrature that 032 audited (033 checks
  its matrices against a zero-side Gram to `10⁻¹¹`).
* Record: `compute/INDEX.md` and `LIVE_PROOF.md` §8 by the idea (sums of squares, per-prime atoms, Euler factor, photon weight,
  far completion): `2026-10-30_cand_sos` (NEG: the window form is not in the cone of prime atoms `1 ∓ cos(τ log n)`, pole square,
  Lévy and translate atoms; the archimedean piece cannot supply a negative multiple of the Gram, `k(0) = −5.37`),
  `2026-10-30_cand_connes` (the Sonin compression clips the negative part of `Θ_S' = Ex`, `Θ_S'(0) = −8.7` at `x = 2.99`),
  `2026-10-31_kerr_235`, `2026-11-01_widen_budget` (K4: `cᵀA₀⁻¹c = −½` to seven digits), `2026-11-15_photon_lock`,
  `2026-11-14_ward_sections`, `2026-11-14_step_domination(_v2)`, `2026-11-16_ward_completion` (found after the registration: the
  Ward counterterm is `2·photonK` plus a tail beyond `log x`). Lean: the sections folder (`plans_2026-11-14/sections/`, its
  NOTES: "the determinant's own completion is not nonnegative, by hand at level 3"), the sealed `poissonK_le`, `Ex_zero`,
  `chebyshev_slice`, `weilForm_eq_kernel_photon`, `photon_reads_pole`, `spectral_cossum_far`; `RH.LevinsonStep.weilS` (the odd
  sector's pole term); the sealed odd-sector bounds at levels 2 and 3. Hint H27.
* Not read: `LIVE_PROOF.md` §0–§7, `dag/ROUTES.md` (no door was compared with a source), the viewer's data.

## How 033 maps onto this record's form

* 033's `g = e^{x/2}f` on `[−L, L]` is the window `g` on `[−a, a]`, `a = log(x)/2`: `λ² = x`, `L = a`, `e^L = √x`. Basis here:
  Legendre `P_k(w/a)`, `k` of one parity, exact autocorrelation and occupancy polynomials over `ℚ`, `widen_budget`'s
  archimedean term (no quadrature of a singular kernel), 60 digits, `J` up to 60.
* 033's rank-2 boundary `B = |v₀⟩⟨v₁| + |v₁⟩⟨v₀|` is `weilS`'s `2M₊M₋`: `+2c²` on even windows (`c = poleMoment`), `−2s²` on odd
  windows (`s = ∫ g sinh(w/2)`). Every operator commutes with `w ↦ −w`, so the thesis's "pole-plane 2 × 2 block" is the pair
  (even sector on the representer of `cosh(w/2)`, odd sector on the representer of `sinh(w/2)`).
* The square at split `s = ½`: `d_n†d_n = D_n + Pr_n`, `D_n = 2Λ(n)n^{−1/2} ∫_{−a}^{a−log n} g_i g_j` (the occupancy) and `Pr_n`
  `widen_budget`'s prime matrix, so `A = R + Σ_n d_n†d_n` with `R = Ar − Σ_n D_n + pole`, exactly. In one sector the split only
  scales `D_n` by `(n^{−s} + n^{s−1})/(2n^{−1/2}) ≥ 1`, so `s = ½` is optimal for every vector (033 found it optimal on its class).
* As a multiplication operator `D(y) = Σ_{n<x} Λ(n)n^{−1/2}[1_{y ≤ a − log n} + 1_{y ≥ −a + log n}]`: at the window edge it is
  `ψ½(x) = Σ_{n<x} Λ(n)n^{−1/2}`, in the middle `2ψ½(√x)`. At the edge every prime power's partner point has left the window,
  so the square charges its diagonal with no cross term against it.

## Numbers (registered: `compute/receipts/2026-11-17_additive_overdraft/`, `J = 60`, 60 digits; the scratch here, `J ≤ 40`, agrees to `10⁻³`)

The receipt's verdict is INCONCLUSIVE by its rule (one control's tolerance was below the basis's convergence at level 4; the
values equal `widen_budget`'s at the same `J`); without that control the rule gives NEG for the thesis's inference.

| `x` | `√x` | `ψ½(x)` | `R⊥` even | `R⊥` odd | pole entry even (`cosh`) | pole entry odd (`sinh`) | neg. directions of `R` (even, of 60) |
|---|---|---|---|---|---|---|---|
| 5/2 | 1.58 | 0.490 | +0.042 | +0.391 | +0.082 | −0.456 | 1 |
| 3 | 1.73 | 0.490 | −0.199 | −0.027 | +0.128 | −0.722 | 1 |
| 4 | 2.00 | 1.124 | −0.933 | −0.521 | +0.075 | −1.537 | 3 |
| 5 | 2.24 | 1.471 | −1.387 | −1.039 | +0.091 | −2.073 | 5 |
| 6 | 2.45 | 2.191 | −1.927 | −1.543 | +0.040 | −2.719 | 8 |
| 8 | 2.83 | 2.926 | −2.593 | −2.263 | +0.050 | −3.588 | 15 |
| 10 | 3.16 | 3.538 | −3.227 | −2.831 | +0.034 | −4.404 | 29 |
| 16 | 4.00 | 4.972 | −4.728 | −4.327 | +0.022 | −6.357 | 57 |
| 36 | 6.00 | 9.060 | −8.398 | −8.086 | −0.065 | −11.058 | 59 |
| 100 | 10.0 | 16.896 | −15.519 | −15.357 | −0.349 | −20.366 | 59 |

`R⊥` is `R` on the pole complement (`c = 0`, resp. `s = 0`); the one-prime sign change is at `x* = 2.5990` (even), `2.9553` (odd).

Each prime as its whole Euler factor:

| `x` | additive edge occupancy `ψ½` | natural factor on the line `Σ_{p≤x} 2 log p/(√p−1)` | free far tail per prime `Σ_p δ_p` | joint `δ_P` (even) | `R_J⊥` even | `R_J⊥` odd |
|---|---|---|---|---|---|---|
| 5/2 | 0.490 | 3.35 | 0.490 | 0.490 | −0.224 | +0.074 |
| 3 | 0.490 | 6.35 | 0.490 | 0.490 | −0.408 | −0.109 |
| 4 | 1.124 | 6.35 | 1.124 | 0.901 | −1.055 | −0.753 |
| 6 | 2.191 | 8.95 | 2.242 | 1.539 | −1.958 | −1.629 |
| 10 | 3.538 | 11.32 | 3.767 | 2.506 | −3.193 | −2.340 |
| 16 | 4.972 | 15.36 | 5.201 | 3.635 | −4.530 | −2.954 |
| 36 | 9.060 | 23.62 | 9.770 | 6.243 | −7.454 | −3.198 |
| 100 | 16.896 | 40.52 | 18.026 | 11.084 | −12.666 | −3.236 |

`δ_p` is the top of prime `p`'s windowed operator `−Σ_m Pr_{p^m}` (the least constant diagonal of any far completion of that
prime's factor alone); `δ_P` the same for all primes at once; `R_J = Ar + pole − δ_P`.

The photon weight a completion of `Ex` can carry (80 digits, resolved): `[2 − 2.4·10⁻³, 2 + 12.2]` at `x = 2`,
`[2 − 1.7·10⁻⁵, 2 + 0.18]` at 5/2, `[2 − 8.5·10⁻⁸, 2 + 1.3·10⁻³]` at 3, `[2 − 1.1·10⁻¹², 2 + 3.6·10⁻⁸]` at 4,
`[2 − 1.3·10⁻¹⁷, 2 + 6.7·10⁻¹³]` at 5, `[2 − 1.0·10⁻²², 2 + 8.9·10⁻¹⁸]` at 6, `[2 − 9.3·10⁻²⁸, 2 + 1.0·10⁻²²]` at 7.

## What held and what did not

* **The identity holds**, by construction: `A = R + Σ_n d_n†d_n` with each square positive (to `10⁻⁶⁰`).
* **The one-prime claim holds at the thesis's window and nowhere wide**: at `x = 5/2` the residual is positive off the pole
  direction in both sectors and has one negative direction per sector, so the deficit is rank 2 and sits on the pole plane, as
  the thesis says (its block `(+0.040, −0.356)` in a bump class, here `(+0.082, −0.456)`; the negative entry is the odd `sinh`
  direction, where the pole term of `weilS` is `−2s²`). With the same single prime it fails from `x = 2.599` (even sector).
* **The overdraft is real but is not `≈ 1.8·e^L`**: `−R⊥/√x` rises from `0.47` to `1.55` over `x = 4 … 100`. It is the
  occupancy of the squares at the window edge, `0.81–1.01 × ψ½(x)` (even; the odd sector reaches `0.87–0.91` from `x = 16`),
  `ψ½(x) = Σ_{n<x} Λ(n)n^{−1/2} = 2√x − ζ′/ζ(½) + …`: at the edge each prime power's partner point has left the window, and its
  square charges `Λ(n)n^{−1/2}` with no cross term against it. The bottom vector sits at the edge (edge fraction up to 0.98) and
  is photon-free in the even sector; and `R` is negative on most of the class (59 of 60 directions at `x = 36, 100`). The
  thesis's 1.8 at `λ² = 100` is its bump class's bottom, which suppresses the edge.
* **Entering each prime as its whole Euler factor refunds nothing.** On the window the sections kernel and the truncated one are
  the same form; on the line a whole local factor bottoms at `−2 log p/(√p − 1)`, the sum of all its powers' diagonals (sealed
  `poissonK_le`, `Ex_zero`); with its far tail free, one prime still needs `δ_p = log p/√p` while one power is seen (the
  Carathéodory–Fejér bound) and `Σ_p δ_p ≥ ψ½(x)` at every level. Only one diagonal shared by all primes refunds part
  (`δ_P/ψ½ = 0.66–0.83`), and most of `δ_P` is spent on the photon direction: from `x = 6` the top eigenvector of the joint
  prime operator is the `cosh` representer (overlap² `0.86 → 0.995`), where the pole pays the primes' coherent mode (the
  window's form of the sealed `chebyshev_slice`). No constant-diagonal residual is nonnegative off the pole from `x = 3` on.
* **The pole block**: the even (`cosh`) entry stays within `0.35` of 0 at every level (the pole paying the coherent mode); the
  odd (`sinh`) entry is negative everywhere and grows like the edge occupancy.
* **Not resolved**: the joint prime operator's top off the photon. At `J = 40` it looked flat near 1.9 while `ψ½` grows; at
  `J = 60` it is higher (`2.13` at `x = 100`, `2.37` at 36) and still moving, so how much of the growth is the photon's is open.
  Nested bases give `top(T⊥) ≥ 2.13` at `x = 100`; `T ≤ D` gives `≤ ψ½(x)`.

## The photon weight, and what it says about the sections door's missing far frequencies

On a level-`x` window of either parity the far cosines read nothing (`spectral_cossum_far`) and the photon kernel reads
`M₊M₋ = c² − s²` (`photon_reads_pole` for even windows). So a completion with photon weight `κ` (the door
`pfLevel_of_grass_completion`'s input) forces `A₀ + κ(c² − s²) ≥ 0` on every level-`x` window: the even sector bounds `κ` below
(`κ ≥ κ_min`), the odd sector above (`κ ≤ κ_max`). Measured, the interval is the natural weight 2 to within
`1.4–1.8 ×` the even full form's bottom and `63–167 ×` the odd full form's bottom. By Krein's extension theorem (cited from
memory, not checked) a `κ` in the interval is also enough for a positive completion by a measure beyond `log x`.

What the measurement suggests about the door's missing rule: it is not a rule per prime or per Euler factor (those refund
nothing). Every far frequency is invisible to the window, so the only constraint on a completion is the windowed form itself;
the completion exists, by Krein, exactly when the level holds in both sectors with one photon weight, and that weight is pinned
to 2. The far frequencies are the positive extension of the level's own form; they carry no information the level does not.

## Lean (`PoleWeight.lean`, namespace `RH.Sections`; `test.sh PoleWeight`, `PoleWeight.out`: no errors, no warnings, no `sorry`, standard axioms)

| name | statement |
|---|---|
| **`weilForm_ge_of_grass_completion`** | for `x > 1`: frequencies `s_j > log x`, weights `d_j`, photon weight `c` making `archKernel τ − 2 Re (eulerDet'/eulerDet)(½ + iτ) + Σ d_j cos(τ s_j) + c·photonK(log x) τ ≥ 0` for `τ > 0` give `(2 − c)·poleMoment g² ≤ weilForm x g` on every level-`x` window, photon-free or not |
| `two_sub_le_weight_of_grass_completion` | under the same hypothesis, `2 − weilForm x g / poleMoment g² ≤ c` for every level-`x` window with `poleMoment g ≠ 0` |
| `fullLevel_of_grass_completion` | under the same hypothesis with `c ≤ 2`, `FullLevel x` (the whole form, pole term included, `≥ 0` on every level-`x` window) |
| **`riemannHypothesis_of_grass_ladder`** | the grass ladder door: one such completion with `c ≤ 2` at an integer level `n₀ ≥ 2`, and at every integer `n ≥ n₀` the domination of the frozen `fullLevel_succ_of_domination` (the stretched level-`n` kernel under the level-`(n + 1)` kernel up to far cosines), give RH: `FullLevel` climbs from `n₀`, gives `PFLevel` at every level above, `pfLevel_mono` carries it down to `4`, and the frozen `riemannHypothesis_of_pfLevel_ge_four` closes |

A composition of sealed statements (`weilForm_eq_kernel_photon`, `integral_sq_Ex`, `photon_reads_pole`, `spectral_cossum_far`,
the integrability lemmas) with the intake `Ex_eq_archKernel_sub_logDeriv`. They are the even half of the measured `κ` interval:
any window with a small Weil form against its pole moment bounds every completion's weight from below. The door they apply to
is `RH.Sections.pfLevel_of_grass_completion`: they constrain its input. At weight `c ≤ 2` the input gives the whole level, and that is the base of the domination ladder: `riemannHypothesis_of_grass_ladder` (2026-11-19, written and compiled with `test.sh`, standard axioms) needs one completion at one level and a domination at every level above it, where the sealed `riemannHypothesis_of_pinned_completions` needs a completion at every level. Not in Lean:
the odd half (`κ ≤ κ_max`) needs the sine-transform forms of `photon_reads_pole`, `integral_sq_Ex` and `spectral_cossum_far` for
odd windows, which the record does not have; and the converse (Krein's extension).

## The doors (`SquareDoor.lean`, namespace `RH.Sections.SquareDoor`; sealed imports only)

Checked with the lean-lsp MCP at the pin (Lean v4.33.1, Mathlib 0df444a; `SquareDoor.out`): `lean_diagnostic_messages` gives no
errors and no warnings; `lean_verify` passes the three doors with standard axioms only. The LSP cannot load
`.lake/intake_build/`, so `PoleWeight.lean` (which imports the intake `SectionsLevel`) was compiled with `test.sh`
(`lake env lean`). `SquareDoor.lean` restates its theorem on the sealed `Ex`, which is the Grassmann determinant's kernel by the
intake `Ex_eq_archKernel_sub_logDeriv`.

| name | statement |
|---|---|
| `sq_eq` | on a level-`x` window, the square of the lag `log n`, `∫_{[−a, a − log n]} (g(w) − g(w + log n))²`, is its occupancy `∫_{[−a, a − log n]} (g(w)² + g(w + log n)²)` minus `2·A_g(log n)` |
| `weilForm_eq_squareResidual_add` | `weilForm x g = squareResidual x g + Σ_{n ≤ x} Λ(n)n^{−1/2}·sq x g n`, with `squareResidual = 2·poleMoment² + archPart − Σ Λ(n)n^{−1/2}·occ`: the thesis's `A = R + Σ d_n†d_n` on this record's form, exactly |
| `pfLevel_of_squareResidual`, **`riemannHypothesis_of_squareResiduals`** | the additive door: `squareResidual ≥ 0` on photon-free windows at a level gives `PFLevel`; at every level `x > 2`, RH |
| `pfLevel_of_shared_diagonal`, **`riemannHypothesis_of_shared_diagonals`** | the shared-diagonal door: one `δ` with `2·primeComb ≤ δ∫g²` and `δ∫g² ≤ archPart` on photon-free windows at a level gives `PFLevel`; at every level `x > 2`, RH |
| `weilForm_ge_of_Ex_completion` | a completion of `Ex x` by frequencies beyond `log x` with photon weight `c` gives `(2 − c)·poleMoment² ≤ weilForm x g` on every level-`x` window |
| **`riemannHypothesis_of_pinned_completions`** | the pole block's door: such completions at every level `x > 2` with `c ≤ 2` give RH, each level holding with its pole term |

All three doors go onto the sealed photon-free route (`zeta_ne_zero_of_photonFree`, `photonFree_le_two`,
`riemann_hypothesis_of_zeta_ne_zero`). What each still needs:
* `riemannHypothesis_of_pinned_completions`: at every level `x > 2`, far frequencies making `Ex + far + c·photonK ≥ 0` with
  `c ≤ 2`. Measured: `c` is forced into `[κ_min, κ_max]`, and `κ_min = 2 − 8.5·10⁻⁸, 2 − 1.1·10⁻¹², 2 − 1.3·10⁻¹⁷` at
  `x = 3, 4, 5`, so `c ≤ 2` leaves the window `[κ_min, 2]`; the far frequencies themselves have no rule (by Krein, cited, they
  exist exactly when the level holds in both sectors).
* `riemannHypothesis_of_squareResiduals`: `arch + pole ≥` the squares' occupancy on photon-free windows at every level. Measured
  false from `x = 2.599` (one prime) on; the door is refuted at level 3 numerically, not in Lean.
* `riemannHypothesis_of_shared_diagonals`: one constant between the prime side and the archimedean part. Measured incompatible
  from `x = 3` on (`R_J⊥ < 0`; off the photon the needed constant is not resolved in `J`, and it rises with `J`).
`lean_minimal_hypotheses` on `weilForm_ge_of_Ex_completion`: every explicit hypothesis is load-bearing (`1 < x` for
`integral_sq_Ex`, the far frequencies beyond `log x`, the kernel inequality, the window).

Sealed whole by `scripts/seal_whole.py`: `SquareDoor`, and `PoleWeight` with its door `riemannHypothesis_of_grass_ladder` (2026-11-19, on the
`Sections`, `SectionsGrassmann`, `SectionsLevel` modules of unit 63).

## What it does not say

* No positivity is proved and nothing bears on `widen_core_ge_three` directly.
* `R < 0` is forced wherever the full form has a near-null vector outside the squares' kernels (`R = A − Σ d†d ≤ A`); the content
  is its size and place, not its sign.
* The basis is Legendre to `J = 60` in each parity; class bottoms are upper bounds for the true ones.

## Files

* `PoleWeight.lean`, `PoleWeight.out`, `test.sh`.
* `scratch/`: `residual_map.py` (the quick test: exact data, level matrices, spectra), `control.py`, `krein.py` (the one-prime
  threshold and the `κ` interval), `overlap.py`, `offpole.py`, `tables.py`; their logs, `run.jsonl`, `tables.md`, `krein_*.jsonl`.
  Not in git (regenerable): `cache40_*.json` (`residual_map.py polys 40 <parity>`), `ao_cache60_*.json` (the registered script's
  `polys 60 <parity>`).
* The registered run: `compute/receipts/2026-11-17_additive_overdraft/`, script `compute/sage/additive_overdraft/additive_overdraft.py`.
