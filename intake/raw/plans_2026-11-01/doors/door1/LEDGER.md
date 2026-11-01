# Door 1 LEDGER: widen_core as matrix inertia (2026-11-01)

File: `Door1.lean` (this folder). Compiles against the pin through the shared LSP: 0 errors, 2 `sorry` warnings.
Conclusion: `RH.Door1.riemannHypothesis_door1 : RiemannHypothesis`, via the sealed `RH.Stitch.riemannHypothesis_of_widen_core_vendored`.

Verdict in one line: the door is RH-strength (shown in Lean below). The skeleton splits it into an index half
(`noNegPlane_step`) and a ghost half (`ghost_approx`); neither is a lemma I can prove.

## Definitions
* `Bq x g h := (1/π) archBilin g h - 2 primeBilin x g h` (the Gram entry of `ConnectWeil.gram`), `Aq x g := Bq x g g`.
  `weilForm x g = Aq x g + 2 M₀(g)²` is `weilForm_eq_Aq_add` (filled).
* `NoNegPlane x y`: `∀ g h`, level-`y` windows, `∃ a b, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ Aq x (a g + b h)`.
* `GhostApprox x y`: `∃ δ > 0, ∀ w`, level-`y` window with `M₀ w = 0`, `∀ ε > 0, ∃ e`, level-`y` window, `Aq x e ≤ -δ ∧ |Bq x e w| < ε`.

## Filled (all `[propext, Classical.choice, Quot.sound]`, checked with lean_verify)
| name | statement (short) |
|---|---|
| `weilForm_eq_Aq_add` | `weilForm x g = Aq x g + 2 * poleMoment g ^ 2` |
| `isWindow_lin2`, `Aq_lin2` | two-term combinations of windows are windows; `Aq(a g + b h) = a² Aq g + 2ab Bq g h + b² Aq h` (via the sealed `weilForm_combo_all_vendored`, `gram_transpose`) |
| `widenCore_of_noNegPlane_ghost` | `NoNegPlane n (n+1) → GhostApprox n (n+1) → WidenCore n`. The 2x2 argument: a pole-free `w` with `A w = -d < 0`, a ghost `e` with `A e <= -δ`, `|B(e,w)|` below `min 1 (δd/2)`, then `δa² - 2abB + db² > 0` for `(a,b) ≠ 0`, so the plane is negative definite. **No `x₀` and no `R` is needed.** |
| `noNegPlane_of_pf` / `noNegPlane_of_widenCore` | converse: photon-free positivity at cut `x` on level-`y` windows implies `NoNegPlane x y` (take the combination with `M₀ = 0`). So `NoNegPlane` at all levels is **necessary** for RH: the index half cannot be weaker than RH. |
| `Aq_succ`, `noNegPlane_succ_iff` | for `n ≥ 1`: `NoNegPlane (n+1) (n+1) ↔ NoNegPlane n (n+1)` (the sealed `primeBilin_succ`; level independence of the Gram matrix) |
| `noNegPlane_two` | `NoNegPlane 2 2` from the sealed `photonFree_le_two_vendored` (the base case) |
| `negExists_of_ghost` | a ghost yields a window with `Aq < 0` |
| `noNegPlane_all` | `∀ n ≥ 2, NoNegPlane n (n+1)` from `noNegPlane_two`, `noNegPlane_succ_iff`, `noNegPlane_step` (induction) |
| `riemannHypothesis_door1` | RH from `noNegPlane_step` and `ghost_approx` (depends on `sorryAx` through those two only) |

## Open sorries
1. `noNegPlane_step {n} (hn : 2 ≤ n) (h : NoNegPlane (n:ℝ) (n:ℝ)) : NoNegPlane (n:ℝ) ((n:ℝ)+1)`.
   True under RH. By `noNegPlane_of_widenCore` it is implied by photon-free positivity at level `n+1`, and with
   `ghost_approx` it implies it; so it is **RH-strength** (the integer widening step itself in the language of inertia,
   "A₀ gains no second negative square when the support grows from log n/2 to log(n+1)/2"). Not attackable by any
   inequality built from the O(1) pieces: K1 to K3 are refuted (`compute/receipts/2026-11-01_widen_budget`, margin is
   λ(n+1) = 9.5e-4, 9.9e-8, 3e-12, ... against terms of order 0.1 to 1). Plain dilation is dead (HOLES.md: it destroys
   `M₀ = 0` and costs the comb derivative). Interlacing/monotonicity in the window length only gives the wrong direction:
   `V_n ⊂ V_{n+1}` and the form is the same on both (`Aq_succ`), so the index is monotone non-decreasing in `n`; the claim is
   that it stops at 1.
2. `ghost_approx {n} (hn : 2 ≤ n) : GhostApprox (n:ℝ) ((n:ℝ)+1)`.
   A statement about the form `A` alone (no zero information in the statement). Believed true: R = -1/2 and `A e ≈ R` at
   every level of the receipt, one negative eigenvalue of `A₀` whose eigenvector overlaps cosh(w/2) at >= 0.9998 (LIVE_PROOF §8).
   Unproved. Reformulations I verified on paper:
   * On a pole-free `w`, `Bq e w = W(e,w)` (the full Weil bilinear form), so the ghost is a negative vector (`W(e) < 2 M₀(e)²`)
     that is nearly W-orthogonal to all pole-free windows.
   * If `W` were >= 0 on the span, Cauchy-Schwarz would turn "inf over `{M₀ = 1}` of `W` is 0" into the ghost (`|W(e,w)|² <= W(e) W(w)`).
     That needs positivity, i.e. RH, so it cannot be the proof.
   * An exact minimiser of `W` on `{M₀ = 1}` would give exact orthogonality (first-order condition), but no such smooth compactly
     supported minimiser exists in `V`: `He = cosh(w/2)` on the open interval forces the solution to lose smoothness at the endpoints
     (log-order operator, Dirichlet problem), so only an approximate ghost can live in `V`. Hence the `ε`.
   * Necessary part: `negExists`: a level-`(n+1)` window with `Aq n g < 0`. Numerically true at all tested `n` (receipt: one negative
     eigenvalue of `A₀`). Plausibly provable by hand for fixed small `n` (nonnegative `g`, `k(τ) < 0` on the bulk of `ĝ²` since
     `k(0) ≈ -5.37`, comb term `>= 0` for `g >= 0`), but it is only a necessary condition of (2), not a fill.
   Verdict: plausibly attackable as a stand-alone functional-analytic statement (Hahn-Banach/closure of the range of `Bq` in the
   pointwise topology, plus a uniform negative value). No Lean progress made on it in this pass.

## Considered and dropped
* Pontryagin/Krein: `RH.PencilGaps.pencilGram_card_negEigen_le_one` and `poleFreeForm_noNegPlane_of_pencilGram` (sealed theorem
  stubs) give `NoNegPlane` for the pole-free form **if it is a pencil Gram of vectors in a Brandt module**. For the Weil form of ζ that
  hypothesis is LIVE_PROOF §7's "Link 5", which is RH-strength; it is a different framework (WeilWindow/BrandtTower), not `RH.Thesis.weilForm`.
* Perron/Z-matrix: `simple_even_ground`/`ground_pos` give a simple positive ground state, hence the one negative square, but they say
  nothing about the second eigenvalue, which is the content. (`gram_simple_even_ground` needs H_Z, the pointwise basis.)
* Resolvent/R route: `pfSpan_iff_index_le_one_vendored` needs `x₀` with `A₀x₀ = c`, `R < 0`; existence for an arbitrary finite
  family is not available. `GhostApprox` replaces it and is what the 2x2 argument actually needs.
* Birman-Schwinger/min-max: the arch kernel `k` is negative near 0, so `A` has no positive part to factor `H₀^{-1/2} K H₀^{-1/2}`.

## OpenAI geometry check (Tom: "you don't see the calabi manifolds"), `OAI/Geometry/`
Searched `SmoothYau/NodalMeasure`, `SmoothYau/Spectrum`, `NodalSets/*`, `RCD/*`. Contents: Hausdorff measure and quantitative
persistence of nodal sets of *spherical* eigenfunctions, smooth/Hessian estimates, heat-kernel and coordinate machinery. No Sturm
oscillation, no "k-th eigenfunction has k sign changes", no Courant nodal-domain theorem, no 1D discrete/continuous oscillation lemma.
The only relevant items are abstract min-max statements on a real Hilbert space (`NodalSets/Spectral/`):
`finite_eigenframe_minmax` (Courant-Fischer for a compact positive symmetric operator with an orthonormal eigenframe),
`compact_positive_finite_variational_eigenframe`, `compact_positive_max_eigenvector`, `compact_eigenframe_card_bound`,
`subspace_nonzero_orthogonal_constraints`. None is used: they need a compact positive operator `T` with `A = I - T` on a Hilbert
completion, which the Weil form is not known to have (see Birman-Schwinger above); on a finite family the sealed
`pf_iff_index_le_one` already covers the finite-dimensional content. Nothing ported, so no v4.34 to v4.33 drift to report.
`Combinatorics/HoneycombChords/Interlacing.lean` is polynomial interlacing for real-rooted polynomials; not relevant to the form.

## Round 2
`doors/door2..4/LEDGER.md` did not exist when I looked (only `Door2.lean`, `Door3.lean`, `Door4.lean`, scratch files). From their
headers: Door 2 (`EvenSectorPositive`, shown equal to RH), Door 3 (real-zero/Lee-Yang to Ξ), Door 4 (Casimir transfer) are all
statements on the zeros or on the full Weil form; none states a lemma about the index of the pole-free form, so none feeds
`noNegPlane_step` or `ghost_approx`. Retry of my two open sorries after reading them: no change.

## Ghost chase (2026-11-01, `doors/ghost/`)
`ghost_approx` is **not** an independent half. `Ghost.lean` proves (no sorry, pure trio) `ghost_iff`:
`GhostApprox x y <-> ¬NoNegPlane x y ∨ (NegExists x y ∧ PFq x y)`, where `PFq (n, n+1)` is `WidenCore n`. So
`ghost_approx n` is exactly `WidenCore n ∨ index >= 2` (given one negative vector), and `WidenCore n <-> NoNegPlane ∧ GhostApprox`
(`widenCore_iff_noNegPlane_ghost`): the two halves of Door 1 together are `WidenCore`, and the ghost half alone is photon-free positivity.
`δ` plays no role (`ghost_of_ratio`). The brief's `inf_{M₀=1}W = 0` and `W >= 0` across the pole are not needed: `W >= 0` on pole-free windows plus one window
with `W < 2M₀²` suffices (`ghost_of_weil_small`). Verdict RH-strength/circular. Only non-circular input left: `negExists_level` (a window with
`Aq n g < 0`), numerically `-0.1199` at level 3, a digamma estimate, one `sorry`. Details: `doors/ghost/NOTES.md`.
