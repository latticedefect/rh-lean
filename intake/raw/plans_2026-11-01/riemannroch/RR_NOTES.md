# Riemann–Roch effectivity for windows: notes (2026-11-01)

Tom: "the hodge index is right there", "okay solve it, mine what we have and openai and connection".

Target: `structure WeilRR (x)` in `paths/WeilRiemannRoch.lean` (committed at 97f3f2dd). File here: `RiemannRoch.lean`,
namespace `RH.RiemannRochAttack`, 525 lines, no holes, compiles with
`lake env lean intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean` (0 errors, 0 warnings). Every listed theorem
prints `[propext, Classical.choice, Quot.sound]` (32 checked; the list is in `LEDGER.md`).

## 0. Verdict first

**No unconditional progress toward RH. The Riemann–Roch route is RH again, in a new encoding, and the file proves that
precisely.**
- The target as stated (`B = −W`) is degenerate. Under RH, `rr` is vacuous and any `Eff` works, even `Eff = ⊥`.
- In the Hodge-correct form (`B = −Q`, `Q = W − 2M₀²`), the effectivity at a support `x` is *equivalent* to photon-free
  positivity at `x`.
- Every valid effective class must contain an open cone. So the natural closed classes (nonnegative windows,
  autocorrelations) cannot work.
- In OpenAI's mechanism, every step translates to windows as a formal identity except one: `h¹ ≥ 0`. For windows that
  step reads `W_x ≥ 0`, which is Weil positivity, which is RH.

The unconditional pieces are structural, and they hold:
- the degeneracy of the target;
- the minimal effective cone;
- the cohomological dictionary as identities;
- `eff_pole` for two natural classes;
- the `x ≤ 2` base case, inherited from the sealed `photonFree_le_two`;
- Riemann–Roch on `Spec ℤ` (the curve, not the surface).

## 1. The structural fact, checked first (§1)

`W_x(g) = 2M₀² + arch − primes` includes the pole term. Under RH the sealed `stability_iff_rh` gives `W_x ≥ 0` on
every window. (Used via `RH.Hub.leaf_iff_stability` and `leaf_iff_mathlibRH`, because `stability_iff_rh` is stated with
`RH.Thesis.RiemannHypothesis`.) So:

- `rr_vacuous_of_rh`: under RH, `0 < −W_x(g)` never holds.
- `weilRR_of_rh_any`: under RH, *every* class with `eff_pole` is a `WeilRR`, the empty class included.
- `rr_bot_iff`: with `Eff = ⊥`, `rr` at `x` is literally `∀ g, 0 ≤ W_x g` (stability at `x`).
- **`rr_any_eff_iff_rh`**: take any family `E x` satisfying `eff_pole`. Then `rr` at all supports holds iff RH. The choice of
  `Eff` carries no content.
- `exists_weilRR_iff_rh`.

This is the opposite of the surface picture. On a surface, classes with `D² > 0` exist unconditionally (the ample classes),
and Riemann–Roch turns that positivity into effectivity. With `B = −W`, positive classes exist only if RH fails.

## 2. The repaired statement `WeilRRQ` (§2)

`hodge/Hodge.lean` §2 uses `B = −A₀`, where `A₀ = gram` is the arch-plus-prime part *without* the pole term. At the
function level this is `photonFreePart x g = Q_x(g) = W_x(g) − 2M₀(g)²` (`photonFreePart_eq`:
`Q = (1/π)∫ĝ²k − 2·primeComb`). `WeilRRQ x` is `WeilRR` with `−Q` in place of `−W`.

- `WeilRRQ.toWeilRR`: the repaired statement is stronger than the target, with the same `Eff`. The step is
  `−W > 0 ⟹ −Q = −W + 2M₀² > 0`.
- `physical_of_weilRRQ`, `rh_of_weilRRQ`: it still gives photon-free positivity and RH.
- **`posCone_subset_eff`**: every valid `Eff` contains the positive cone `{Q < 0, M₀ > 0}`. So the minimal effective class
  is the positive-cone component, the analogue of the big cone.
- **`nonempty_weilRRQ_iff_pfAt`**: `Nonempty (WeilRRQ x) ↔ PFAt x`, per support. The converse uses `Eff = EffPole` (`M₀ > 0`).
- `weilRRQ_le_two`: unconditional for `1 < x ≤ 2`, from the sealed `RH.Stitch.B2.photonFree_le_two`.
- `weilRRQ_iff_rh`.
- **`photon_mem_posCone`, `photon_eff`**: on every receipted span (`A₀x₀ = c`, `R = ⟨c, x₀⟩ < 0`), the photon window
  `−Σ x₀ᵢ φᵢ` has `Q = R < 0` and `M₀ = −R > 0`. Ingredients: the sealed `weilForm_combo_all`, the vendored
  `poleMoment_combo'` and `isWindow_combo`, and `weilForm_smul` (proved here). So the photon window is effective for every
  valid `Eff`: "an ample class is effective". This is also why `B = −Q` is non-degenerate: under the receipt, the
  positive cone is nonempty, as `H² > 0` is for an ample `H`.

## 3. The Seshadri dictionary (§3)

### How OpenAI gets "`M² > 0` ⟹ `M^n` effective"
Source: `Intersection/PositiveSquareEffectivity.lean`, read-only.

- **Hypotheses:** `Surface.positive_square_eventually_effective` takes `L` ample, `0 < M²`, `0 ≤ L·M`.
- **Riemann–Roch.** `2χ(M^n) = n(n−1)M² + 2n(χ(M) − χ(O)) + 2χ(O)`
  (`arbitrary_power_euler_quadratic`, `GeneralSurfaceEuler.lean`). It comes from the ample-case
  `power_euler_quadratic` (`SurfaceQuadraticEuler.lean`) via an ample twist `L^d ⊗ M` and `twist_euler`.
- **Bounding `h²`.** OpenAI does not use Serre duality: there is no dual line bundle in that development. It uses
  `power_H2_linear_bound` (`Cohomology/GeneralSurfaceH2.lean`): `h²(M^n) ≤ B + Cn` when `0 ≤ L·M`. The proof untwists
  along an ample integral curve `C`, one step per power, with `h²(P ⊗ T) ≥ h²(T) − g(C)`.
- **`h¹ ≥ 0`.** It enters as `Nat.cast_nonneg`, because `h¹` is a dimension.
- **Conclusion.** `2h⁰ = 2χ + 2h¹ − 2h² ≥ n(n−1)M² + O(n) > 0` for `n ≫ 0`, using `quadratic_lower_eventually_pos`
  (`SurfacePositiveSquare.lean`).
- **Effectivity to degree.** `Surface.effective_mixed_nonneg` (`EffectiveDegree.lean`): a nonzero section gives
  `L·M ≥ 0`.

### Abstracted here (Mathlib only)
- `euler_effectivity`: `χ = h⁰ − h¹ + h²`, `h¹ ≥ 0`, `χ > 0` ⟹ `h⁰ + h² > 0`.
- `eventually_h0_pos`: OpenAI's integer argument with its hypotheses abstracted (quadratic `χ`, `h¹ ≥ 0`,
  `h² ≤ B + Cn` ⟹ `h⁰(n) > 0` for `n ≫ 0`). It is re-proved here, not copied.

### Dictionary

| surface (`C×C`; OpenAI's Seshadri) | windows (this file) | status |
|---|---|---|
| line bundle / divisor class `M` | even smooth window `g` on `[−log x/2, log x/2]` | — |
| tensor power `M^n` | scaling `c·g`. Windows are numerical classes ⊗ ℝ, so "`nD` effective" collapses to a cone condition | — |
| intersection pairing `mixedEuler` | `B(g, h) = −Q(g, h) = −gram` | sealed `weilForm_combo_all` |
| ample `L` (fibre class `e₁+e₂`, the two trivial classes) | the photon: the pole functional `M₀(g) = ∫ g e^{−w/2} = ĝ(i/2)`. On a span its representer `x₀ = A₀⁻¹c` | `hodge/Hodge.lean` §2 |
| `L² > 0` (`selfIntersection_pos`) | `R = ⟨c, x₀⟩ < 0` (numeric receipt `R = −1/2`). The photon window lies in the positive cone | `photon_mem_posCone` |
| `h⁰(M)` | `(∫ g e^{−w/2})²`, the pole at `s = 1` | `h0W` |
| `h²(M)` | `(∫ g e^{+w/2})²`, the pole at `s = 0` | `h2W` |
| Serre duality `h²(M) = h⁰(K − M)` | the flip `w ↦ −w` (`s ↦ 1 − s`). On even windows the two pole pairings agree | **`serre_duality_window`**, `h2W_eq_h0W` |
| `h¹(M)` | `W_x(g)`, the zero side of the explicit formula | `h1W` |
| `χ = h⁰ − h¹ + h²` | `−Q = 2M₀² − W` | **`chiW_eq`** |
| `χ(M^n)` quadratic in `n`, with leading term `n²M²/2` | `χ(c·g) = c²·χ(g)`: a pure quadratic, with no `K·D` and no `χ(O)` term | **`chiW_smul`**, `weilForm_smul` |
| `h²(M^n) ≤ B + Cn` from `L·M ≥ 0` | not needed: `h² = h⁰` exactly, by the flip | — |
| **`h¹ ≥ 0` (a dimension: free)** | **`W_x(g) ≥ 0`: Weil positivity, which is RH** | `h1_nonneg_iff_rh` |
| effective: `∃ s ≠ 0 ∈ H⁰(M)` | `EffPole` (`M₀ > 0`, the minimal class); `EffNonneg`; `EffAuto` | §4 |
| `effective_mixed_nonneg` (`L·D ≥ 0`) | `eff_pole` | `eff_pole_nonneg`, `eff_pole_auto` |
| `positive_square_eventually_effective` | from `h¹ ≥ 0` at `x`: `−Q > 0 ⟹ 2M₀² > 0 ⟹ ±g ∈ EffPole` | **`weilRRQ_of_h1_nonneg`** |
| Hodge index | photon-free positivity | `physical_of_weilRRQ` |
| Riemann–Roch on the curve | Riemann–Roch on `Spec ℤ`: the theta transformation law | **`arakelov_rr`** (§5) |
| sections of bounded degree | Paley–Wiener: support `log x` ↔ `ĝ` entire of exponential type `log x/2`; `h⁰ = ĝ(i/2)²` is evaluation at the pole point | informal only |

**Reading.** OpenAI's argument runs on windows verbatim (`weilRRQ_of_h1_nonneg`), and every ingredient is a formal identity
except `h¹ ≥ 0`. On a surface that step is free, because `h¹` is the dimension of a vector space. For windows, "`h¹`" is
the zero sum `Σ_ρ ĝ(γ_ρ)²`, not a dimension, and its nonnegativity is RH (`h1_nonneg_iff_rh`). To make the route work,
one would need an honest cohomology `H¹` for `Spec ℤ` whose dimension, or a positive-definite norm on it, computes `W_x`.
That is the Connes–Consani program. Nothing here supplies it.

## 4. Natural effective classes (§4)

**Proved `eff_pole`:**
- `EffNonneg` (`g ≥ 0`, `g ≢ 0`): `eff_pole_nonneg`. The photon density `e^{−w/2} > 0` is "ample".
- **`poleMoment_autocorr`**: `M₀(A_h) = (∫ h e^{t/2}) · (∫ h e^{−t/2})` for continuous, compactly supported `h`
  (Fubini plus translation invariance). This is a *product* of the two pole pairings, not `|ĥ(i/2)|²`. So
  positive-definiteness alone does **not** give `M₀ ≥ 0`: for non-even `h` the two factors can have opposite signs.
- `poleMoment_autocorr_even`: for even `h` the two factors agree (the flip again), so `M₀(A_h) = (∫ h e^{−t/2})²`.
- `EffAuto` (even autocorrelations with nonzero pole pairing): `eff_pole_auto`.

**Why neither satisfies `rr`.** `posCone_subset_eff` forces `Eff ⊇ {Q < 0, M₀ > 0}`. That set is open: two strict
inequalities of forms that are continuous in an `H^s` norm, since `k(τ)` grows like `log τ`. `EffNonneg` and `EffAuto` are
closed cones with empty interior. A sign-changing or Fourier-negative perturbation of a positive-cone window stays in the
positive cone:
- For `EffNonneg`: a small even pair of negative bumps near `±log x/2`, where `g → 0`.
- For `EffAuto`: a modulated bump at a frequency `τ₁` where `ĝ(τ₁) = O(τ₁^{−N})`, with amplitude `τ₁^{−N/2}`.

So `rr` fails unconditionally for both as soon as the positive cone at `x` is nonempty. That holds on every receipted
span by `photon_mem_posCone`.

What is formalised of this:
- `not_rr_of_witness`;
- `not_rr_nonneg_of_witness`;
- `not_rr_nonneg_of_photon_signChange`: if a receipted photon window `Σ x₀ᵢ φᵢ` is positive anywhere, nonnegative windows
  fail `rr`.

What is not formalised: the openness and perturbation argument. It is informal, as written above. Whether the receipted
photon windows change sign was **not checked numerically**.

Lee–Yang / ferromagnetic classes (`ruelle/`) are closed cones of the same kind: positive coefficients, or real-rootedness
preserved under products. The same obstruction applies to any class that is closed under limits and has empty interior.

## 5. Riemann–Roch on `Spec ℤ` (§5), unconditional

Take `θ(t) = 1 + 2ψ(t) = Σ_ℤ e^{−πn²t}`, with `ψ` from `Vendor.Nov01.Polya`. Set `h⁰(d) = log θ(e^{−2d})`; this is van der
Geer–Schoof's `h⁰` of the Arakelov divisor of degree `d`.
- `thetaR_S`: `θ(1/t) = √t θ(t)`, from the sealed `psi_S_transform`.
- **`arakelov_rr`**: `h⁰(d) − h⁰(−d) = d`. This is Riemann–Roch with `K = 0` and `|disc| = 1`. Serre duality here is
  Poisson summation, i.e. the functional equation.
- `h0Ar_nonneg`, **`deg_le_h0Ar`**: `h⁰(D) ≥ deg D` (Riemann's inequality: positive degree gives sections).

This is the *curve* level, which is classical and unconditional. The Hodge index needs Riemann–Roch on the *surface*
`Spec ℤ × Spec ℤ`, which does not exist as a theory. §3 shows the surface-level `h¹ ≥ 0` is exactly where RH sits.

## 6. The exact remaining statement

At each support `x > 1`, the remaining statement is any one of the following equivalent forms. All of the equivalences
are proved here.

```
PFAt x  :=  ∀ g, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g
         ⟺  Nonempty (WeilRRQ x)                                  -- nonempty_weilRRQ_iff_pfAt
         ⟺  rr_Q for Eff = {M₀ > 0}:  Q_x g < 0 → M₀ g ≠ 0       -- weilRRQ_of_pfAt / physical_of_weilRRQ
```

- Proved for `1 < x ≤ 2` (`weilRRQ_le_two`); open for `x > 2`.
- OpenAI's mechanism needs the per-support statement `h¹ ≥ 0`, i.e. `∀ g, IsWindow x g → 0 ≤ weilForm x g`. That is
  stronger per support, and equivalent to RH over all supports.
- For a natural closed `Eff` (nonnegative windows, autocorrelations), `rr` is not RH-strength. It is false whenever the
  positive cone at `x` is nonempty. That uses the informal perturbation argument of §4; formally, it is false given an
  explicit witness (`not_rr_of_witness`).
