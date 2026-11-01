# CONNECTIONS — the Weil form to the finite-matrix theorems (connect_weil, 2026-11-01)

One file: `ConnectWeil.lean` (namespace `RH.ConnectWeil`, about 680 lines). It compiles with `lake env lean` and no errors
or warnings at Lean v4.33.1 / Mathlib 0df444a. It imports only sealed modules plus Mathlib:
`Def_RH_Thesis_WeilForm`, `Thm_RH_Thesis_CC_{integrable_mul_cont, fourier_window, fourier_sq_window, hasSum_termK, termK_nonneg}`,
`Thm_RH_Thesis_Fib_{moment_eq_cosh, poleMoment_eq_moment_one}`, and `Vendor.Nov01.{PhotonSplit, EvenGround, WidenCore}`.
No `sorry`, `axiom`, `native_decide`, `#eval`, `unsafe`, `extern`, `implemented_by`, `partial def`. Every theorem named below
has `#print axioms` = `[propext, Classical.choice, Quot.sound]` (checked from a scratch copy, not left in the file).
Intake only: not built, not in `lakefile.lean`, nothing committed.

Status words: **proved** (unconditional, in the file), **under H** (proved given a stated hypothesis), **quoted** (a
number or claim from a receipt, not proved here), **open**.

## Task 1 — the bilinear form

| piece | Lean name | status |
|---|---|---|
| `crossAutocorr g h t = ∫ g(w)h(w+t)`, `primeBilin`, `archBilin`, `weilBilin x g h = 2M₀(g)M₀(h) + (1/π)∫ĝĥk − 2·primeBilin` | same | defs |
| `weilForm x g = weilBilin x g g` | `weilForm_eq_weilBilin` | **proved**, no hypothesis on `g` |
| integrability of `g·e^{−w/2}`, `g·cos(τw)`, `g(w)h(w+t)` for level-`y` windows | `int_pole`, `int_cos`, `int_cross` | **proved** (from the sealed `integrable_mul_cont`) |
| a finite combination `Σ vᵢφᵢ` of level-`y` windows is a level-`y` window | `isWindow_combo` | **proved** |
| linearity of pole moment, cosine transform, autocorrelation, prime comb, arch energy on a finite combination | `poleMoment_combo`, `cosTransform_combo`, `autocorr_combo`, `primeComb_combo`, `archEnergy_combo` | **proved**; `archEnergy_combo` takes `ArchInt φ` (see Task 2) |
| symmetry of the cross-autocorrelation for even `g, h` | `crossAutocorr_comm` | **proved** (translation and reflection invariance of the integral) |
| `A₀` is a symmetric matrix | `gram_transpose` | **proved** (needs evenness, which `IsWindow` carries) |
| integrability of the arch integrand `ĝ ĥ k` on `(0,∞)` | `archWin_all`, `archInt_all` | **proved** from `IsWindow` (below) |

The integrability of `ĝ ĥ k` is not in any sealed theorem (`Throat.arch_split` carries it as a hypothesis). It is proved here:
`cosTransform_decay` (by the sealed `fourier_sq_window`/`fourier_window`, `ĝ(τ) = 𝓕S(τ/2π)` for a Schwartz `S`, so
`|ĝ(τ)|(1+τ²/4π²) ≤ C`); `archKernel_abs_le` (`0 ≤ k(τ)−k(0) ≤ C|τ|` from `hasSum_termK` and `termK n τ ≤ |τ|·4/(n+1)²`);
`archKernel_measurable` (pointwise limit of the partial sums); `cosTransform_continuous`; then `key_ineq` gives
`|ĝ² k| ≤ K(1+τ²)⁻¹`, integrable by Mathlib's `integrable_inv_one_add_sq`. The weaker linear bound on `k` (not the true `log τ`)
is all this needs. Polarisation (`archInt_of_archWin`) extends single-window integrability to every pair.

## Task 2 — the quadratic-form identity

`weilForm_combo_all`: for `φ : ι → ℝ → ℝ` (finite `ι`) with every `φᵢ` a level-`y` window and any `x`,

    weilForm x (Σ vᵢφᵢ) = vᵀ A₀ v + 2 (c·v)²,    A₀ᵢⱼ = (1/π)∫ĝᵢĝⱼk − 2Σ_{n≤x} Λ(n)n^{−1/2} A_{φᵢ,φⱼ}(log n),   cᵢ = M₀(φᵢ).

**Proved**, unconditional (`gram`, `poleVec`, `weilForm_combo`, `weilForm_combo_all`). Also `poleMoment (Σ vᵢφᵢ) = c·v`
(`poleMoment_combo'`). Level independence: `gram_succ` shows `A₀` at level `x = n+1` equals `A₀` at level `n` on a family of
level-`n+1` windows (the cross-autocorrelation vanishes at the endpoint, `crossAutocorr_endpoint_zero`); this is the matrix
form of the sealed `weilForm_succ_eq`.

## Task 3 — photon split on a span

Definitions: `PFSpan x φ` (photon-free positivity of `weilForm x` on `span φ`, the finite-span `PFLevel`), `PosSpan x φ` (full
positivity), `PFMat x φ` (`w ⊥ c ⟹ 0 ≤ wᵀA₀w`).

| statement | name | status |
|---|---|---|
| `PFSpan ⟺ PFMat` | `pfSpan_iff_pfMat` | **proved** (with `archInt_all`) |
| given `A₀x₀ = c`, `R = c·x₀ ≠ 0`: `PosSpan ⟺ PFMat ∧ 0 ≤ R(1+2R)` | `posSpan_iff_pfMat_and_resolvent` | **proved**; this is `nonneg_iff_photonFree_and_resolvent_vendored` at `t = 2` |
| given `A₀x₀ = c`, `R = −1/2` (the receipt's K4): `PosSpan ⟺ PFMat` | `posSpan_iff_pfMat_of_R_eq_all` | **proved**; the resolvent half is the equality `R(1+2R) = 0` |
| given `A₀x₀ = c`, `R < 0`: `PFMat ⟺ A₀ has no 2-dimensional negative subspace` (matrix form of "one negative eigenvalue", i.e. `μ₁(A₀) ≥ 0`) | `pf_iff_index_le_one`, `pfSpan_iff_index_le_one` | **proved** (photon split at `t = 0`) |
| `R = −1/2`, one negative eigenvalue, `μ₁(A₀) = λ(n+1)·1.0003` | — | **quoted** (receipt `2026-11-01_widen_budget`, K4; converged only at `n = 2`) |

What the receipt's K4 sentence "the resolvent half is free and the whole content of the step is `μ₁(A₀) ≥ 0`" becomes in Lean:
given the existence of `x₀` with `A₀x₀ = c` and `R<0`, `PosSpan` on the span ⟺ `PFMat` ⟺ `A₀` has index at most one.
That `x₀` exists, and that `R = −1/2`, are not proved (see Open).

**Parity.** What is true and proved: `cosTransform_odd` (the arch term annihilates odd functions) and
`poleMoment_window_eq_cosh` (for an even window `M₀(g) = ∫ g cosh(w/2)`: the flip-odd part `sinh` of the pole vector `e^{−w/2}`
drops out, so on the even sector the pole vector is the cosh moment). What I could not do as stated: "for even windows with the
flip, the odd sector has no pole term". `IsWindow` forces `g` even, so in Lean the odd sector is not in the domain of
`weilForm` at all, and the sealed `weilForm` is not flip-symmetric on mixed parity (its prime comb uses `A_g(+log n)` only, and
for `g` odd `M₀(g) = −∫ g sinh(w/2) ≠ 0`). The even/odd block structure belongs to a symmetrised form. A parallel Lean framework
for that exists in the repo (`Theorems/Thm_RH_WeilParity_*`, `Def_RH_WeilParity_*`: `weil_odd`, `weil_parity_split`,
`weilPositive_of_sectors`, on a Weil *distribution* `weil` of convolution squares). I did not check how its `weil` relates to
`weilForm`; that is the next connection point, unattempted.

**Even ground state.** `gram_simple_even_ground` is `simple_even_ground_vendored` applied to `gram x φ`, **under H_Z**:
`A₀` is an irreducible Z-matrix (off-diagonals ≤ 0) with a flip symmetry. A pointwise basis gives that structure (that is the
`EvenGround` docstring), a basis of smooth windows has no reason to; no claim is made that any smooth basis satisfies H_Z.
This wrapper is wiring, not an advance.

## Task 4 — the finite-dimensional `widen_core`

    WidenCore n  :=  ∀ g, IsWindow (n+1) g → poleMoment g = 0 → 0 ≤ weilForm n g        (the sealed hypothesis `hcore n`)

| statement | name | status |
|---|---|---|
| on each span: `PFSpan n φ ⟺ PFMat n φ` for level-`n+1` windows `φ` | `pfSpan_iff_pfMat` | **proved** |
| `WidenCore n ⟺ ∀ N, ∀ φ : Fin N → windows of level n+1, PFMat n φ` | `widenCore_iff_allSpans_all` | **proved** |
| `(∀ n ≥ 2, ∀ N φ, PFMat n φ) ⟹ RiemannHypothesis` | `riemannHypothesis_of_matrices` | **proved**, via the sealed `riemannHypothesis_of_widen_core_vendored`; needs no `PFLevel n` hypothesis |
| `PFMat (n+1) φ ⟺ PFMat n φ` for level-`n+1` windows | `pfMat_succ_iff` | **proved** |
| Galerkin closure: fixed sequence `φ : ℕ → windows`, `∀ N, PFMat n (φ|_{<N})`, and pole-free combinations that approximate every pole-free window in `weilForm`-value ⟹ `WidenCore n` | `widenCore_of_galerkin_all` | **proved**, under H_dense (the approximation hypothesis `hdense`) and H_mat (`hmat`) |

### Exactly what is still needed

`WidenCore n` is *equivalent* to the matrix statement over all finite families. Passing from finite spans to all windows is
not a limit: every window already lies in its own span (`N = 1`), so the reduction is free, and in the same breath it is
vacuous. The content is the matrix inequality, uniformly over every finite family of level-`n+1` windows. What is missing, in
order of how much each would buy:

1. **H_mat, the arithmetic.** `A₀ ≥ 0` on `c^⊥` for a fixed explicit basis and every truncation `N`. In index form: `A₀`
   has no 2-dimensional negative subspace. Nothing in the repo proves this; it is `PFLevel (n+1)`, i.e. RH. The receipt
   `widen_budget` says no inequality built from the O(1) pieces (K1, K2, K3) implies it; every margin is `λ(n+1)` itself
   (`9.5e−4`, `9.9e−8`, `3e−12`, …), and the budget closes by cancellation of terms far larger than the margin.
2. **Existence of `x₀` with `A₀x₀ = c` and `R = −1/2`.** Lean has this only as a hypothesis. For a given finite family
   `A₀` may be singular and `c` outside its range; `R = −1/2` is a numerical observation (`1 + 2R = −4.24e−8` at `n = 2`,
   shrinking after), unproved. Without it the resolvent half of `posSpan_iff_pfMat_and_resolvent` is open and the index form
   (`pfSpan_iff_index_le_one`) is not available.
3. **H_dense, continuity and density.** `weilForm n` continuous in a topology in which a fixed basis is dense in the pole-free
   level-`n+1` windows. I did not do this analysis. The pole term (Cauchy–Schwarz on a fixed support) and the prime term
   (`|A_{g,h}(t)| ≤ ‖g‖₂‖h‖₂` and a finite sum) are continuous in `L²` and I expect them easy; the arch term `∫ĝ²k` with
   `k ~ log τ` needs a Sobolev-type norm (`H^s`, `s>0`), and the pole-free constraint must survive the approximation (a
   rank-one correction). None of this is in the file. It matters only for a route through a fixed countable basis; the route
   through "all finite families" (`riemannHypothesis_of_matrices`) does not use it.
4. **A basis in which H_mat can be attacked.** Smooth even windows supported in `|w| ≤ log(n+1)/2` (prolate or Hermite type)
   give dense Gram matrices; the Z-matrix structure the `EvenGround` theorems exploit lives in a pointwise basis, which is not
   made of smooth windows, so connecting the two needs a limit of discretisations that is also not in the file.

## What is quoted, not proved
All numbers from `compute/receipts/2026-11-01_widen_budget/RESULTS.md` (K4: `R = −1/2`, one negative eigenvalue of `A₀`,
`μ₁(A₀) = 1.0003·λ(3)`, converged only at `n = 2`). The Lean side supplies the equivalences those numbers plug into, not the numbers.

## Not done
- Sonnet exploration: the work was done directly, no subagents were launched.
- The `WeilParity` framework was located but not related to `weilForm` (above).
- The post-bash hook (`scripts/hooks/post-bash-check.sh`) printed `statements.lock` failures for hundreds of unrelated
  `Theorems/` files throughout this session (the lock appears out of date with the tree, probably from other agents' work). I did
  not touch the lock, the scripts, or any file outside this folder.
- No `lake build`, no `scripts/forbidden-scan.sh` (it scans the repository; I grepped this file for the forbidden tokens: none).
