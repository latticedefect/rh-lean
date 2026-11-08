# connes_quadratic — Connes–van Suijlekom 2025, the pieces not yet in Lean, against the sealed `RH.ConnesVS` and the intake

Tom: "download pdf into refs, read and see if any math we can lift and formalize to help us", then "okkay formalize and see how
they compare to the sealed and intake", "I've definely done topelienz before", "we have the lean mcp".

Source: `literature/papers/connes2025quadraticforms.pdf` (arXiv:2511.23257v1, read in full from the PDF; note
`literature/papers/connes2025quadraticforms.md`). The paper's §§5–6 were formalized on 2026-10-31 from the HTML rendering
(`intake/raw/plans_2026-10-31/connes_vansuijlekom/`, sealed as the 56 `RH.ConnesVS.*` statements, unit 42, none open). This folder
adds the three pieces that were not: Cor. 1.1 (Toeplitz), Prop. 4.1 (kernel → special form), and the two gaps that NOTES §3 of the
2026-10-31 intake lists for `theorem_6_1`.

Checked: every file clean in the lean-lsp server and compiled with `lake env lean <file>` from the repository root (exit 0, no
output); `lean_verify` on the main theorems gives `propext, Classical.choice, Quot.sound`; no `sorry`/`axiom`/`native_decide`;
no declaration name repeated across the three files (all in `RH.ConnesVSQuad`, a namespace used nowhere else). Not built by lake,
not in the DAG, not in the lock.

| file | decls | what | proved by |
|---|---|---|---|
| `Toeplitz.lean` | 13 | Cor. 1.1 / Prop. 2.2 + Lee–Yang hookup | orchestrator |
| `Prop41.lean` | 32 | Prop. 4.1, eqs. (8)–(9), `SpecialQ` for Diracs, densities, pole, prime comb | Opus subagent, re-checked here |
| `Gaps.lean` | 16 | `hU` removed; `ftl2` = transform of an L² function; Thm 6.1 in function form | Opus subagent, re-checked here |

## 1. `Toeplitz.lean` — kernel polynomials of PSD Toeplitz matrices have their zeros on the unit circle

- `kernel_roots_on_circle`: `T = toep n c` (entry `(i, j)` = `c (j − i)`) positive semidefinite, kernel the line through `ξ ≠ 0`
  ⟹ every zero of `Σ ξ_j z^j` has `‖z‖ = 1`. Complex Hermitian, the paper's generality ("rank n" = one-dimensional kernel).
- `ground_state_roots_on_circle`: the same for `T − λ·1` (the lowest eigenvector of any Hermitian Toeplitz matrix with a simple
  lowest eigenvalue), via `toep_sub_smul_one`.
- `kernel_poly_leeYang`: the kernel polynomial satisfies `hLY` and `hSI` of the sealed door `RH.ConnectLeeYang.rh_of_leeYang_approximants`,
  in the door's exact form.
- `rh_of_toeplitz_kernels`: sequences of PSD Toeplitz kernels with `c_k · P_k(e^{iσ_k t}) → xiLine` locally uniformly ⟹
  `RiemannHypothesis`, by applying the sealed door. Only `hconv` is left; nothing here bears on it.
- Proof: my own, elementary (shift invariance of a Toeplitz form, `form_sh`; `B = z₀A`, `A = z₀ conj B` ⟹ `(1 − |z₀|²)A = 0`;
  `last_ne_zero`). The paper's proof goes through the GNS representation of `C[X, X⁻¹]/(P)` (Prop. 2.1); not followed.

**Against the sealed.** (a) `RH.ConnectLeeYang.zeros_on_circle` is the converse (`hLY ∧ hSI ⟹ ‖z‖ = 1`); Toeplitz kernel
polynomials are a new supplier of that class, next to the Lee–Yang/Ising ones (`siteProd`, `Ruelle.Brandt167.isingZ_diag_self_inversive`).
(b) `RH.ConnesVS.real_roots_of_ker` / `theorem_5_6` are the same mechanism on the line: there `D′ = D − |Dξ⟩⟨η|` is selfadjoint
for the form, so its spectrum is real; here the shift is an isometry for the form, so the roots are unimodular. Circle ↔ line,
isometry ↔ selfadjoint; the paper's Thm 3.1 passes from one to the other (`ξ̂_n(s) = P(e^{−isα}) χ̂₀(s)`).
(c) `rankin_closure` (vendored as `norm_le_of_norm_sum_pow_le`) is the other side of Carathéodory–Fejér (power sums of the symbol
bounded ⟹ `|α| ≤ M`); this file is the kernel side; they do not imply each other as stated.

**Against your Toeplitz work in the intake.** None of it was Lean: `weil_levinson` (H97, receipt `2026-11-04_weil_levinson`:
Weil's form on lag-δ B-spline translates is the real symmetric Toeplitz `T(i − j)`, Levinson–Durbin, `E_k`), `h88_os` (Toeplitz
block), `door_widen` R2 (Krein/Levinson; "no Levinson / accelerant / Schur parameter anywhere" is still true: this file is the
finite Carathéodory–Fejér corollary only), `door_cascade` #17 (the Castelnuovo–Severi Gram is Toeplitz), `total_positivity`
(Toeplitz/Jensen hierarchy). Reading, not computed: `ground_state_roots_on_circle` applies to every section `T_N` of the
`weil_levinson` matrix, for ζ and for the ×1.01 / {2, 3} controls alike, since it needs only a simple lowest eigenvalue, not
positivity. So "zeros on the circle" holds on both sides of the C1 crossing (k* = 15 at δ = 0.05) and cannot be H97's canary;
what separates ζ from the controls stays the sign of `E_k`. A check on the receipt's data (lowest eigenvector of `T_N`, roots
of its polynomial) would need its own proposal block and receipt; not run.

## 2. `Prop41.lean` — Prop. 4.1: the matrix of the form of a kernel on `[0, L]` is the sealed `SpecialQ`

Starts from the full-line convolution `convStar f g y = ∫ conj f(x − y) g(x) dx` and `U_n` = indicator on `[0, L]`
(eqs. (5)–(7)); proves the reductions to interval integrals, eqs. (8) `qPt_off` and (9) `qPt_diag`, the Dirac case
`qPt_off_psi` / `qPt_diag_psi` with `ψ_y(x) = (1/π) sin(2πx(1 − y/L))` and the diagonal literally `deriv ψ`, the paper's δ₀
remark `qPt_zero`, and then the sealed `RH.ConnesVS.SpecialQ` (used verbatim) for: finite real Dirac combinations in `[0, L]`
(`specialQ_dirac`), any interval-integrable real density (`specialQ_density`, with differentiation under the integral,
`hasDerivAt_psiDensity`; continuous as a corollary), the pole density `2cosh(y/2)` (`specialQ_pole`), the prime comb
`−Σ_{1≤k≤⌊x⌋} Λ(k)k^{−1/2} δ_{log k}` at `L = log x` (`specialQ_primeComb`, indexed as `RH.Thesis.primeComb`), and pole + primes
(`specialQ_pole_primeComb`). No error found in (8), (9) or Prop. 4.1 (one unbalanced parenthesis in its proof, p. 7).

**Against the sealed.** `RH.ConnesVS.theorem_6_1` takes `SpecialQ q a b` as a hypothesis and nothing in the DAG proved it for
any kernel; it now holds, in intake, for the Weil kernel's prime and pole shapes at every level `x > 1`. What `theorem_6_1`
still needs is unchanged: H1 (lower bound), H2 (spectral gap on `ξ^⊥`), H3 (even trial vectors), and the archimedean part,
a log-singular distribution that is neither a Dirac combination nor an L¹ density (not covered).
**Against the intake.** Confirms the reading of the 2026-10-31 NOTES §4 for the prime and pole parts (kernel `D̃(w − w′)`), but
only as kernel shapes: that these kernels give `weilForm` on even windows (shift `[0, L] → [−L/2, L/2]`, `2M₋M₊ = 2M₀²` on even
`g`) is not proved; NOTES §4's caveat stands (on odd `g` the translation-invariant pole term is `−2M₋²`, not what `weilForm`
computes). Contact, reading only: `level_three` Route 2 (exact `LDLᵀ` on a finite basis) could use these closed-form Fourier-basis
entries `(ψ(m) − ψ(n))/(m − n)` for the prime and pole blocks; the archimedean block is the part that needs the Lévy-energy closed
forms there.

## 3. `Gaps.lean` — the two items NOTES §3 (2026-10-31) listed as not formalized

- `hU_of_ne_zero`: `ξ ∈ ℓ²`, `ξ ≠ 0` ⟹ `ftl2 ξ z₁ ≠ 0` for some `Im z₁ > 0` (on `z = 2πm + iy`, `ftl2 ξ → ξ_m` as `y → 0⁺`,
  dominated convergence). `theorem_6_1'`: the sealed theorem with `hU` replaced by `ξ ≠ 0`.
- `ne_zero_of_H3`, `theorem_6_1''`: H3 alone forces `ξ ≠ 0` (with `ξ = 0` it gives a unit vector of ℓ²-norm `< ε`), so the sealed
  `theorem_6_1`'s `hU` is redundant outright: `theorem_6_1''` has strictly fewer hypotheses than the sealed statement.
- `ftOn01_eq_ftl2`: for `g ∈ L²(0, 1]` with real Fourier coefficients `ξ`, `∫₀¹ g(t)e^{−izt} dt = ftl2 ξ z` for `z ∉ 2πℤ`
  (via `hasSum_fourier_series_L2` on `AddCircle 1`). `theorem_6_1_L2`: Theorem 6.1 for `ftOn01 g` — no ℓ² hypothesis, no
  nonvanishing hypothesis, compared with the sealed `theorem_6_1_of_approx`, which needs both `hU` and `hL`.

**Found in the sealed definitions.** `RH.ConnesVS.hk (2πm) k = 0` for every `k` (the `k = m` term is `0/0`, which Lean evaluates to
`0`), so `ftl2 ξ (2πm) = 0` for every `ξ`, while the paper's `ξ̂(2πm) = ξ_m`. Checked with `lean_run_code` at the pin. The extra
zeros are real, so no sealed conclusion is wrong, but the docstring of `ftl2` in `Definitions/Def_RH_DoorsMisc_ConnesVSFull.lean`
("the Fourier transform on `[0,1]` of the `L²` function with coefficient sequence `ξ`") is false on `2πℤ`. Frozen file; not edited.
**Also against the intake.** The 2026-10-31 NOTES §2 step 6 records a typo "ε/δ for √(ε/δ)" in the proof of Thm 6.1; the PDF (p. 13)
has `‖β‖² ≤ ε/δ` and then `√(ε/δ)`, correctly; the "typo" came from the HTML rendering.

## What none of this does
Nothing here touches `RH.Stitch.TransferStep.widen_core`: the paper assumes the form is bounded below and never uses or yields
positivity. The open inputs on the Connes–van Suijlekom route remain H1–H3 for the actual Weil form (simplicity and evenness of
its ground state; Connes's list), the archimedean `SpecialQ`, and the convergence of the ground-state transforms to Ξ
(Connes–Consani–Moscovici). On the Toeplitz route the open input is `hconv` of `rh_of_toeplitz_kernels`.
