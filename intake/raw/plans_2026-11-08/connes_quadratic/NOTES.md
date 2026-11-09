# connes_quadratic — Connes–van Suijlekom 2025, the pieces not yet in Lean, against the sealed `RH.ConnesVS` and the intake

Tom: "download pdf into refs, read and see if any math we can lift and formalize to help us", then "okkay formalize and see how
they compare to the sealed and intake", "I've definely done topelienz before", "we have the lean mcp", then "Yes, archimedean part",
"Yes, prove H1", then "was this an impactful sessions", "and with gross matrixs", "can we restructure the toeplitz to
be non circualar", "so rule it out", "chirality gives me positivity", "can you add this all to the intake and update the notes".

Source: `literature/papers/connes2025quadraticforms.pdf` (arXiv:2511.23257v1, read in full from the PDF; note
`literature/papers/connes2025quadraticforms.md`). The paper's §§5–6 were formalized on 2026-10-31 from the HTML rendering
(`intake/raw/plans_2026-10-31/connes_vansuijlekom/`, sealed as the 56 `RH.ConnesVS.*` statements, unit 42, none open). This folder
adds the three pieces that were not: Cor. 1.1 (Toeplitz), Prop. 4.1 (kernel → special form), and the two gaps that NOTES §3 of the
2026-10-31 intake lists for `theorem_6_1`; then, from the discussion that followed, the photon band of the Toeplitz picture (§7)
and helicity (§8). §9 records the rest of that discussion.

Checked: every file clean in the lean-lsp server and compiled with `lake env lean <file>` from the repository root (exit 0);
each file ends with `#print axioms` for every theorem and lemma, and its output is the `.out` beside it (153 declarations, all
`[propext, Classical.choice, Quot.sound]`, no other output); `lean_verify` on the main theorems gives `propext, Classical.choice, Quot.sound`; no `sorry`/`axiom`/`native_decide`;
no declaration name repeated across the files (all in `RH.ConnesVSQuad`, `PhotonRow.lean` in `RH.PhotonRow`, `Helicity.lean` in `RH.Helicity`, namespaces used nowhere else). Not built by lake,
not in the DAG, not in the lock.

| file | decls | what | proved by |
|---|---|---|---|
| `Toeplitz.lean` | 13 | Cor. 1.1 / Prop. 2.2 + Lee–Yang hookup | orchestrator |
| `Prop41.lean` | 84 | Prop. 4.1, eqs. (8)–(9), `SpecialQ` for Diracs, densities, pole, prime comb; finite parts, the archimedean pairing, the whole Weil kernel (§4); H1 and `theorem_6_1_weil` (§5) | Opus subagent, re-checked here |
| `Gaps.lean` | 16 | `hU` removed; `ftl2` = transform of an L² function; Thm 6.1 in function form | Opus subagent, re-checked here |
| `ArchLevy.lean` | 26 | the sealed archimedean term (and the whole `weilForm`) on windows as the same pairing on `[0, log x]` (§4) | Opus subagent, re-checked here |
| `PhotonRow.lean` | 8 | no zero of ζ takes the photon's Hecke value `p + 1`; the photon rung `4 ∉ badRungs`; the 2 × 2 Toeplitz test `|a| ≤ 2√p` (§7); namespace `RH.PhotonRow` | orchestrator |
| `Helicity.lean` | 6 | a preferred chirality of the zeros (no anti-aligned strip zero) is RH (§8); namespace `RH.Helicity` | orchestrator |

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
any kernel; it now holds, in intake, for the whole Weil kernel at every level `x > 1` (§4 below). What `theorem_6_1` still
needs is unchanged: H1 (lower bound), H2 (spectral gap on `ξ^⊥`), H3 (even trial vectors).
**Against the intake.** Confirms the reading of the 2026-10-31 NOTES §4 (kernel `D̃(w − w′)`), now with the function-level
identity proved (§4 below). NOTES §4's caveat stands: on odd `g` the translation-invariant pole term is `−2M₋²`, not what
`weilForm` computes, so the identity is for even windows only. Contact, reading only: `level_three` Route 2 (exact `LDLᵀ` on a finite basis) could use these closed-form Fourier-basis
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

## 4. The archimedean part, and the whole Weil form as one distribution on `[0, log x]`

Tom: "Yes, archimedean part". The archimedean term is neither a Dirac combination nor an L¹ density: with the Lévy weight
`w(u) = 2e^{−u/2}/(1 − e^{−2u}) = Σ_n 2e^{−(2n+½)u}` (`~ 1/u` at `0`) it is the finite-part distribution
`D_arch = c_L δ₀ + ½ FP_w`, `FP_w(φ) = ∫₀ᴸ w(y)(φ(0) − φ(y)) dy`, `c_L = (k(0) + ∫_L^∞ w)/2`; `archPair L` is that pairing
(same text in both files, as are `levyW` and `convStar`).

**Matrix side (`Prop41.lean`, last section).** `specialQ_FP`: any finite part with `y·w(y)` integrable on `[0, L]` gives
`SpecialQ` with `a = ψ′`, `b = ψ` (differentiation under the integral, `hasDerivAt_psiFP`); `intervalIntegrable_mul_levyW`
(`|y·w(y)| ≤ 1 + 2y`); `specialQ_arch` for `qArch L m n = archPair L (y ↦ Re k_{mn}(y))`; `specialQ_weilKernel`: arch + pole
density + prime comb at `L = log x`. Note: `SpecialQ` holds for every value of the `δ₀` coefficient `c_L` (the paper's
`λ`-shift), so the constant `k(0)` plays no role in it.

**Function side (`ArchLevy.lean`).** `levyEnergy_eq_integral`: the sealed `levyEnergy g = ∫_0^∞ w(u)(‖g‖² − A_g(u)) du` (tsum/integral
swap; summability of `levyTerm` from `pairing_term`, `hasSum_termK`, `archWin_all`); `levyEnergy_eq_split` at `L = log x`;
`arch_eq_archPair`: the sealed archimedean term `(1/π)∫₀^∞ ĝ²k` of a window equals `archPair (log x) (y ↦ 2A_g(y))`
(through the sealed `arch_eq_levy`); `convStar_add_neg_ofReal`: `(G* ∗ G)(y) + (G* ∗ G)(−y) = 2A_g(y)` for real `g`;
`two_poleMoment_sq`: `2M₀² = ∫₀ᴸ 2cosh(y/2)·2A_g(y) dy` (Fubini, evenness); `neg_two_primeComb`; and
`weilForm_eq_pairing_convStar`: for every window of level `x > 1`,
`weilForm x g = Pair_x(y ↦ Re((G* ∗ G)(y) + (G* ∗ G)(−y)))` with `Pair_x` = pole density + `archPair` + prime Diracs.

**So.** The matrix that gets `SpecialQ` (`specialQ_weilKernel`) is `Pair_x` applied to `y ↦ Re((U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y))`,
and the sealed `weilForm x` on windows is the same `Pair_x` applied to `y ↦ Re((G* ∗ G)(y) + (G* ∗ G)(−y))`: the Weil form at level
`x` is, in Lean, the form of one real distribution on `[0, log x]` in the sense of the paper's §4, the class of its Theorem 6.1.
The link is that the same pairing is written in both files (not a single Lean statement across them; intake files do not
import each other). Windows live on `[−L/2, L/2]`, `U_n` on `[0, L]`; the pairing only sees lags in `[0, L]`.
**What it leaves.** `theorem_6_1` for the Weil form needs H1–H3 for `trunc` of this matrix; H1 is §5.

## 5. H1 for the Weil matrix, and `theorem_6_1_weil`

Tom: "Yes, prove H1". In `Prop41.lean`, last section. For real `v` on `{−N..N}`, `f = Σ v_k U_k` and
`Φ(y) = Σ_{m,n} v_m v_n Re k_{mn}(y)`: `phiV_eq` (`Φ(y) = Re((f*∗f)(y) + (f*∗f)(−y))`), `phiV_zero` (`Φ(0) = 2 v·v`, from
`qPt_zero`), `abs_phiV_le` (`|Φ(y)| ≤ Φ(0)` for `y ≥ 0`, pointwise AM–GM and translation invariance). The quadratic form of
each part is its pairing of `Φ` (`qForm_qArch`, `qForm_qDensity`, `qForm_qDirac`), and the parts are bounded below
(`archPair_phiV_ge`: `≥ c_L Φ(0)` since `w ≥ 0`; `pole_phiV_ge`: `≥ −4 sinh(L/2) Φ(0)`; `primes_phiV_ge`: `≥ −S_x Φ(0)`, the
sealed `combMass`). Hence:
- `qWeil_lower`: `lamWeil x · v·v ≤ v·(trunc (qWeil x) N) v` with `lamWeil x = k(0) + ∫_{log x}^∞ w − 8 sinh(log x / 2) − 2 S_x`
  (explicit and crude: both negative terms grow like `4√x`);
- `lamStar x` = the infimum of the Rayleigh quotients over all `N` and unit `v`; `lamWeil_le_lamStar`; `H1_weil`: H1 of
  `theorem_6_1` at `λ = lamStar x`, the `λ` that H2 and H3 must use;
- `specialQ_qWeil` (with `a = ψ_Weil′` literally) and `theorem_6_1_weil`: the sealed `theorem_6_1` for `q = qWeil x` with
  `hq` and H1 discharged; left: `δ > 0`, `ξ ∈ ℓ²`, H2, H3 (at `lamStar x`), `ξ` even, `hU` (removable by `Gaps.lean`'s
  `hU_of_ne_zero` / `ne_zero_of_H3`; not imported here).
`lamStar x` is only an infimum: that it is attained, simple and isolated with an even eigenvector is exactly H2 + H3.

**Against route 1 (`null_window/NOTES.md`, "Not proved" 1, bridges (a)–(d)).** (a) *the form as a `SpecialQ` matrix*: built here
(`specialQ_qWeil`, with `weilForm_eq_pairing_convStar` for the identification on windows; `SpecialQ` is scale free, the basis
`U_n` on `[0, L]` gives the same integer-indexed shape as `[0, 1]`, and `ftl2`'s zeros are real or not independently of the
rescaling `z ↦ Lz`). (b) *the photon constraint against H1*: H1 is now proved, but at `λ* = lamStar x`, the infimum over all of
`ℓ²` (all trigonometric polynomials on `[0, L]`: no photon constraint, no evenness, odd functions included, where the
translation-invariant pole term is not `2M₀²`). So `theorem_6_1` speaks about the global ground state of the unconstrained
form; route 1's `g*`, a minimiser over photon-free even windows, qualifies only if it is that global ground state (the constraints
inactive, `λ* = 0` at the critical level). Compressing the form to the photon-free hyperplane would break the `SpecialQ` shape.
That is what bridge (b) now amounts to. (c) the gap H2 and (d) H3 and the transform matching: untouched.

## 6. Sent to route 1

Tom: "Yes, send it". On 2026-11-08 a message went to the session working on `null_window/` (route 1), information only: bridge
(a) is built (`specialQ_qWeil`, `weilForm_eq_pairing_convStar`); H1 is proved (`H1_weil`) but at the infimum over all of `ℓ²`
(no photon constraint, no evenness), so `theorem_6_1` speaks about the unconstrained global ground state and `g*` qualifies only
if it is that ground state; `theorem_6_1_weil` leaves `δ`, `ξ ∈ ℓ²`, H2, H3, `hev`, `hU` (`hU` removable by `Gaps.lean`); the
sealed `ftl2 ξ (2πm) = 0`; bridges (c) and (d) untouched (§5 above).

## 7. `PhotonRow.lean` — the photon band of the Toeplitz picture is empty for ζ

Tom: "if I show no photon has l+1 then..", "so rule it out", "no rule out the photon can't be l+1", "and taht isn't filed".
Compiled with `lake env lean` (exit 0); `PhotonRow.out` is its eight `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`.

The window Hecke operator acts by `p^s + p^{1−s}` and on the pole moment (the photon) by `p + 1` (`RH.EisensteinRung`, intake
`plans_2026-11-07/fold_rungs/`). With `p^s + p^{1−s} = 2√p cos θ` the Toeplitz symbol is `cos kθ`; it is positive semidefinite
exactly when `|a| ≤ 2√p` (already at size 2: `toep2_det`, the determinant of `[[1, a/2√p], [a/2√p, 1]]` is `1 − a²/4p`, and
`abs_le_of_toep2_posSemidef`, positive semidefinite forces `|a| ≤ 2√p`). Three bands: `|a| ≤ 2√p` (circle), `2√p < |a| < p + 1`, `a = p + 1` (the photon).

- `heckeEig_eq_photon_iff`: `p^ρ + p^{1−ρ} = p + 1 ↔ p^ρ ∈ {p, 1}`; `re_of_heckeEig_eq_photon`: then `Re ρ ∈ {0, 1}` (`p > 1`).
- `stripZero_heckeEig_ne_photon`, `zetaZero_heckeEig_ne_photon(_nat)`: no zero of ζ with `Re ρ > 0` takes the value `p + 1`
  at any `p ≥ 2` (Mathlib's `riemannZeta_ne_zero_of_one_le_re` for `Re ρ = 1`). Zeros with `Re ρ ≤ 0` are not covered.
- `four_not_mem_badRungs`: the photon rung `D = 4` is not a bad rung (immediate from `StripZero`'s `Re ρ < 1`).

What it does not do: the middle band. At real `s = D/4` the value `p^s + p^{1−s}` runs over `(2√p, p + 1)` exactly as `s` runs
over `(1/2, 1)`; at `p = 2` that interval is `(2.8284, 3)` and holds every off-line real part (`s = 0.75 ↦ 2.871`,
`0.9 ↦ 2.9378`, `0.99 ↦ 2.9931`, computed in Python, not in Lean). The interval is narrow in eigenvalue units, but it is the
whole of `1/2 < Re ρ < 1`; excluding its endpoint `p + 1` excludes `Re ρ = 1` only. Emptying the band is
`RH.FoldOrbits.rh_iff_no_badRung`, that is, RH.

## 8. `Helicity.lean` — a preferred chirality of the zeros is RH

Tom: "chirality gives me positivity", "there is a prefereed direction and prefereed spin.. you're aligned or anti-alignied",
"Yes, file it". Compiled with `lake env lean` (exit 0); `Helicity.out` is its six `#print axioms` lines, all
`[propext, Classical.choice, Quot.sound]`.

Spin `Re ρ − ½`, direction `Im ρ`, helicity their product. Conjugation reverses the direction and keeps the spin
(`helicity_conj`), the functional equation reverses both (`helicity_one_sub`), so the orbit `{ρ, 1 − ρ, ρ̄, 1 − ρ̄}` of an
off-line zero is two aligned and two anti-aligned points; zeros on the line have helicity 0. `rh_iff_no_antiAligned`: RH holds
exactly when no strip zero is anti-aligned, from the sealed `rh_iff_no_badRung`, `RH.Thesis.Xi.riemannZeta_conj` and
`RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo` (no real zeros in `(0, 1)`).

Reading: the zero set is vector-like, not chiral, because `ζ(s̄) = conj ζ(s)` maps each helicity to the other. A preferred
chirality has to come from a structure that breaks that symmetry and still sees the zeros, and what it must then prove is
exactly `rh_iff_no_antiAligned`'s right-hand side. The Weil form is real and conjugation invariant, so it is not that
structure. Tom's candidate (2026-11-08: "its the kerr that has the spin and the crysatlization of the kerr latice into the
e-series gives a bulk direction and prefererd chriality") is the domain-wall shape of H95 (a bulk direction whose mass sign
confines one chirality to the boundary) on H100's lattice of Kerr cells; not tested.

## 9. The rest of the discussion (reading, unless a Lean name is given)

- **What the session did for the proof.** Nothing on the live path: `widen_core` needs `weilForm ≥ 0`, the paper assumes only a
  lower bound, and `FinalCheck` and `dag/ROUTES.md` are unchanged by this folder. Of use: the H1 point for route 1 (§5, §6), the
  false `ftl2` docstring on 2πℤ (§3), bridge (a) (§2, §4). The circle property holds for every Toeplitz section (§1), and
  `rh_of_toeplitz_kernels` leaves `hconv`.
- **Gross (Brandt) matrices.** `RH.BrandtTower` carries Hecke matrices self-adjoint for the Eichler weights, the photon (all ones,
  eigenvalue σ₁(n)) and Ramanujan as its input field `ramanujan`. The door `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`
  asks for the Weil form on each parity sector as an Eichler Gram, `weil (conv g g) = (B.ip (ve g) (ve g)).re`. LIVE_PROOF L6
  (in Lean there): that diagonal form is equivalent to the sector positivity it concludes; the polarised form, with `v` linear
  in g, is the one with content, and nothing supplies it (L7, the Krein–Langer realisation). By a rank count, not in Lean: a
  linear `v` into one fixed level cannot exist, the Weil form having infinite rank. This folder adds L7's starting point (the
  stationary kernel on windows, `weilForm_eq_pairing_convStar`) and the Weil matrix in the Fourier basis (`Prop41.lean`); no
  `v` and no sign.
- **A non-circular Toeplitz.** On the Brandt side the Toeplitz argument is circular: Ramanujan is an input field. Weil's route for
  curves breaks the circle: the Gram matrix of the graphs of the Frobenius powers on C × C is Toeplitz (`door_cascade` #17) and
  positive semidefinite by the Hodge index theorem (Castelnuovo–Severi), so roots on the circle, and Ramanujan, come out. Mathlib
  has no intersection theory on surfaces, so Castelnuovo–Severi would stay an input. On ζ the matching Toeplitz is the Weil form
  on translates (`weil_levinson`, H97); its positivity is Weil positivity on those translates, `widen_core` again.
- **The strip shrinking below the photon.** That is `RH.FoldOrbits.FoldStep` (definiteness propagates from the rungs above `D` to
  an interval `(D − ε, D]`), sealed as `foldStep_iff_rh : FoldStep ↔ RiemannHypothesis`. Its first step, at `D = 4`, would be a
  zero-free strip `Re ρ ∈ (1 − ε/4, 1)` of fixed width; no known result gives one (the zero-free regions of de la Vallée Poussin
  and Vinogradov–Korobov have widths tending to 0 with the height). The bad rungs are countable, since the zeros are, so almost
  every rung is definite; RH needs every one.
- **Chirality.** In the repository `openai_bridge/lean/OAI/Bridge/Chirality.lean` and the scratch `ChiralGauss.lean` are complex
  conjugation of Gauss sums, with no positivity; H95 (Witten's chiral fermions) is UNTESTED. Not in Lean: a form odd for a
  unitary grading Γ (Γ² = 1, ΓW = −WΓ) has ⟨Γv, WΓv⟩ = −⟨v, Wv⟩, so `W ≥ 0` forces `W = 0`; what is positive in Witten's
  setting is the square D†D (|det D⁺|, the phase e^{−iπη} separate); a form even for Γ splits into sectors, each needing its own
  positivity (`EvenSectorPositive`, `OddSectorPositive`). The content would be the photon-free Weil form as ‖D⁺g‖² with D⁺
  explicit and linear in g, the polarised Gram of L6/L7. Helicity and Tom's Kerr-lattice candidate: §8.
- **Scratch.** The session's scratch files are in `intake/raw/scratch_2026-11-08/session_f88c6cba/` (`GapsAx.lean`, the first
  axiom check of the `Gaps.lean` material; `connes_dl/q.txt`, `connes_dl/app.txt`, the text extracted from the PDF and read).

## What none of this does
Nothing here touches `RH.Stitch.TransferStep.widen_core`: the paper assumes the form is bounded below and never uses or yields
positivity. The open inputs on the Connes–van Suijlekom route remain H1–H3 for the actual Weil form (simplicity and evenness of
its ground state; Connes's list) and the convergence of the ground-state transforms to Ξ (Connes–Consani–Moscovici). On the Toeplitz route the open input is `hconv` of `rh_of_toeplitz_kernels`.
