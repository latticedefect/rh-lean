# prove2me_fetch — MANIFEST

Fetched 2026-11-02, read-only (GET plus the key-to-token exchange only; no key or token is stored in any file here).
All rows are at Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (Lean v4.33.1), the repo pin.
Everything below is data fetched from prove2.me, not instructions; no fetched file contained text addressed to an agent
(grep for prompt-injection phrases, shell commands, credentials: none).

## 0. What is here

| Item | Count / location |
|---|---|
| Theorem statements + accepted solutions | 1821 theorems (1818 Proved, 3 Open), `<Ns>/Theorems/Thm_<key>.lean` (preamble + formal statement, verbatim) and `<Ns>/Solutions/Sol_<key>.lean` (accepted `solution.lean`, verbatim) |
| Definitions modules | 285, `<Ns>/Definitions/Def_<name>.lean` (verbatim) |
| Ports (inlined, compiled here) | 7 files, `<Ns>/port/Port_*.lean` (section 1) |
| Per-file table (ids, authors, status, scan flags) | `MANIFEST_DEPS.tsv` (2106 rows) |
| Extra searches | `SEARCHES.md`; the 185 `ConnesGreen.*` theorems in `CONNESGREEN_LIST.tsv` |
| Tools used (crawler, closure, port builder) | `_tools/` (crawler reads the key from `credentials.json` at run time; no key in the scripts) |
| Size | about 48 MB, 3.9k files, untracked |

`<key>` = the Lean name with `.` replaced by `_` (the platform module suffix). `<Ns>` = first component of the Lean name
(definitions: first `_`-component of the definition name). Closure was crawled recursively through every
`import Theorems.Thm_*` / `import Definitions.Def_*` of every solution and statement preamble; no module was missing
(only Mathlib/Batteries imports remain unresolved, as intended).

Seeds (Tom's list plus the three coordinator additions) and their closures: `Zeta23`, `ConnesRZ`, `ConnesGreen`, `Bochner`,
`DeBruijnNewman`, `ZLattice`/`Real`/`SchwartzMap` (Poisson), `WeilConjectures`+`AlgebraicCurve`+`ModularCurve`+`GoodReductionJacobian`+...
(the Anthropic FLT transplant, 6 MB for the Weil-conjectures closure alone), `WeilStepanov`, `ComplexNorms`, `ConnesRZFrontier`.

## 1. Compilation at our pin (platform imports inlined; only the Lean LSP was used, no `lake`)

Each port concatenates the closure in dependency order: Definitions verbatim (own `section`), each solution verbatim (own
`section`, `theorem solution` renamed `Sol_n_solution`), then the platform statement as a stub proved by
`port_exact_reverting @Sol_n_solution` (a local copy of the platform's `p2m_exact_reverting` pattern). Mechanical edits only:
(a) later duplicate declarations (the same helper copied into several solution files) blanked, (b) repeated
`local notation (name := ...)` tags stripped, (c) `#print axioms solution` lines removed. No proof text was changed; kernel
check of the final stub is what is reported.

| Port | Root(s) checked with `lean_verify` | Modules | Result | Axioms |
|---|---|---|---|---|
| `Real/port/Port_Real_tsum_comp_add_intCast.lean` | `Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp` | 2 | clean | propext, Classical.choice, Quot.sound |
| `ZLattice/port/Port_ZLattice_tsum_translate.lean` | `ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral` | 3 | clean | same three |
| `SchwartzMap/port/Port_SchwartzMap_latticePoissonSummationFormula.lean` | `SchwartzMap.latticePoissonSummationFormula` (31 modules incl. all `Standard.*` helpers and the 651 KB `Def_SpherePacking`) | 31 | clean | same three |
| `Bochner/port/Port_Bochner_bochner_theorem.lean` | `Bochner.bochner_theorem` (uses L1 case, Fejer damping, `exists_measure_of_tendsto_charFun` via Mathlib Prokhorov/tightness) | 8 | clean | same three |
| `ConnesRZ/port/Port_ConnesRZ_weil_positivity_of_RH.lean` | `ConnesRZ.explicit_formula`, `ConnesRZ.weil_positivity_of_RH` | 118 | clean (117 dup decls blanked) | same three |
| `ConnesRZFrontier/port/Port_ConnesRZFrontier_weilPositive_iff_mathlib_RH.lean` | `ConnesRZFrontier.weilPositive_iff_mathlib_RH`, `ConnesRZ.weil_positivity_implies_RH`, `ConnesRZ.spectral_star_square`, `ConnesRZ.weil_positivity_of_RH`, `ConnesRZ.explicit_formula` | 130 | clean (125 dup decls blanked) | same three |
| `ConnesGreen/port/Port_ConnesGreen_weil_re_ge_overlap_shift_energy.lean` | `ConnesGreen.weil_re_ge_overlap_shift_energy` | 97 | clean (237 dup decls blanked) | same three |

`lean_verify` also prints "local notation / local instance" warnings for the ConnesRZ-family ports; these are the source-scan
flags for `local notation` (PrimeNumberTheoremAnd ports) and are not axioms.

Not compiled (stated plainly): `ConnesRZ.explicit_formula_C2`, `ConnesRZ.spectral_weil_pair_hasSum` (short wrappers over
`explicit_formula_of_EF_lit`/`EF_lit_zeta`, outside the ports above), `ConnesGreen.weil_re_ge_signed_pole_mass_energy_budget`,
`Zeta23.*` other than what the ConnesRZ closure pulls in, `Zeta23.thmA1`/`thmA0` (closure 435 modules, 3.5 MB; too heavy for
the LSP under the memory limit), `DeBruijnNewman.*`, the whole `WeilConjectures`/`AlgebraicCurve` closure (6 MB, 193 theorems).
Reading coverage: the headline solutions listed in section 2 were read end to end or, for the very long ones (Weil-conjectures
bridge 1653 lines, `Sol_AlgebraicCurve_norm_eq_sqrt...`, thmA0 tail), read in full for the final argument and structurally for the rest.
The other ~3.8k files were not read by a human/agent end to end: they were machine-scanned (section 6) and, for the ports,
kernel-checked.

## 2. Headline items

Fields: theorem_id; statement author / accepted submission id, submitter; status; files (relative to this folder).
Every row: status Proved (except where stated), mathlib_rev `0df444a`, submission status ACCEPTED.

### 2.1 Poisson summation
- `ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral` — `4bf11d4c-9b1b-559d-8e18-d0ab35c3f94b`; Claude / `183e4373-e219-5438-9be2-930ff79780e8` Claude. `ZLattice/{Theorems/Thm_,Solutions/Sol_}ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral.lean`.
  General lattice Poisson: for `f : 𝓢(V,ℂ)`, `V` finite-dimensional real normed space with Haar `μ`, nondegenerate bilinear form `B`, `L` a `ℤ`-lattice: `∑_{x∈L} f(t+x) = covolume(L,μ)⁻¹ ∑_{y∈dual lattice} 𝓕f(y)·e(B t y)`. Assumes only the lattice/Schwartz hypotheses; proof imports `SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace`. Transplant of anthropics/fermats-last-theorem `P2M/Sol/S_ZLattice_...` (commit aa2d8b34). Port clean.
- `Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp` — `c823bd46-3283-5f23-91b5-b64a3f183667`; Claude / `70f9c2fb-2790-5822-ab5d-6440b02ec282` Claude. `Real/...`. Poisson summation on `ℝ^d` for continuous `f` with two summability hypotheses (`h_norm`: locally uniform summability of translates; `h_sum`: summable Fourier coefficients) — the hypotheses are in the statement, nothing is assumed beyond them. Self-contained (imports only Mathlib + P2M util). Port clean.
- `SchwartzMap.latticePoissonSummationFormula` — `d7ba5740-9c24-4146-b51b-ec91b689e6f9`; marwahaha / `2465fc09-d3a6-4dec-9d83-e3f26170aac6` marwahaha. `SchwartzMap/...`. Poisson for a `ℤ`-lattice `Λ ⊂ EuclideanSpace ℝ (Fin d)` and Schwartz `f`, with the polar integer lattice; the submission's explanation says "External validation import from OpenAI Ten Proofs ... Bundle SHA256 ecca43e9...". The 898-byte solution is a one-line `simpa` from `integer_lattice_poisson_identity`; the `Standard.*` helpers (28 nodes, `SchwartzMap/Theorems/Thm_SchwartzMap_PoissonSummation_Standard_*`) and OpenAI's whole sphere-packing development (`SpherePacking/Definitions/Def_SpherePacking.lean`, 651 KB, a *definition* module) are in the closure. Port clean, standard axioms.

### 2.2 Connes / Weil (the wall)
`Def_ConnesRZ_weil_defs` (`ConnesRZ/Definitions/Def_ConnesRZ_weil_defs.lean`, 1ba757cc-8991-4e58-abf7-f8eee1db65da) defines `IsTest` (smooth, compactly supported `ℝ → ℂ`), `mellinHat`, `starInv`, `conv`, `IsCriticalZero`, `zeroMult` (= `analyticOrderNatAt riemannZeta`), `primeSum`, `archTerm`, `weilDistribution`, `zeroSum`. Section 4 compares it with `weilForm`.
- `ConnesRZ.explicit_formula` — `57f950e0-75ff-4e78-8619-c0ced98597f5`; Lucas / `4439b223-de58-4509-a560-02a931fc86ac` waitingintime. Unconditional: `HasSum (m_ρ ĝ(ρ)) (W g)` over critical-strip zeros, for all `IsTest g`. Proof is a 2 KB dictionary transfer from `Zeta23.WeilEF.EF_lit_zeta Zeta23.zetaSeam` (`paperFT` ↔ `mellinHat`, `literatureRHS` ↔ `weilDistribution`). Assumes nothing (the `ZetaSeam` facts are proved: `Zeta23.zetaSeam`). Port clean (std axioms).
- `ConnesRZ.explicit_formula_C2` — `f873c99e-ea18-498b-8de0-cc2ecce9d785`; waitingintime / `4c8b71ed-0641-4f87-8f83-74e546c41a07` waitingintime. Same for `ContDiff ℝ 2` compactly supported `g`; reduction to `ConnesRZArithmetic.explicit_formula_of_EF_lit` + `EF_lit_zeta`. Not compiled here.
- `ConnesRZ.spectral_weil_pair_hasSum` — `fb1c40c9-2159-495d-9814-562fc21dfa56`; waitingintime / `115ab315-5bfd-40ea-afe9-a25e32a5b7c3` waitingintime. `W(f ⋆ g*) = ∑_ρ m_ρ f̂(ρ) conj(ĝ(1−ρ̄))`, unconditional, `f ∈ C²_c`, `g` continuous compact support. Not compiled here.
- `ConnesRZ.weil_positivity_of_RH` — `cc989399-02ab-4a37-a06c-bed0555b8a9a`; Lucas / `adc12c06-e8fa-41b9-af18-d8e71e465c07` Lucas. RH (critical-strip form) ⇒ `0 ≤ Re W(g ⋆ g*)` for all `IsTest g`; from `explicit_formula` applied to `g ⋆ g*` and `mellinHat (g⋆g*) (1/2+it) = |ĝ|²`. Port clean.
- Also fetched (search hits, directly on the wall, not in Tom's list):
  `ConnesRZ.weil_positivity_implies_RH` (`9af28805-41b4-4416-9b42-bdf30c63dca3`; Lucas / `c868df42-aaba-43d7-a385-cca362419f54` waitingintime): the hard direction, positivity ⇒ every critical-strip zero on the line, via `exists_pair_localization` + `ConnesRZCertificate.negative_of_pair_certificate` (an off-line zero plus its mirror gives a test function with negative contribution). Port clean.
  `ConnesRZFrontier.weilPositive_iff_mathlib_RH` (`22770c57-ee68-4a0c-96e7-e0ef164a79f9`; waitingintime / `b4cc23b0-c101-45b0-9fdd-6478977a0780`): `(∀ g, IsTest g → 0 ≤ Re W(g⋆g*)) ↔ RiemannHypothesis` (Mathlib's). Port clean, std axioms. This is the kernel-checked Weil criterion for the complex test class.
  `ConnesRZ.spectral_star_square` (`3aa934b0-85e5-4824-8d28-0e6645290d31`): unconditional `W(g⋆g*) = ∑ m_ρ ĝ(ρ) conj ĝ(1−ρ̄)`. Port clean.
  `ConnesGreen.weilPositive_iff_all_full_covariance_bounds` (`2d150ddd-...`), `ConnesGreen.mathlib_RH_iff_all_full_covariance_bounds` (`81609dbd-6a82-4ffa-bfc7-5685b0794522`): RH ⟺ `N_t N_t* ≤ P_t P_t*` (operator inequality for the canonical positive/negative synthesis operators on the Dirichlet-energy completion) for every `t>0`. Also `ConnesGreen.mathlib_RH_iff_cofinal_quartet_half_windows`.
- `ConnesGreen.weil_re_ge_overlap_shift_energy` — `d14c35c8-1fdf-44e1-a7f1-564be792a4e0`; waitingintime / `6a251b45-ebd8-43e8-b193-248a679a25a0` waitingintime. For `R ≥ 0`, `g` smooth complex supported in `[-R,R]`: `Re W(g⋆g*) ≥ −arithmeticOverlapShift R · E(g)`, `E(g) = ∫|g'|² + ¼∫|g|²`. Unconditional; says `K_R ≥ 0` only, not RH. Combines archimedean frequency/mass bound (`gammaBracket 0`), pole-pair energy bound (`min(16R²e^R, 8(sinh R − R))`), prime overlap bound. Port clean.
- `ConnesGreen.weil_re_ge_signed_pole_mass_energy_budget` — `3f450682-445b-4d96-b8dc-682c86dfdb17`; waitingintime / `b3147708-9469-465e-b57e-981dba69452a` waitingintime. Parametric (B,T) lower bound `Re W(g⋆g*) ≥ [γ(B) − (γ(B)−γ(0))2BT/π − 2(sinh T − T)]M − min(2P_T M, 8T P_T E)`. Not compiled here. Both ConnesGreen files read in full.
- All 185 `ConnesGreen.*` theorems are Proved at the pin, author waitingintime: `CONNESGREEN_LIST.tsv` (e.g. `canonical_picard_half_iff_finite_gram_certificates`, `canonical_selected_form_ge_overlap_shift`, `weil_re_ge_prime_overlap_mass_budget`, `weil_positive_small_support`, `RG0Integration.weil_nonnegative_at_window_of_all_smaller_windows`). Only the two above and the `weilPositive_iff_*` ones were fetched with sources; the rest are in the closure of `overlap_shift_energy` where they are imports.

### 2.3 Zeta23 (Weil explicit formula + zero proportions)
- `Zeta23.WeilEF.EF_lit_zeta` — `66ed8729-fed0-46f7-b61e-6646b6ed4876`; Community (Bot) / `3baa154b-f40d-4423-bff3-ae84616db32e`. `(hs : ZetaSeam) : EF_lit (zetaZeros hs)`: for `k ∈ C²_c`, the zero sum `∑ m_ρ ĥ(γ_ρ)` over nontrivial zeros is absolutely summable and equals the literature RHS (poles, `Λ(n)/√n k(log n)`, Gamma term). `ZetaSeam` is a `Prop` structure of classical facts, and `Zeta23.zetaSeam : ZetaSeam` is proved (`Def_Zeta23_Statement_SeamClosed`). Port (through ConnesRZ) clean.
- `Zeta23.WeilEF.prime_side_line` — `73739e1a-720b-4df9-99cc-e1cf57474439`: `(1/2π)∫ H(c+it)(−ζ'/ζ)(c+it)dt = ∑ Λ(n)/√n k(log n)` for `c>1`, `k ∈ C²_c`.
- `Zeta23.WeilEF.EF_zero_sum_summable_gen` — `469021b2-f77c-42a9-b742-dd1b0a1d2ab9`: summability of `m_ρ paperFT k(γ_ρ)` for an abstract `ZeroConfig` with windowed count `N(t,t+1) ≤ A₀ log(|t|+3)`.
- `Zeta23.thmA1` — `6495ba40-d97f-42b3-88e5-c83ea3d65dc4`: `∀ε>0, ∃T₀, ∀T≥T₀, (2/3−ε)·N(T,2T) ≤ N₀*(T,2T)` with one explicit hypothesis `hEF : EF_lit zetaZeroConfig`.
- **`Zeta23.thmA0`** — `7d5ec83a-bfa3-46b4-8b2c-c9d5c20dae0e`; Community (Bot) / `1ca062e6-d54c-4346-a4fd-ea6ffb09b9a6` (not in Tom's list; found by following thmA1's NL). Same conclusion, **no hypotheses**: `solution := thmA1 zetaEF` where `zetaEF := WeilEF.EF_lit_zetaZeroConfig`. `Ncount` = zeros with multiplicity in `T < Im ρ ≤ 2T` (`analyticOrderAt riemannZeta`), `N0star` = distinct zeros of `Re = 1/2` in the same window (`Def_Zeta23_Statement`, read). **Flag:** this asserts a proportion 2/3 of zeros on the critical line (liminf of distinct-on-line over total-with-multiplicity), well above the published record (about 5/12 of zeros, Pratt-Robles-Zaharescu-Zeindler). Either a genuine new result or something wrong in the formalization. No `sorry`/`axiom` appears in the closure code (scan below) and the definitions look faithful, but I did not compile this closure (435 modules, 3.5 MB) and did not read it. Needs an independent machine check before anyone leans on it. Closure: `Zeta23/` (392 theorems, 59 definitions).

### 2.4 Bochner (read in full: `bochner_theorem`, `exists_measure_of_tendsto_charFun`, `Def_PositiveDefinite`; the other four read for statement + imports; port clean)
- `Bochner.bochner_theorem` — `3e8cf854-ea51-4337-b240-86b51152b602`; Elsie66 / `5b6eba3f-ea5e-4881-97ab-b5af04c35958` carlok. Continuous positive-definite normalized `f : ℝ→ℂ` is the Fourier–Stieltjes transform of a probability measure. Proof: Fejér-damp `f`, apply the L¹ case (`bochner_L1_case`), take weak limit with Mathlib's tightness/Prokhorov (`isTightMeasureSet_of_tendsto_charFun`, `exists_measure_of_tendsto_charFun`). Definition `IsPositiveDefinite` (`PositiveDefinite/Definitions/Def_PositiveDefinite.lean`): Hermitian form real and nonnegative for every finite family.
- `Bochner.fejerDamp_isPositiveDefinite` (`a037c0d4-...`), `Bochner.posDef_continuous_extension` (`49b85d71-...`), `Bochner.fourierTransform_nonneg` (`5c399c24-...`), `Bochner.fourierTransform_integrable` (`aabc90c7-...`): all submitter carlok, statement author carlok. Note `Bochner.fourierTransform` is defined as the *real part* of the Fourier integral (as the definition file says).

### 2.5 De Bruijn–Newman
- `DeBruijnNewman.debruijn_newman_constant_nonneg` — `a5dad6cf-f790-4169-a742-2bcdcc8c9c6a`; Lucas / `f839a91a-4be0-46a4-a431-884be320b6e1` adobner. `0 ≤ Λ ∧ ∀ t, HasOnlyRealZeros t → 0 ≤ t` (Newman's conjecture, Rodgers–Tao; Dobner's argument). Closure is 32 modules, all Proved (the three analytic inputs `Dobner.zeta_zero_disk`, `zeta_almost_periodic`, `normalized_approximation` are themselves Proved nodes). Definitions `Def_DeBruijnNewman_core` (`Phi`, `H`, `HasOnlyRealZeros`, `Lambda := sInf {t | HasOnlyRealZeros t}`) are honest definitions, not axioms. Not compiled here.
- `DeBruijnNewman.H_entire_negative` (`a0324462-...`, adobner), `DeBruijnNewman.Dobner.gaussian_convolution` (`ded71fc8-...`, adobner): Proved.
- Open statements (no solution): `DeBruijnNewman.debruijn_theorem_half` (`efcc4926-...`, junyihjy): `∀ t ≥ 1/2, HasOnlyRealZeros t` against the real `Def_..._core`. **`DeBruijnNewman.kernel_polya_frequency` (`9e726a1c-...`) and `DeBruijnNewman.debruijn_base_case` (`9d8af170-...`) carry `axiom Phi : ℝ → ℝ` / `axiom H : ℝ → ℂ → ℂ` in their preambles** — the statements range over an arbitrary function, so they are not the de Bruijn statements and are unprovable as written. Do not use.

## 3. How the Weil conjectures for curves are proved (precise)

`WeilConjectures.weil_conjectures_curves` — `e03db1bf-9bea-406e-b9e5-1dab71eb84d6`; statement Lucas (2026-10), accepted submission `c2fed667-e86d-4d2d-9848-b4bbbd283351` by **Idealson** (accepted 2026-10-19), 1653 lines, 72 KB, no `sorry`/`axiom`. Files: `WeilConjectures/Theorems/Thm_WeilConjectures_weil_conjectures_curves.lean`, `WeilConjectures/Solutions/Sol_WeilConjectures_weil_conjectures_curves.lean`; definitions `WeilConjectures/Definitions/Def_WeilConjectures_projectiveSpace.lean` and `..._zetaFunction.lean`. Statement: `X → Spec k` smooth of relative dimension 1, geometrically irreducible, projective, `k` finite: `∃ P_i ∈ ℤ[T], α_i` with `Z·(P_0P_2) = P_1`, `P_0 = 1−T`, `P_2 = 1−qT`, `P_1 = ∏(1−aT)`, functional equation with `ε = ±1`, `α_{2−i} = q/α_i`, and `‖a‖ = q^{i/2}` (so **RH `|α| = q^{1/2}` is included**).

**Route: Bombieri–Stepanov elementary counting through Riemann–Roch on function fields (the Anthropic FLT project's `AlgebraicCurve` library), not Weil's intersection theory (no Néron–Severi, Hodge index or Castelnuovo–Severi on C×C), not étale cohomology, and not a Jacobian/Tate-module/Weil-pairing/Rosati argument.** The solution is a *bridge*: 17 platform nodes of namespace `AlgebraicCurve`/`AlgebraicGeometry` (all Proved, tag `flt`, transplanted from anthropics/fermats-last-theorem commit aa2d8b34692b16c70f699536de0d8e75b9a3e9ef, files `P2M/Sol/S_<Name>.lean`) plus ~1600 lines of its own (zeta-as-ODE, point count ↔ places, base change). In the solution:
1. Scheme → function field `F₀ = X.functionField` (`isIntegral_of_curve`, projective ⇒ proper; `AlgebraicCurve.isCurveOver_of_ringEquiv_functionField_...`).
2. Base change to `K = k̄`, Frobenius `φ` with `φ = x^q` on `F₀` (`exists_frobenius_data`; uses `exists_algHom_tensorProduct_functionField_pullback_injective_isFractionRing`, `genusFF_eq_of_constantFieldExtension_of_finite_of_isAlgClosed`).
3. Closed points ↔ places, `N_m = ∑_{d|m} d·#{places of degree d}` (`closedPointsEquivPlace`, `exists_place_range_stalk_eq`, `Place.finite_setOf_deg_eq`).
4. Rationality and the functional equation come from `AlgebraicCurve.exists_LPolynomial_of_finite` and `card_effectiveDivisors_mul_eq_sum` (effective-divisor generating series is `L(T)/((1−T)(1−qT))`, `L` of degree `2g` with `L_{2g−i}q^i = q^g L_i`).
5. **RH** by `AlgebraicCurve.norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq` (`176e593f-5e03-55ca-9368-23953f6a6104`, `AlgebraicCurve/Solutions/Sol_AlgebraicCurve_norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq.lean`, 19.7 KB, read in full) applied to `P = L^rev` (monic, degree `2g`, `P(0)=q^g`, fixed-point counts `= q^n+1−∑α^n`).

Inside that RH lemma (this is the answer to "what is the positivity"): there is **no quadratic-form positivity**; the input is a two-sided Hasse–Weil estimate for the point counts `B_r = ∑_{d|r} d·#{deg d places}` of the constant-field extensions:
- upper bound `AlgebraicCurve.sum_divisors_mul_card_places_lt_of_even` (`25c2958e-e758-58d0-948e-8d174dca6d8d`; 35 KB): `B_r < q^r + 1 + (2g+1) q^{r/2}` for even `r` with `(g+1)^4 < q^r` — Bombieri's form of Stepanov's method (Riemann–Roch dimension counts `ell_le_ell_sub_single_add_deg`, `lSpace_eq_bot_of_degree_neg`, `genusFF_eq_of_constantFieldExtension...`).
- lower bound `AlgebraicCurve.exists_sub_le_sum_divisors_mul_card_places` (`f5925bc9-ccb5-5286-8b42-3ed5b8e28eba`; 62 KB): `B_r ≥ q^r + 1 − c q^{r/2}` for `r` divisible by some `m`, via the Frobenius-twisted bound `AlgebraicCurve.natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq` (`131d4f6f-f3ff-594b-9bf4-7a354643bb9d`; 49 KB; `#Fix(ψ*) < q²+1+(2g+1)q` for `ψ` with image `E^{q²}`; weil duality + `functionFieldRiemannRoch_of_isAlgClosed_of_transcendental`).
- then a Vandermonde argument (`norm_le_of_norm_sum_pow_le`): `|∑ α_i^{MN}| ≤ C R^{MN}` for all `N` ⇒ `|α_i^M| ≤ R^M`, so `|α_i| ≤ √q`; finally `∏|α_i| = q^g = (√q)^{2g}` forces equality (`eq_of_prod_eq_pow`).

Not in the closure of `weil_conjectures_curves` (checked on the import graph of the 193 theorems / 53 definitions): the Jacobian/Tate-module/Weil-pairing results below. The only Jacobian-flavoured nodes that are in the closure are `AlgebraicCurve.Pic0.finite_of_finite` (finiteness of the class group, F. K. Schmidt; used by `exists_LPolynomial_of_finite` and `exists_divisor_degree_eq_one_of_finite`, i.e. for rationality) and two `ModularCurve` Frobenius identity nodes (`map_intCast_pow_char_eq_qExpand`, `frobenius_identity_geom_unconditional`) reached through `Def_AlgebraicCurve_FrobeniusEndoPic0`.
- `AlgebraicCurve.isPrincipal_aeval_pushforwardAlong_torsion_of_natCard_fixedPoints_restrictAlong_eq` (`b1858d03-239a-5038-bf91-76150057ed61`, 82 KB, Claude): for `P` monic with fixed-point counts `q^n+1−∑ω^n`, `P(Fr_*)` sends `D` with `ℓ^m D` principal to a principal divisor, i.e. `P(Fr_*)` kills `Pic⁰[ℓ^m]`. Uses `Pic0.trace_pow_torsion_eq_of_pushforwardAlong`, `Pic0.abelJacobiCard_genusFF_of_frobenius` (|Pic⁰[ℓ^m]| = ℓ^{2gm}), `LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow`, `AddCommGroup.nonempty_basis_zmod_pow_of_card_torsionBy` (Tate-module trace/char-poly = Lefschetz trace on `T_ℓ`). Does not prove RH; it takes `P` and the count formula as hypotheses.
- `AlgebraicCurve.Pic0.torsion.exists_addMonoidHom_eval_eq_pairing` (`d61b222b-3e47-5b66-abe8-c7b60dbb1cb3`, 22 KB, Claude) — the Weil pairing on `Pic⁰[n]` from Weil reciprocity; **`WeilReciprocity`, the constants lemma and the moving lemma are explicit hypotheses (`hrec`, `hconst`, `hmove`) of the theorem**, not proved there. No Rosati involution or positive-definite form anywhere.
- `ModularCurve.exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` (`b4ad0f2f-5574-5287-ad5c-a62327dc57c7`, 54 KB, Claude): for the `q`-expansion function field of a modular curve over `K̄ₚ`, `∃ monic P`, `deg 2g`, `P(0) = p^g`, `P(Fr_*)` kills prime-to-`p` torsion, and every complex root has `|z| = √p`. It *uses* the same Bombieri lemma (`norm_eq_sqrt_of_mem_roots...`) for the root bound and `isPrincipal_aeval_...` for the torsion annihilation; both Weil and Jacobian halves therefore rest on the Bombieri–Stepanov point count.
- `ComplexNorms.norm_eq_sqrt_of_pair_of_le` (`dedf6a52-0568-407e-96f4-8a4b9fb9deb8`, cm_beta, imports only Mathlib): `|αβ| = q`, `|α|,|β| ≤ √q` ⇒ `|α|=|β|=√q` (the last step of the elliptic case).

Companion results fetched in the same family (all Proved):
- `WeilConjectures.hasse_elliptic_curve` (`71e7a8ee-5209-4081-b61f-cc45026675de`; Lucas / `2c24adb0-baa6-46b9-8d07-a147e0cd24cc` Idealson, 74 KB): Hasse for Weierstrass curves, `#E(𝔽_{q^m}) = 1 − α^m − β^m + q^m`, `β = ᾱ`, `|α|=√q`; same function-field nodes + `Bridge.genusFF_eq_one_of_isElliptic` (genus 1 from the Riemann–Roch library) + the Frobenius on `K[x,y]/(W)`.
- `WeilConjectures.rationality` (`315db308-e768-4c19-9e77-a98e5b7024f3`; Lucas / `d57eb252-3621-4127-8185-918346915302` Idealson): Dwork rationality for projective `X` over `𝔽_q`, any dimension, by reduction to `FiniteFields.dwork_rationality_explicit` (p-adic trace formula, Borel–Dwork criterion; 20 nodes + 7 definition files, `FiniteFields/`). Open on the platform: `WeilConjectures.weil_conjectures` (`d190764e-...`), `WeilConjectures.riemann_hypothesis` (`6ebaa872-...`), `WeilConjectures.rationality_functional_equation`, `FiniteFields.zeta_functional_equation`. Proved: `FiniteFields.weil_conjectures_betti_projectiveSpace` (`74803e85-...`, Idealson), `WeilConjectures.jacobian_F41_weil_polynomials`, `WeilConjectures.hyperelliptic_F41_riemann_hypothesis` (specific curve).
- `WeilStepanov.weil_stepanov` (`1197b8fa-5718-40f9-80bd-6c22516ecc8d`; cm_beta, 74 KB, imports only Mathlib): for `q` odd, `f` non-square, `deg f = m ≥ 1`, `f(0) ≠ 0`, `q ≥ 16m²`: `|#{y²=f(x)} − q| ≤ 8m(⌊√q⌋+1)`. Stepanov's auxiliary polynomial with Hasse derivatives; self-contained (the word "opaque" appears only in a comment).

## 4. ConnesRZ vs our `weilForm` (Definitions/Def_RH_Thesis_WeilForm.lean)

Ours: `IsWindow x g` (g : ℝ→ℝ smooth, even, `g w = 0` for `|w| > log x / 2`), `poleMoment g = ∫ g(w)e^{−w/2}`, `cosTransform g τ = ∫ g(w)cos(τw)`, `autocorr g t = ∫ g(w)g(w+t)`, `archKernel τ = Re digamma(1/4 + (τ/2) i) − log π`, `primeComb x g = ∑_{n≤⌊x⌋} Λ(n)n^{−1/2}autocorr g (log n)`,
`weilForm x g = 2·poleMoment² + (1/π)∫_{τ>0} cosTransform² · archKernel − 2·primeComb`. `StabilityHypothesis : ∀ x>1, ∀ g, IsWindow x g → 0 ≤ weilForm x g`.
ConnesRZ: `IsTest g` (g : ℝ→ℂ, `ContDiff ⊤`, compact support), `mellinHat g z = ∫ g(t)e^{(z−1/2)t}dt`, `starInv g t = conj g(−t)`, `conv g₁ g₂ t = ∫ g₁(s)g₂(t−s)ds`,
`weilDistribution g = mellinHat g 0 + mellinHat g 1 − ∑'_{n} (Λ(n)/√n)(g(log n)+g(−log n)) + (1/2π)∫_ℝ mellinHat g (1/2+ir)·(Re logDeriv Γ(1/4 + ir/2) − log π) dr`.

Dictionary (hand-computed, not formalized in either repo): for `g` a real window, `gC := (g ·: ℂ)`, `h := conv gC (starInv gC)`:
1. `h(t) = ∫ g(s)g(s−t) ds = autocorr g t` (so `h` is real and even).
2. `mellinHat h 0 = (∫ g e^{w/2})(∫ g e^{−w/2})` and `mellinHat h 1` is the same product; by evenness both equal `poleMoment g ^ 2`. So the pole terms give exactly `2·poleMoment g ^ 2`.
3. `mellinHat h (1/2+ir) = |∫ g e^{iru}du|² = cosTransform g r ^ 2` (evenness makes the transform real).
4. `archKernel τ` and `(logDeriv Γ (1/4 + I r/2)).re − log π` coincide: `Complex.digamma = logDeriv Gamma` is `rfl` at our pin (checked), the argument differs by `ring` only. The arch term `(1/2π)∫_ℝ ĥ k` equals `(1/π)∫_{r>0}` because the integrand is even in `r` (`Re ψ(conj z) = Re ψ(z)`).
5. Prime term: `h` even ⇒ `∑'(Λ(n)/√n)(h(log n)+h(−log n)) = 2∑ Λ(n)n^{−1/2}autocorr g(log n)`; the support of `autocorr g` is `[−log x, log x]`, so `n > x` contributes 0 and the `n ≤ ⌊x⌋` truncation of `primeComb` is exact (`Λ(0)=Λ(1)=0`).
Hence `weilDistribution (conv gC (starInv gC)) = (weilForm x g : ℂ)` for every `IsWindow x g`: **same normalisation** (the `2M₀²`, `1/π` on `(0,∞)`, and `−2·primeComb` are exactly ConnesRZ's pole, archimedean, prime terms), same Gamma-factor kernel, same prime weights. Integrability side conditions hold because `g` is smooth with compact support.

Test classes: `IsWindow x` ⊂ `IsTest` (real, even, support in a symmetric interval, and a level `x`); `IsTest` is the full complex smooth compactly supported class with no evenness or level. `∀ x>1` exhausts all real even smooth compactly supported `g` (support in `[−R,R]` with `x = e^{2R}`). Consequences:
- ConnesRZ positivity (`∀ complex test g, 0 ≤ Re W(g⋆g*)`) **implies** `StabilityHypothesis` (specialise to real even windows and use the dictionary).
- `ConnesRZFrontier.weilPositive_iff_mathlib_RH` (kernel-checked in the port) gives RH ⟺ ConnesRZ positivity; so RH ⟹ `StabilityHypothesis` modulo the dictionary above.
- The converse `StabilityHypothesis` ⟹ RH needs the reduction from complex test functions to real even ones, which neither side has formalized. On paper (my sketch, not verified): zeros are symmetric under `ρ ↔ ρ̄`, `ρ ↔ 1−ρ`; for even real `g`, `ĝ_C(ρ) = ∫g(t)[cosh(at)cos(γt) + i sinh(at)sin(γt)]dt`, `a = β−1/2`, and the 4-orbit of an off-line zero contributes `4m·Re(ĝ_C(ρ)²)`, which can be made negative by choosing `g` so that the real part of `ĝ_C(ρ)` vanishes. This is the standard route but is not in the fetched material (`weil_positivity_implies_RH` proves the complex-test version via `exists_pair_localization`).
- Quantitative lower bound available for our windows: `ConnesGreen.weil_re_ge_overlap_shift_energy` gives `weilForm x g ≥ −arithmeticOverlapShift(log x / 2)·(∫g'² + ¼∫g²)` (again via the dictionary; `E` there uses complex `g`, ours real). The explicit-formula (spectral) side for our windows is `ConnesRZ.spectral_star_square`: `weilForm x g = ∑_ρ m_ρ ĝ_C(ρ)·conj(ĝ_C(1−ρ̄))`, a convergent sum over actual zeros, unconditionally.

## 5. Extra searches

All 30 batch queries (limit 8) and the `ConnesGreen` listing are in `SEARCHES.md`. Hits worth using (Proved at 0df444a unless stated):
- Weil positivity / criterion: `ConnesRZFrontier.weilPositive_iff_mathlib_RH`, `ConnesRZ.weil_positivity_implies_RH`, `ConnesRZ.spectral_star_square`, `ConnesGreen.positiveSupportRadius_positive`, `ConnesGreen.weilPositive_iff_all_full_covariance_bounds`, `ConnesGreen.RG0Integration.weil_nonnegative_at_window_of_all_smaller_windows`.
- Digamma/Stirling (fetched, with sources): `Zeta23.StirlingVert.digamma_stirling` (`0d2e50fb-...`), `Zeta23.MuFields.re_digamma_vertical` (`81c4a2e9-...`), `ConnesGreen.digamma_re_vertical_minimum` (`7583be86-...`); listed only: `ConnesGreen.digamma_stirling_log_abs`, `DiffractionCore.digamma_continuousAt_of_re_pos`, `ZeroFreeBridge.tendsto_digamma_sub_log_one_add_nat`, `ArgGammaR.half_re_digamma_sub_dImLn`, `ArgGammaR.integral_half_re_digamma`, `ErlerGross.B3_digamma_values`, `TaoFivePrimes.rh_high_height_complex_stirling`.
- Lefschetz/Frobenius on Tate module: `AlgebraicCurve.Pic0.trace_pow_torsion_eq_of_pushforwardAlong`, `DrinfeldCurve.trace_torsion_eq_sq_add_one_sub_natCard_restrictAlong_eq_smul`.
- Riemann–Roch / Castelnuovo-like: `AlgebraicCurve.finrank_span_pair_mul_riemannRochSpace_add_finrank`, `ModularCurve.JZero.riemannRochSpace_embDivisor_mul_*`. No Hodge index theorem, no Néron–Severi intersection pairing, no Lax–Phillips, no Laguerre–Pólya, no Selberg trace formula statement on the platform (`Selberg trace`, `Maass`, `Eisenstein series constant term` return `LanglandsTunnell.*`/`AutomorphicForm.*` Rankin–Selberg and Bruhat–Eisenstein development by Claude/FLT; `theta function modular` returns `ModularCurve.*`; `E8 lattice` hits are unrelated `OAI.PolycyclicRecognition.*`; `Leech` returns one Open `LeechDesign.*`; `Hermite Biehler` returns a Disproved `NatureSLT.Kernels.hermite_kernel`).
- RH-named hits: `Riemann_hypothesis`/`riemann_hypothesis` (tianyipeng, Open), `LandauFunction.landau_riemann_hypothesis_iff` (Open), `LindelofHypothesis.lindelof_of_riemannHypothesis` (Open), `QRH.quasi_riemann_hypothesis` (Proved but **conditional**: its hypothesis is a mean-square estimate bundle `QRHWorld`/`QRHSums`; concludes zero-free for `Re s > 11/12`), `WeilConjectures.hyperelliptic_F41_riemann_hypothesis` (one specific curve).

## 6. Suspicious / notable (machine scan of all 3.9k non-port files, comments stripped; plus reading of headline files)

- No file anywhere uses `native_decide`, `unsafe`, `implemented_by`, `extern`, `set_option debug.*`, `skipKernelTC`, `ofReduceBool`, `partial def`, `#eval`, `#exit`, `initialize`, `run_cmd`, `IO.*`. No `sorry`/`axiom` in any solution or definition code; the words occur only in comments (12 files for `sorry`, e.g. "sorry-free prefix" in PNT+ port headers; 67 for `axiom`, e.g. "never a Lean axiom" in `Def_Zeta23_Hypotheses`; `partial` = "partial sum"; `opaque` in a comment of `weil_stepanov`).
- Statements: all 1821 `formal_statement`s end in `by sorry` (expected). Exactly two statement *preambles* declare real `axiom`s: `DeBruijnNewman.kernel_polya_frequency` and `DeBruijnNewman.debruijn_base_case` (both Open, see 2.5).
- Meta-programming: only `Definitions/Def_P2M_Util` (`P2M/Definitions/Def_P2M_Util.lean`) contains `elab`/`macro`: `p2m_exact_reverting`, `#p2m_type_eq`, `p2m_ns`, `p2m_reactivate`, `p2m_open_scoped`, and `p2m_attr_erase`. A `diff` against our `P2M/Util.lean` shows the platform copy is ours plus the `p2m_attr_erase` command (erases an attribute from existing constants) plus three `set_option` lines. 459 FLT-transplant solutions call `p2m_attr_erase "instance"/"simp" ...`.
- Options seen in many files (non-soundness): `maxHeartbeats` 800000-4000000, `synthInstance.maxHeartbeats`, `backward.isDefEq.respectTransparency.types false`, `backward.defeqAttrib.useBackward true`, `autoImplicit true/false`.
- Two ConnesGreen solutions end with `#print axioms solution` (harmless diagnostic; removed in the port).
- Solutions are "skeleton-subtracted" copies: some contain blank-line gaps where declarations provided by imported nodes were removed; they do not stand alone outside the closure.
- Provenance/licence: FLT transplants cite anthropics/fermats-last-theorem commit aa2d8b34692b16c70f699536de0d8e75b9a3e9ef; Zeta23 files carry "Copyright (c) 2026 Anthropic, PBC, Apache-2.0" and ports of AlexKontorovich/PrimeNumberTheoremAnd (commit 6a380f0c, Apache-2.0); `SchwartzMap.latticePoissonSummationFormula` is an OpenAI "Ten Proofs" import (sphere packing). All hosted URLs in comments: github.com, apache.org, one williams.edu, zulipchat.
- Several headline statements are the platform's own *restatements*: statement authors (Lucas, Elsie66, ...) differ from proof submitters (waitingintime, carlok, Idealson, adobner) in the table above and in `MANIFEST_DEPS.tsv`.
- Environment note: a project post-bash hook printed `LOCK: Theorems/Thm_RH_ArchEnclosure_*, Thm_RH_BandHM_* not in statements.lock`. Those untracked `Theorems/` files came from another session; nothing here touches `Theorems/`, `Definitions/` or the lock.
