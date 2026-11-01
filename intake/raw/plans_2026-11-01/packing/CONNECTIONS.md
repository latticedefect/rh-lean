# Connections: densest packings (d = 8, 24) to the photon/cusp split and the Brandt data

Status words: **proved** (kernel-checked, trio of axioms only), **conditional on H** (hypothesis quoted), **out of reach** (and why).

## 1. The E8 theta series is pure Eisenstein (`E8Theta.lean`)
| Statement | Status |
|---|---|
| Weight-4 level-1 cusp forms are 0 (`cuspForm_weight4_eq_zero`); every weight-4 level-1 form is `a₀ • E₄` (`weight4_eq_smul_E4`) | **proved** (Mathlib's `CuspForm.rank_eq_zero_of_weight_lt_twelve`, `ModularForm.sub_smul_isCuspForm`) |
| `a_n(E₄) = 240 σ₃(n)`, `a_0 = 1` (`E4_coeff`, Mathlib) = FLT's `eisenstein4` (`E4_coeff_FLT`, `eisenstein4_coeff_eq_sigma`); any weight-4 form has `a_n = a₀·240σ₃(n)` (`weight4_coeff`) | **proved** |
| E8 has 240 roots (`e8RootsDbl_card`), `#{v ∈ E8 : \|v\|² = 0} = 1`, `= 2` is 240 (`e8Count_zero`, `e8Count_one`, so `e8Count_one_eq_sigma`: the `n = 1` case of `240σ₃(n)`) | **proved** (E8 in doubled coordinates, completeness by a box argument, then kernel enumeration) |
| `θ_E8 = E₄` and `#{v ∈ E8 : \|v\|² = 2n} = 240σ₃(n)` for all `n ≥ 1` (`e8_theta_eq_E4_of_modular`) | **conditional on H**: H = "some `f : ModularForm 𝒮ℒ 4` has q-coefficients `e8Count n`" (modularity of the E8 theta series). |
| H itself; `e8Count n = 240σ₃(n)` for `n ≥ 2` unconditionally | **out of reach here**: no source Lean defines the E8 lattice theta series or proves it modular. The thesis's `thetaE4 = H₂²+H₂H₄+H₄²` (`E₄_eq_thetaE4`) is the Jacobi-theta polynomial, not the lattice sum. The thesis's lattice theta (`thetaSeries`, `thetaSeries_transform_S_of_even_unimodular`) is stated for rank 24 only; a rank-8 version (Poisson summation for E8 via `poissonSummation_lattice` plus evenness and unimodularity) is the missing step. The `n = 2` shell (2160 vectors) is a 9⁸-point box, too large for the kernel here. |

Photon/cusp reading: `M_k = ℂ E_k ⊕ S_k`; in weight 4 the cusp summand is 0, so E8's theta is entirely "photon" (Eisenstein line). In weight 12 (Leech) the cusp
summand is the line `ℂ Δ`, which is why `θ_Leech = E₁₂ − (65520/691) Δ = E₄³ − 720 Δ` has a nonzero cusp part (see the survey below).

## 2. The mass formula at 41, 83, 167 (`MassFormula.lean`)
| Statement | Status |
|---|---|
| `Σ 1/\|Aut(E_i)\| = (p−1)/24` (`eichler41/83/167`), `Σ mass_i/12 = (p−1)/24` (`massDiv*`), `Σ mass = 20, 41, 83` (`massSum*`) | **proved** by `decide +kernel`, given the Aut orders as data (checked against the sealed weights: `mass_aut*`, `mass·aut = 12`) |
| `diag(mass) B₂(p)` symmetric (`selfAdjoint*`); `B₂(p)·1 = 3·1` (the photon, `rowSum*`) | **proved** |
| Frobenius-swapped supersingular pairs: 0, 1, 2 at 41, 83, 167 (`pairs*`); Cunningham chain (`chain_and_pairs`) | **proved** from the Sage-derived `frob` permutations (data) |
| The 15 Monster primes list, with 41 in, 83 and 167 out (`ogg_membership`) | **proved as a membership check on recorded data**; that this list is the genus-0 list is **Ogg's theorem, quoted in the docstring, not formalised** |
| genera of `X₀(p)⁺` = 0, 1, 2 along 41 → 83 → 167 equal the pair counts | **observation** (Sage data) at these three primes; genera are classical tables, not formalised |
| That `B`, `mass`, `aut` are the Brandt matrix and Eichler weights of the maximal order | **out of reach**: Sage data (not computed from quaternion unit groups); the kernel checks consistency, not provenance |

## 3. Cohn-Elkies beside the Weil form (`CohnElkiesBesideWeil.lean`, `SpherePacking/**`)
| Statement | Status |
|---|---|
| Lattice Poisson summation `SchwartzMap.poissonSummation_lattice` and the Cohn-Elkies LP bound `LinearProgrammingBound` (ported to the pin) | **proved** (copy-and-fix of the thesis's Math Inc. tree; statements verbatim, drift fixes in `NOTES.md`) |
| `cohnElkies_lp`: `CohnElkiesAdmissible f → SpherePackingConstant d ≤ f(0)/𝓕f(0)·vol B(0,1/2)` | **proved** |
| `cosTransform_autocorr_of_even`: `\widehat{g ⋆ g̃} = ĝ²` (so `≥ 0`) for continuous, compactly supported, even `g`; `weilForm_eq_autocorr`: the sealed `weilForm` is a functional of `f = g ⋆ g̃` whose Fourier side `f̂ = ĝ²` is automatically nonnegative | **proved** (the genuinely shared Fourier-positivity piece; it is used by the Weil side here) |
| `WeilPositive` (= `StabilityHypothesis`) | stated as a Prop, **not proved** (the RH-hard side) |
| The dictionary Cohn-Elkies to Weil (`f` to window, lattice to primes, Poisson to explicit formula) and "Cohn-Elkies admissible implies Weil positive" | **analogy only** (and out of reach as a theorem): Poisson summation is used by the LP bound in Lean, but its Weil counterpart, the explicit formula, is not in Lean (the Weil form is defined directly). The thesis's `CohnElkiesWeilBridge.lean` states the bridge as a docstring dictionary; the OpenAI `LPBridge.lean` carries two unproved postulates (`CKMRVd32`, `lp_yields_lemmaL`) and a conditional `rh_via_lp`. Neither is a proof. |

## Survey: Lean in these sources for the densest packings
| Item | Where | Status |
|---|---|---|
| Viazovska dim 8, `SpherePackingConstant 8 = E8Packing.density` (`SpherePacking.Dim8.MainTheorem`) | thesis `lean_rh_final/SpherePacking/Dim8/MainTheorem.lean` | present, zero `sorry`/axiom in the `SpherePacking` tree (v4.28.0, 829 files); **not ported** (too large for this task) |
| Dim 24 (CKMRV): `SpherePackingConstant 24 = LeechPacking.density` plus uniqueness among periodic packings (`SpherePacking.Dim24.MainTheorem`) | thesis `.../SpherePacking/Dim24/MainTheorem.lean` | present, same status; **not ported** |
| Magic functions (`g_cohnElkies₁/₂`, `g_zero`), E8 lattice (`E8Matrix`, `E8Packing`, density `π⁴/384`), Leech lattice (`LeechLattice`, `LeechPacking`) | thesis `SpherePacking/Dim8/**`, `Dim24/**` | present |
| `Δ = η²⁴` (`Delta_eq_eta_pow`) | thesis `SpherePacking/ModularForms/Delta/Basic.lean` | present (also in Mathlib at the pin as the product formula for `ModularForm.discriminant`) |
| `θ_Leech = E₄³ − 720 Δ` with `θ_Leech` the actual lattice sum `thetaSeriesUHP LeechLattice` (`thetaLeech_eq_extremalE4Delta`, `leech_theta_eq_E4_cubed_sub_720_delta`) | thesis `ClassicalRH/LeechThetaE4Cubed.lean` | present, no `sorry`; `E₁₂ − (65520/691)Δ` appears only in docstrings (`GeometricRH.lean`, `Routes/SpherePackingWire.lean`), but it equals `E₄³ − 720Δ` since `E₄³ = E₁₂ + (432000/691)Δ` |
| `E₄ = thetaE4` (Jacobi-theta polynomial), weight-4 dimension 1 | thesis `Lv1Lv2Identities.lean`, `DimensionFormulas.lean` | present; **not** the E8 lattice theta |
| E8 lattice theta series `= E₄` | nowhere | absent (the missing piece for conditional H above) |
| Newest OpenAI repo (v4.34.1) | `OAI/Thesis/RHProof/{MagicFunction32,LPBridge,CKMRV}.lean` | no packing theorems or CohnElkies files; it imports the library and drops those imports in its port; `MagicFunction32` uses Mathlib's `E₄`, `CuspForm.discriminant` for the d=32 construction |
