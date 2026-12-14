# hecke_gauge: the gauge theory whose class law is the Hecke angle law (2026-12-14)

Tom, 2026-12-14: "put it all in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/HeckeGauge/HeckeGauge.lean`, module
`Vendor.Whole.Dec14.HeckeGauge.HeckeGauge`, namespace `RH.HeckeGauge`. It imports `RH.HeckeAngleLaw` (and through it
`RH.BoostRotation`, `RH.ClassGaugeBridge`), `RH.FrobeniusCouplings`, `RH.IharaKM` (`Vendor/Nov11/IharaKM.lean`) and
Mathlib (`SpecificLimits.Normed`, `RootsOfUnity.Complex`). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.HeckeGauge.HeckeGauge`; `Axioms.lean` here prints the axioms of its 95 theorems into
`axioms.out`: 93 are `[propext, Classical.choice, Quot.sound]`, two (`twoGraph_s`, `twoGraph_t`, `rfl` lemmas) are
`[propext]`; no `sorry`, no `native_decide`. Not yet in `Vendor.lean` (the session that commits runs
`sh scripts/mk_roots.sh`).

## Sources

`new-physics/thesis_final` (read from the copy at `scratchpad/np/thesis_final`):

* Chapter 9 §9.6, `09_strong_yangmills_qed_precision/chapter.md` lines 3926–3934: Matsuura–Ohta (arXiv:2204.06424): a
  tuned graph Kazakov–Migdal partition function is a unitary-matrix integral of a matrix-weighted extended Ihara zeta;
  "not the unconditional equality of one scalar Brandt zeta with the physical SU(3) Yang–Mills partition function".
* Chapter 5 §5.5.5 item (xxvi), `05_brandt_hamiltonian/chapter.md` lines 4577–4618: the Plancherel measure of
  `PGL₂(ℚ_p)` on `SU(2)` classes as `(1 − p⁻²) · Haar · det_adj(1 − V/p)⁻¹`, the paper's integrand at `N = 2` with one
  adjoint letter of fugacity `1/p` (proved in `RH.HeckeAngleLaw`).
* Chapter 9 §9.3.7, same file, lines 898–918: one letter of weight `z` on each `q`-isogeny gives `I − zT_q`, the gas of
  closed walks ends at the critical hopping `κ_c = 1/(q + 1)`, the cusp Hessians at `κ_c` are the gaps over `q + 1`.
* The reader's checks (thesis dig, reader E, items 1, 2, 4, 5, 7 of `plans_2026-12-14/thesis_dig/LOOKED_AT.md`): KM on
  `C_n` at `n = 1, 2, 3`; the character expansion of the Hecke weight; the 2D gap `L log 3q` against Wilson's
  `0.157 L` at `q = 2`; `max(κ, a²) = κ` with `a = 1/(3q)`, the decay rate `−½ log max(rate, ½)` against `log cosh η` at
  `q = 2, 3, 5, 7`; the `SU(3)` one-letter moments. Their scripts were rerun and extended as the two receipts below.
* ym_gap's `YMGap/ClassDefect.lean` (`rate_ge_of_slow`, `rateL_ge_of_slow`: a class model has `ρ² ≤ max(κ, a²)`) and
  `YMGap/HolonomyLetter.lean` (`rateL = max κ a²`, `decayRateL = −½ log max(max κ a², ½)`): read, cited, not imported.

## What it says

`letter r θ = 1 − 2r cos 2θ + r²`, `haar θ = (2/π) sin²θ`, `law r θ = haar θ (1 + r)/letter r θ`, `plancherel q = law (1/q)`
(all from `RH.HeckeAngleLaw`); `η = ½ log q` (`RH.BoostRotation.rapidity`); `χ_k` the spin-`k/2` character.
New definitions: `torus θ = diag(e^{iθ}, e^{−iθ})`, `adjPhase θ (i, j) = (s_i − s_j)θ` (`s = (1, −1)`), `loopGraph` (`C₁`),
`twoGraph` (`C₂`), `twoLinks a b`, `twoBlock`; `weight r θ = (1 + r)/letter r θ`, `action = −log weight`,
`normCoeff q k = ⟨χ_k⟩_{μ_q}/(k + 1)`, `stripEigen q L k = normCoeff q k ^ L`; `kappa q = 4q/(q + 1)²`,
`topLetter q = 1/(3q)`; `dualCoupling q = ½ log(1/tanh η)`; `centreSU3 = e^{2πi/3}`.

### 1. Kazakov–Migdal on a cycle

| Theorem | Statement |
|---|---|
| `star_exp_I`, `exp_I_mul_exp_neg_I`, `diagonal_exp_inv` | `conj(e^{ix}) = e^{−ix}`; `e^{ix} e^{−ix} = 1`; the inverse of a diagonal phase matrix |
| `torus_mem_unitary`, `torus_det` | `diag(e^{iθ}, e^{−iθ}) ∈ U(2)`, with determinant `1` |
| `linkAd_torus`, `linkAd_torus_inv` | `U ⊗ U† = diag(e^{i(s_i − s_j)θ})` (phases `0, 2θ, −2θ, 0`) and its inverse |
| `deg_loopGraph`, `deg_twoGraph`, `twoGraph_s`, `twoGraph_t` | both cycles are 2-regular |
| `phase_entry` | `1 + u² − u(e^{iφ} + e^{−iφ}) = 1 − 2u cos φ + u²` |
| `km_loop_eq` | on `C₁` at Matsuura–Ohta's tuning `m² = 1 + (deg − 1)u²`: `M − uA_U = diag(1 − 2u cos φ + u²)` over the four adjoint phases |
| `km_loop_det` | on `C₁`: `det(M − uA_U) = ((1 − u)² letter(u, θ))²` |
| `loop_ihara` | the same is `det(1 − uW_U)`, the inverse extended Ihara zeta (through `RH.IharaKM.gKM_unitary_vendored`; `u² ≠ 1`) |
| `km_loop_det_re`, `law_eq_km_loop`, `plancherel_eq_km_loop` | `law r θ = haar θ (1 + r)(1 − r)² / √det(M − rA_U)` (`|r| < 1`); the Hecke angle law at `u = 1/q` |
| `km_two_eq`, `twoBlock_det` | on `C₂` with links of angles `a`, `b`, `M − uA_U` is block-diagonal over the adjoint directions; each `2 × 2` block has determinant `1 − 2u² cos(φ_a + φ_b) + u⁴` |
| `km_two_det` | on `C₂`: `det(M − uA_U) = ((1 − u²)² letter(u², a + b))²`: `r = u²`, and only the holonomy `a + b` enters |
| `two_ihara` | the same is `det(1 − uW_U)` on `C₂` (`u² ≠ 1`) |
| `law_eq_km_two`, `plancherel_eq_km_two` | `law(u², a + b) = haar · (1 + u²)(1 − u²)² / √det(M − uA_U)`; the Hecke angle law at `u = q^{−1/2}` |
| `ihara_factor_hopping` | `1 − uλ + qu² = (1 + qu²)(1 − zλ)`, `z = u/(1 + qu²)` (`1 + qu² ≠ 0`) |
| `vacuum_factor`, `vacuum_factor_pole` | `1 − u(q + 1) + qu² = (1 − u)(1 − qu)`; zero at the Ihara pole `u = 1/q` |
| `hopping_at_pole` | at `u = 1/q`, `z = 1/(q + 1) = κ_c` |
| `cusp_factor_pole`, `cusp_gap_pole`, `cusp_factor_pole_boost` | at the pole a cusp mode's factor is `(q + 1 − λ)/q`, at least `(√q − 1)²/q` under `λ ≤ 2√q`, and equal to `2√q(cosh η − cos θ)/q` for `λ = 2√q cos θ` |
| `pole_cusp_gap_hopping` | the pole's hopping lies on `RH.FrobeniusCouplings`' critical surface `z(q + 1) = 1`, and there `1 − zλ ≥ z(√q − 1)²` (by `multi_prime_gap` at one prime) |

### 2. The Hecke weight as a plaquette action

| Theorem | Statement |
|---|---|
| `law_eq_haar_mul_weight`, `plancherel_eq_haar_mul_weight` | `law r = haar · weight r`; `μ_q = haar · weight(1/q)` |
| `su2Char_two`, `letter_eq_adjoint` | `χ₂ = 1 + 2 cos 2θ`; `letter = 1 + r + r² − r χ₂` |
| `letter_mul_partialSum` | `letter · Σ_{j ≤ N} r^j χ_{2j} = 1 + r − r^{N+1} χ_{2N+2} + r^{N+2} χ_{2N}` (all `r`, `θ`, `N`) |
| `norm_term_le`, `tendsto_term`, `summable_norm_term` | `|r^n χ_{2n}| ≤ (2n + 1)|r|^n`; the terms tend to `0`; absolutely summable (`|r| < 1`) |
| `hasSum_weight` | **`(1 + r)/letter r θ = Σ_j r^j χ_{2j}(θ)`**, `HasSum`, at every `θ`, for `|r| < 1` |
| `weight_pi_sub`, `weight_eq_adjoint` | `w(π − θ) = w(θ)`; `w = (1 + r)/(1 + r + r² − r χ₂)`: centre-blind, an `SO(3)` weight |
| `normCoeff_eq`, `normCoeff_even`, `normCoeff_odd`, `normCoeff_nonneg`, `normCoeff_zero`, `normCoeff_two` | `c_k = q^{−k/2}/(k + 1)` (even), `0` (odd); `c_{2j} = q^{−j}/(2j + 1)`; `c_k ≥ 0`; `c₀ = 1`; `c₂ = 1/(3q)` (`q > 1`) |
| `normCoeff_le_two`, `normCoeff_lt_third` | every `c_k`, `k ≥ 1`, is at most `c₂`, and below `1/3`: never weak coupling |
| `stripEigen_zero`, `stripEigen_odd`, `stripEigen_le`, `strip_gap` | with sector eigenvalues `c_k^L`: trivial `1`, odd `0` (`L ≥ 1`), nontrivial at most spin 1, `log(λ₀/λ₂) = L log(3q)` |
| `weight_pos`, `exp_neg_action` | `w > 0`, `e^{−S} = w` (`|r| < 1`) |

### 3. The class-route core with the Hecke link law

| Theorem | Statement |
|---|---|
| `normCoeff_two_eq_topLetter`, `abs_normCoeff_le_topLetter` | the top nontrivial letter is `a = 1/(3q)`: `|c_k| ≤ a` for `k ≥ 1` |
| `topLetter_sq_le_kappa` | `(1/(3q))² ≤ 4q/(q + 1)²` for `q ≥ 1` |
| `rate_eq` | `max(κ, a²) = κ = 1/cosh² η` (`q ≥ 1`; `RH.BoostRotation.kappa_eq_sech_sq`) |
| `rho_le_sech`, `log_cosh_le_mass`, `not_slow` | `ρ² ≤ max(κ, a²)` forces `ρ ≤ sech η`, `−log ρ ≥ log cosh η` (`ρ > 0`); no `ρ > sech η` satisfies it |
| `log_one_div_sq_cosh`, `decayRate_le_log_cosh` | `−½ log sech² η = log cosh η`; ym_gap's decay rate `−½ log max(max(κ, a²), ½) ≤ log cosh η` |
| `decayRate_eq_log_cosh`, `decayRate_two`, `decayRate_three`, `decayRate_five` | equality when `(q + 1)² ≤ 8q` (`κ ≥ ½`): `q = 2, 3, 5` |
| `decayRate_floor`, `decayRate_seven` | `½ log 2` when `8q ≤ (q + 1)²` (`κ ≤ ½`): `q = 7` |

### 4. The swing of the weight

| Theorem | Statement |
|---|---|
| `letter_ge`, `letter_le` | `(1 − r)² ≤ letter ≤ (1 + r)²` (`r ≥ 0`) |
| `weight_le`, `weight_ge`, `weight_at_zero`, `weight_at_pi_div_two` | `1/(1 + r) ≤ w ≤ (1 + r)/(1 − r)²` (`0 ≤ r < 1`), attained at `π/2` and `0` |
| `hecke_weight_mem`, `hecke_weight_max`, `hecke_weight_min` | `q/(q + 1) ≤ μ_q/Haar ≤ q(q + 1)/(q − 1)²`, attained (`q > 1`) |
| `hecke_swing` | max/min `= (1/tanh η)² = coth² η` |
| `tanh_half_log`, `tanh_dualCoupling` | `tanh(½ log x) = (x − 1)/(x + 1)`; with `K = ½ log coth η`, `tanh K = 1/q` |
| `hecke_swing_exp`, `hecke_action_swing` | max/min `= e^{4K}`; `S(π/2) − S(0) = 4K` |

### 5. Colour

| Theorem | Statement |
|---|---|
| `rank2_vacuum`, `boostChar_two`, `rank2_vacuum_cosh` | `q² + q + 1 = q B₂(η)`; `B₂(η) = 1 + 2 cosh 2η`; `q² + q + 1 = q(1 + 2 cosh 2η)` |
| `integral_eq_zero_of_twist` | a measure-preserving `T` with `f ∘ T = ω f`, `ω ≠ 1`, forces `∫ f = 0` |
| `centreSU3_pow_eq_one_iff`, `centreSU3_ne_zero` | `ω^t = 1 ↔ 3 ∣ t` for `ω = e^{2πi/3}` |
| `adjoint_letter_centre`, `monomial_centre` | `1 − r(ωz_i)/(ωz_j) = 1 − r z_i/z_j`; `∏(ωz_i)^{a_i} = ω^{Σa_i} ∏ z_i^{a_i}` |
| `zero_triality` | against a centre-fixed law, a function of triality `t`, `3 ∤ t`, has zero average |

## Proved, cited, identified

Proved here (kernel-checked, standard axioms): everything in the tables. In particular the Kazakov–Migdal determinant on
`C₁` and `C₂` at torus links, through `RH.IharaKM`'s own graph model and its `gKM_unitary_vendored`; the character
expansion of the Hecke weight as a `HasSum` at every angle; the coefficient facts; the real-number class-route core; the
swing; the rank-2 vacuum and an abstract zero-triality lemma.

Not proved, checked numerically (receipt `2026-12-14_hecke_gauge`, VERDICT: positive): the general cycle `C_n`
(`r = uⁿ`), with arbitrary non-diagonal `SU(2)` links, for `n ≤ 8`, both `det(M − uA_U)` and `det(1 − uW_U)` (max relative
error 8.5e−14). A Lean proof for general `n` needs `det(1 − uS) = 1 − uⁿ t` for a twisted cyclic shift (the operator
factors as `(1 − uS)(1 − uS⁻¹)` per phase); not attempted. A general `SU(2)` link enters the Lean only through the torus
(every element is conjugate to one, and the determinant is gauge invariant; neither is proved here).

Cited, not proved: Matsuura–Ohta's Gaussian integral over the scalars and the Haar integral over the links (as in
`RH.IharaKM`); the 2D character expansion (Migdal 1975; Drouffe–Zuber, Phys. Rep. 102 (1983)), under which the strip
transfer matrix multiplies the spin-`k/2` sector by `c_k` per plaquette (`strip_gap` proves only the character-space
arithmetic, `log(λ₀/λ₂) = L log 3q`); ym_gap's `ClassDefect.rateL_ge_of_slow` and `HolonomyLetter.rateL`,
`decayRateL` (the real-number core with the Hecke letter is here; the class model, its Ramanujan family and its
correlations are not); Weyl integration on `SU(3)` (the `SU(3)` partition function and moments are numbers only, receipt
`2026-12-14_su3_letter`).

Identifications (readings, not theorems): the Hecke weight as "the" plaquette action of a gauge theory; `K = ½ log coth η`
as a dual coupling (`tanh K = 1/q` has the Kramers–Wannier form, but no duality is proved); the cycle's holonomy as a
Frobenius class (the thesis's `insight:holonomy-is-frobenius`).

## Doors

`km_loop_eq`, `km_two_eq` apply `RH.IharaKM.A_apply_vendored` and the definitions `kmMass`, `deg`, `linkAd`;
`loop_ihara`, `two_ihara` apply `gKM_unitary_vendored`; `pole_cusp_gap_hopping` applies
`RH.FrobeniusCouplings.multi_prime_gap`; `cusp_gap_pole`, `cusp_factor_pole_boost` apply `RH.BoostRotation.gap_ge`,
`gap_eq`; `rate_eq` applies `kappa_eq_sech_sq`; `hecke_swing`, `tanh_dualCoupling` apply `tanh_rapidity`;
`rank2_vacuum` applies `vacuum_eq_boostChar`; `normCoeff_eq` applies `RH.HeckeAngleLaw.plancherel_moment_pow`;
`letter_mul_partialSum` applies `su2Char_shift`, `su2Char_shift_zero`. No door to RH or GRH.

## Receipts

* `compute/receipts/2026-12-14_hecke_gauge/` (script `compute/sage/hecke_gauge/hecke_gauge.py`), VERDICT: positive. The
  general cycle as above; every Lean statement checked numerically (no stop). The 2D gap per plaquette, Hecke `log 3q`
  against Wilson's `−log c₂(β*(q))`: 1.792 / 0.157 at `q = 2`, 2.197 / 0.382 at 3, 2.708 / 0.768 at 5, 3.045 / 1.061 at 7,
  3.497 / 1.477 at 11, 3.664 / 1.635 at 13. The decay rate is `log cosh η` at `q = 2, 3, 5` and `½ log 2` at 7, 11, 13.
* `compute/receipts/2026-12-14_su3_letter/` (script `compute/sage/su3_letter/su3_letter.py`, the reader's check copied
  unchanged), VERDICT: positive. `Z = 1/((1 − r²)(1 − r³))`; `⟨χ_(1,1)⟩ = r + r²`, `⟨χ_(3,0)⟩ = r³`,
  `⟨χ_(2,2)⟩ = r² + r³ + r⁴`, `⟨χ_(3,3)⟩ = r³ + ⋯ + r⁶`; `⟨χ_(1,0)⟩ = ⟨χ_(2,1)⟩ = 0`; post hoc `⟨χ_(4,1)⟩ = r⁴ + r⁵`.

## Readings, not proved

* The reader's "law_q = haar·(1 + r)(1 − r)²·det(M − uA)^{−1/2}" holds on every cycle with `r = uⁿ` (numbers): the Hecke
  angle law is the cycle's integrand at `u = q^{−1/n}`; on `C₁` that is `u = 1/q`, the Ihara pole of a `(q + 1)`-regular
  graph.
* The Hecke plaquette has all its nontrivial normalised coefficients below `1/3` at every `q`, so it is a strong-coupling
  weight at every prime: its 2D gap per plaquette `log 3q` exceeds Wilson's at `β*(q)` at every `q` tested, by a factor
  11.4 at `q = 2`. With the Hecke link law the class route's rate is `κ = sech² η` at every `q ≥ 1`, so a class model
  can carry no correlation slower than `sech η` per step: at the reference coupling of ym_gap (`a·m ≈ e^{−1.75·10⁶}`,
  `scratch_classdefect`) the glueball is out of reach at every `q > 1`.
