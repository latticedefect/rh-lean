# hecke_angle_law: the Hecke angle law is an SU(2) class law with one adjoint letter, and its decay is the rapidity (2026-12-14)

Tom, 2026-12-14: "Put it all in".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/HeckeAngleLaw/HeckeAngleLaw.lean`, module
`Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw`, namespace `RH.HeckeAngleLaw`. It imports `RH.BoostRotation`,
`RH.ClassGaugeBridge` and Mathlib (`ArctanDeriv`). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw`; `Axioms.lean` here prints the axioms of its 45 theorems into
`axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no `sorry`. Not yet in `Vendor.lean` (the session
that commits runs `sh scripts/mk_roots.sh`).

## Source

`new-physics/thesis_final` (read from the copy at `scratchpad/np/thesis_final`):

* Chapter 5 §5.5.5 item (xxvi), `05_brandt_hamiltonian/chapter.md` lines 4570–4606: the spherical Plancherel measure of
  `PGL₂(ℚ_p)` on `SU(2)` classes is `(1 − p⁻²) · Haar · det_adj(1 − V/p)⁻¹`, the integrand of a matrix model with one
  bosonic adjoint letter of fugacity `1/p` whose partition function is `1/(1 − x²)`; Serre's equidistribution (cited); the
  moments `u_odd = 0`, `u_{2k} = −(p − 1)/2p^k`.
* Chapter 4 lines 1474–1500: Hartnoll–Yang's eq. (88), `μ₂(x) = 3√(4 − x²)/(2π(9/2 − x²))` on `|x| ≤ 2`, against the
  Brandt spectra (KS distances), and their eq. (91), the averaged log of the local factor.
* `lean/Framework/Substrate/HagedornGibbsBias.lean` line 329, `plancherel_is_haar_times_adjoint_letter`, a `ring` identity
  (the same file is in intake at `raw/thesis_final_2026-11-17/lean/Framework/Substrate/`, byte for byte). Restated here
  under the same name.

The thesis states the measure and its moments. Here its three density forms, its mass and all its spin moments are
proved, and its relation to the Wilson law of `RH.ClassGaugeBridge` is fixed.

## What it says

With `r = 1/q`, `η = ½ log q` (`RH.BoostRotation.rapidity`), `χ_k` the spin-`k/2` character `RH.BoostRotation.su2Char`:
`haar θ = (2/π) sin²θ`, `letter r θ = 1 − 2r cos 2θ + r²`, `detAdj r θ = (1 − r) letter r θ`,
`law r θ = haar θ (1 + r)/letter r θ`, `plancherel q = law (1/q)`, `moment r k = ∫₀^π χ_k law r`.

| Theorem | Statement |
|---|---|
| `plancherel_apply` | `μ_q(θ) = (2/π) sin²θ (1 + 1/q)/(1 − (2/q) cos 2θ + 1/q²)` (by definition) |
| `letter_eq`, `letter_pos`, `mul_cos_le_abs` | `letter r θ = (1 − r)² + 4r sin²θ`; positive for `|r| < 1` |
| `letter_eq_prod`, `detAdj_eq_prod` | in `ℂ`: `(1 − re^{2iθ})(1 − re^{−2iθ}) = letter r θ`; `(1 − r)(1 − re^{2iθ})(1 − re^{−2iθ}) = detAdj r θ` (the adjoint weights `1, e^{±2iθ}`) |
| `law_eq_haar_div_detAdj`, `plancherel_eq_haar_div_detAdj` | `law r = (1 − r²) · haar / detAdj r` (`r ≠ 1`); `μ_q = (1 − q⁻²) · haar / det_adj(1 − V/q)` (`q ≠ 1`): one adjoint letter |
| `plancherel_is_haar_times_adjoint_letter`, `sq_mul_letter_inv` | `p² − 2p(2c² − 1) + 1 = (p + 1)² − 4pc²`; `q² letter(1/q) θ = (q + 1)² − 4q cos²θ` |
| `plancherel_eq_cosh` | `μ_q(θ) = (2/π)(q + 1) sin²θ / (4(cosh²η − cos²θ))` (`q > 1`) |
| `plancherel_eq_kestenMcKay`, `plancherel_two_eq_hartnollYang` | on `[0, π]`, `x = 2 cos θ`: `μ_q(θ) = 2 sin θ · (q + 1)√(4 − x²)/(2π((q + 1)²/q − x²))`; at `q = 2`, Hartnoll–Yang's eq. (88) |
| `integral_inv_letter` | `∫₀^π dθ/letter r θ = π/(1 − r²)` (`|r| < 1`), by the antiderivative `(θ + arctan(r sin 2θ/(1 − r cos 2θ)))/(1 − r²)` |
| `law_zero`, `integral_su2Char_haar` | `law 0 = haar`; Weyl's orthogonality `∫₀^π χ_k haar = δ_{k0}` (from `RH.ClassGaugeBridge.decayRatio_zero`, `classZ_zero`) |
| `integral_law`, `plancherel_mass` | mass one (`|r| < 1`; `q > 1`) |
| `oneLetter_partition` | `∫₀^π haar / detAdj r = 1/(1 − r²)`: the one-letter partition function |
| `su2Char_pi_sub`, `law_pi_sub`, `integral_mul_law_eq_zero`, `moment_odd` | `χ_k(π − θ) = (−1)^k χ_k(θ)`; `law r (π − θ) = law r θ`; an odd function has zero average; `moment r (2m + 1) = 0` |
| `su2Char_shift`, `su2Char_shift_zero` | `2 cos 2θ χ_{k+2} = χ_{k+4} + χ_k`; `2 cos 2θ χ₀ = χ₂ − χ₀` |
| `moment_letter`, `moment_rec`, `moment_rec_zero`, `moment_zero` | `(1 + r²) M_k − r ∫ 2 cos 2θ χ_k law = (1 + r) δ_{k0}`; `r M_{k+4} = (1 + r²) M_{k+2} − r M_k`; `r M₂ = (1 + r + r²) M₀ − (1 + r)`; `M₀ = 1` |
| `moment_even`, `moment_eq` | `M_{2m} = r^m`; `M_k = r^{k/2}` (even `k`), `0` (odd `k`), for `|r| < 1` |
| `abs_inv_lt_one`, `inv_pow_eq_exp` | `|1/q| < 1` for `q > 1`; `q^{−m} = e^{−2mη}` |
| `plancherel_moment_pow`, `plancherel_moment` | `∫₀^π χ_k dμ_q = (1/q)^{k/2} = e^{−kη}` (even `k`), `0` (odd `k`) |
| `plancherel_decay` | `⟨χ_k⟩_{μ_q}/(k + 1) = e^{−kη}/(k + 1)` (even `k`), `0` (odd `k`) |
| `average_heckePow` | `∫₀^π a_{p^k}(θ) dμ_q = 1` (even `k`), `0` (odd `k`), `a_{p^k} = heckePow q (2√q cos θ) k` |
| `su2Char_add_two_sub`, `plancherel_cos_odd`, `plancherel_cos_even` | `χ_{k+2} − χ_k = 2 cos((k + 2)θ)`; `∫ cos((2m + 1)θ) dμ_q = 0`; `∫ cos((2m + 2)θ) dμ_q = −(q − 1)/(2q^{m+1})`: the thesis's `u_odd = 0`, `u_{2k} = −(p − 1)/2p^k` |
| `su2Char_at_zero`, `edge_ratio` | `χ_k(0) = k + 1`; `heckePow q (2√q) k / heckePow q (q + 1) k = (k + 1)/B_k(η)`: matter at the Ramanujan edge over the vacuum at range `k` |
| `wilson_one_eq_edge` | `decayRatio 1 β*(q) = heckePow q (2√q) 1 / heckePow q (q + 1) 1` (`q > 1`): at spin ½ the Wilson law at `β*(q)` is the Hecke edge |
| `plancherel_ne_wilson` | for `q > 1` no `β` has `decayRatio 1 β = ⟨χ₁⟩_{μ_q}/2` and `decayRatio 2 β = ⟨χ₂⟩_{μ_q}/3`: the Hecke angle law is no one-link Wilson law |

Helpers `continuous_letter`, `continuous_haar`, `continuous_law` are in the module (the first two `@[fun_prop]`).

The route of the moment proof is the brief's, with one change: the mass is computed directly (`integral_inv_letter`), so
the `k = 0` equation fixes `M₂ = r` and the even recursion runs forward from `M₀ = 1`, `M₂ = r`. The bound
`|M_k| ≤ (k + 1) M₀` that would kill the `r^{−m}` mode is not needed. The odd moments come from `θ ↦ π − θ`.

## Proved and cited

Proved here (kernel-checked, standard axioms): everything in the table, for all `k` and all `|r| < 1` (the Haar case
`r = 0` included; the tree case `q > 1`).

Cited, not proved: Serre's equidistribution (1997) of the Satake angles of `T_p` on `S_k(Γ₀(N))` in `μ_p` as the level
grows (and Sarnak 1987 for the tree); Hartnoll–Yang's eq. (91) (the averaged log of the local factor); the thesis's
readings in item (xxvi): fugacity ½ at `p = 2` as the Matsuura–Ohta pole and the small black hole's radius, the forms not
repelling one another, the confined-phase reading of the first winding.

Not proved: the Wilson ratio against the Hecke edge beyond spin ½ (numbers only, below).

## Doors

`average_heckePow` and `edge_ratio` apply `RH.BoostRotation.heckePow_rotation`, `heckePow_boost`, `vacuum_eq`;
`plancherel_eq_cosh` applies `cosh_rapidity`; `integral_su2Char_haar` applies `RH.ClassGaugeBridge.decayRatio_zero`
and `classZ_zero`; `wilson_one_eq_edge` applies `couplingStar_spec`; `plancherel_ne_wilson` applies `r1_strictMono`,
`r1_zero`, `decayRatio_zero`. No door to RH or GRH.

## The comparison (receipt `compute/receipts/2026-12-14_hecke_angle_law/`, VERDICT: negative)

Script `compute/sage/hecke_angle_law/hecke_angle_law.py` (Sage's Python, mpmath at 40 digits). Every check of the Lean
statements holds: mass 1, `∫ χ_k dμ_q = q^{−k/2}` / `0` for `k = 0..8` (max error 5.6e−45), `∫ a_{p^k} dμ_q = 1` / `0`,
the cos averages, the cosh form, the edge by Hecke's recursion, and at `k = 1` Wilson at `β*(q)` equal to the Hecke edge
(2.3e−41).

The hypothesis, Wilson = Hecke edge at every spin, is refuted at all 20 points `q = 2, 3, 5, 7`, `k = 2..6`. Wilson is
below the edge everywhere, the relative shortfall growing with `k` and `q`:

| q | k = 2: Wilson / edge | k = 3 | k = 6 |
|---|---|---|---|
| 2 | 0.854758 / 0.857143 | 0.745292 / 0.754247 | 0.391954 / 0.440945 |
| 3 | 0.682564 / 0.692308 | 0.490741 / 0.519615 | 0.108454 / 0.172919 |
| 5 | 0.463799 / 0.483871 | 0.244878 / 0.286675 | 0.015665 / 0.044801 |
| 7 | 0.346177 / 0.368421 | 0.148151 / 0.185203 | 0.004451 / 0.017493 |

The earlier reader's q = 2 figures: (0.855, 0.857) at k = 2 checks. (0.392, 0.441) is k = 6 (spin 3), not k = 3; at
k = 3 the pair is 0.745 / 0.754.

Both ratios expand as `1 − k(k + 2)η²/6`, so they agree to second order in the rapidity; the gap is fourth order. Post hoc
(a fit, not derived): `(Wilson − edge)/η⁴ → −k(k + 2)(k − 1)(k + 3)/180` as `q → 1`, matched to 7 digits or more at
`q = 1.0001`; it vanishes at `k = 1`, as the bridge requires.

The Plancherel average `e^{−kη}/(k + 1)` (even `k`), `0` (odd `k`) is a third law, below both.

## Readings, not proved

* The bridge `r1(β*(q)) = sech η` matches one number. The Hecke angle law, the one-link Wilson law at `β*(q)` and the
  Ramanujan edge are three different objects past spin ½; the Wilson law sits closest to the edge, and only to order η².
* The Hecke angle law is a matrix model at `N = 2` with one adjoint letter of fugacity `1/q`; its spin-`k/2` decay is
  `e^{−kη}` exactly, the same rate per gluing as the bound of `RH.BoostRotation.long_range_decay`, now as an average
  rather than a bound.
