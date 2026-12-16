# shtuka_rh: each shtuka rung's Frobenius equation determines its L-function, and RH holds for it (2026-12-16)

Tom, 2026-12-16: tie the shtuka to the Riemann hypothesis. For each hypothesis-free rung, the Frobenius equation gives an
L-function, and the RH / ERH results already in the tree put its zeros on the (shifted) critical lines. "Put it all in the
tree."

The Lean is in the tree, not here: `Vendor/Whole/Dec16/ShtukaRH/ShtukaRH.lean`, module
`Vendor.Whole.Dec16.ShtukaRH.ShtukaRH`, namespace `RH.ShtukaRH`, 794 lines. It is not yet imported by `Vendor.lean`
(that file is shared; the parent session wires it). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec16.ShtukaRH.ShtukaRH`. `Axioms.lean` here prints the axioms of its 58 declarations into
`axioms.out`: 56 are `[propext, Classical.choice, Quot.sound]`, two (`photonExps_le`, `photonExps_of_lt`) are
`[propext, Quot.sound]`. No `sorry`, no `axiom`, no `native_decide`. `scripts/forbidden-scan.sh`: clean.

Imports: Mathlib; `OAI.NumberTheory.ExtendedRiemannHypothesis.Main`; `New.Main` (grh-compact);
`Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka` (brings the Gaussian, D4, E8 rungs and `RH.ShtukaFamily`);
`Vendor.Nov08.DedekindGaussian` (for `chiC`); `Vendor.Whole.Dec16.DedekindLine.DedekindLine` (brings `RH.ERHBridge`);
`OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind` (the Euler product of `ζ_K`).

## Sources (file:line)

Rungs and Frobenius data, from the tree:
* `Vendor/Whole/Dec14/GaussianShtuka/GaussianShtuka.lean`: `gaussCount` :512, `gaussModuli_eigen` :550, `chi4Gal_frob`
  :602, `gaussRep` :662, `gaussModuli_frobeniusEquation` :685, `gaussShtukaInf` :823, `split_iff` :878.
* `Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean`: `d4Moduli_eigen` :461, `d4Moduli_frobeniusEquation` :477,
  `d4ShtukaInf` :495, `photonExps_four` :670, `photonExps_eight` :675, `e8Exps_eq` :679, `doubling_run` :756.
* `Vendor/Whole/Dec14/CdBalance/CdShtuka.lean`: `e8ShtukaInf` :655.
* `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean`: `isHeckeEigen_photon` :231, `photonExps` :238,
  `sum_pow_photonExps` :240, `hasGaloisRep_photon` :258, `rank8_only_photon` :410, `photon_zero_lines` :545 (the same zero
  lines under a hypothesis `RiemannHypothesis`; here the hypothesis is discharged).
* `Vendor/Dec12/E8Holonomy.lean`: `cycChar_frob_vendored` :53, `diagCyc_val_vendored` :90.
* `Definitions/Def_U63_DedekindGaussian.lean`: `chiC` :147 (`ZMod.χ₄` in `ℂ`), reused as the character.

RH / ERH, from the tree:
* `Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean`: `dedekindZeta_criticalLine` :16,
  `riemannHypothesis` :24.
* `Ports/GrhCompact/New/Main.lean`: `New.grh` :174, `New.zeros_on_line` :194 (every Dirichlet character, primitive or not).
* `Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Arith/Artin/AnalyticDedekind.lean`: `euler` :139 (the Euler product of
  `NumberField.dedekindZeta K` over the finite places).
* `Vendor/Whole/Dec14/ERHBridge/ERHBridge.lean`: `fc_of_openai` :251.
* `Vendor/Whole/Dec16/DedekindLine/DedekindLine.lean`: `isDedekindZeta_ne_zero_of_one_le_re` :382.

Mathlib: `riemannZeta_eulerProduct_hasProd`, `DirichletCharacter.LSeries_eulerProduct_hasProd`
(`NumberTheory/EulerProduct/DirichletLSeries.lean` :89, :112), `DirichletCharacter.LFunction_eq_LSeries`,
`riemannZeta_ne_zero_of_one_le_re`, `DirichletCharacter.LFunction_ne_zero_of_one_le_re`, `Matrix.charpolyRev`,
`Matrix.coeff_charpolyRev_eq_neg_trace`, `HasProd.sigma`, `Ideal.pow_inertiaDeg`,
`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn` (`NumberTheory/RamificationInertia/Galois.lean` :222), and
`IsCyclotomicExtension.Rat.{ncard_primesOver_of_prime_pow, inertiaDegIn_eq_of_prime_pow, inertiaDegIn_eq_of_not_dvd,
ramificationIdxIn_eq_of_not_dvd}` (`NumberTheory/NumberField/Cyclotomic/Ideal.lean` :136, :168, :330, :336).

## Theorems (`RH.ShtukaRH`, line in `ShtukaRH.lean`)

| Theorem | Statement |
|---|---|
| `cycEulerPoly` :77, `cycL` :80 | the Euler polynomial `∏ⱼ (1 − p^{e j} X) ∈ ℤ[X]` of `⊕ⱼ ε^{e j}`; its L-function `∏ⱼ ζ(s − e j)` |
| `eval_cycEulerPoly` :89 | the Euler polynomial at `X = p^{−s}` is `∏ⱼ (1 − p^{e j − s})` |
| `cycL_hasProd`, `cycL_hasProd_eulerPoly` :100, :113 | for `Re s > 1 + max e`, `HasProd` over primes of `∏ⱼ (1 − p^{e j − s})⁻¹` to `∏ⱼ ζ(s − e j)` |
| `charpolyRev_diagonal` :120 | `det(1 − X · diag d) = ∏ᵢ (1 − dᵢ X)` |
| `charpolyRev_diagCyc_frob` :131 | for every `ℓ`, every prime `p ≠ ℓ`, every Frobenius `σ` at `p`: `det(1 − X · diagCyc ℓ e σ) = cycEulerPoly e p` in `ℚ̄_ℓ[X]` |
| `cycEulerPoly_coeff_one` :143 | its linear coefficient is `−∑ⱼ p^{e j}` (minus the trace) |
| `cycL_eq_zero_iff`, `cycL_shift_zero` :150, :155 | the product vanishes iff a factor does; `ζ(ρ) = 0` gives `cycL e (ρ + e j) = 0` |
| `cycL_zeros` :162 | off the integers, `cycL e s = 0 ↔ ∃ j ρ, ζ(ρ) = 0 ∧ Re ρ = ½ ∧ s = ρ + e j` (OpenAI's RH) |
| `cycL_zero_re`, `cycL_zero_strip` :183, :198 | off the integers every zero has `Re s = e j + ½` for some `j`; a zero in `e j < Re s < e j + 1` has `Re s = e j + ½` |
| `cycL_ne_zero` :212 | no zero when `Re s ≥ e j + 1` for every `j` |
| `gaussEulerPoly`, `gaussLFun` :229, :233 | `(1 − X)(1 − χ₄(p) X)`; `ζ(s) L(s, χ₄)` |
| `gaussLFun_hasProd`, `gaussLFun_hasProd_eulerPoly` :245, :255 | for `Re s > 1`, the Euler product `∏_p (1 − p^{−s})⁻¹ (1 − χ₄(p) p^{−s})⁻¹ = ζ(s) L(s, χ₄)` |
| `charpolyRev_gaussRep`, `charpolyRev_gaussRep_frob` :262, :269 | `det(1 − X · (1 ⊕ χ₄)(σ)) = (1 − X)(1 − χ₄(σ) X)`; at Frobenius at odd `p` it is `gaussEulerPoly p` |
| `gaussEulerPoly_coeff_one`, `gauss_eigen_eq_coeff` :276, :305 | linear coefficient `−(1 + χ₄(p)) = −gaussCount p`; every Hecke eigenvalue of `gaussModuli` is minus it |
| `gaussLFun_zero_strip` :288 | `0 < Re s < 1`, `ζ(s) L(s, χ₄) = 0` ⇒ `Re s = ½` (OpenAI's RH for ζ, `New.grh` for χ₄) |
| `gaussLFun_ne_zero` :300 | `Re s ≥ 1`, `s ≠ 1` ⇒ `ζ(s) L(s, χ₄) ≠ 0` (Mathlib) |
| `exists_prime_liesOver`, `liesOver_iff_minFac`, `primeBelow`, `fiberEquiv` :337–:379 | every finite place of a number field lies over the least prime factor of its norm; the places over `p` are Mathlib's `primesOver (pℤ)` |
| `gauss_splitting` :398 | for `K` with `IsCyclotomicExtension {4} ℚ K`: over `p` there are `g` primes of norm `p^f`, `(g, f) = (1, 1)` at `2`, `(2, 1)` at `p ≡ 1`, `(1, 2)` at `p ≡ 3 mod 4` |
| `prod_primesOver_eq_gaussLocal` :449 | the product over the primes above `p` of `(1 − N P^{−s})⁻¹` is `(1 − p^{−s})⁻¹ (1 − χ₄(p) p^{−s})⁻¹` |
| `dedekindZeta_hasProd_gaussLocal`, `dedekindZeta_eq_gaussLFun` :472, :492 | **`ζ_{ℚ(i)}(s) = ζ(s) L(s, χ₄)` for `Re s > 1`**, Mathlib's `NumberField.dedekindZeta`, any 4th cyclotomic field |
| `dedekindZeta_cyclotomicField_four` :515 | the same for Mathlib's `CyclotomicField 4 ℚ` |
| `gaussLFun_differentiableOn`, `gaussLFun_isDedekindZeta` :497, :502 | `ζ(s) L(s, χ₄)` is holomorphic off `1` and is a continuation of `ζ_{ℚ(i)}` (`FC.ERH.IsDedekindZeta`) |
| `gaussLFun_zero_strip_dedekind`, `gaussLFun_ne_zero_dedekind` :522, :527 | RH and nonvanishing on `Re s ≥ 1` a second way: through `ζ_{ℚ(i)}`, OpenAI's ERH (`fc_of_openai`) and `RH.DedekindLine` |
| `photon_eulerPoly_coeff_one` :547 | the photon's Euler polynomial has linear coefficient `−photonCount n p` |
| `photon_rh` :553 | `n ≥ 2`: zeros of `∏ᵢ ζ(s − photonExps n i)` in `j < Re s < j + 1`, `j ≤ n − 2`, have `Re s = j + ½`; none on `Re s ≥ n − 1` |
| `cycL_d4`, `cycL_e8` :567, :574 | the D4 L-function is `ζ(s) ζ(s − 1)² ζ(s − 2)`; the E8 one `ζ(s) ζ(s − 1) ζ(s − 2) ζ(s − 3)² ζ(s − 4) ζ(s − 5) ζ(s − 6)` |
| `gauss_rung_rh` :594 | ℤ²: shtuka, Frobenius equation, eigenvalue = −coefficient, det at odd `p`, Euler product, `= ζ_{ℚ(i)}`, strip RH, no zero on `Re s ≥ 1` |
| `d4_rung_rh` :619 | D4: the same, Euler product on `Re s > 3`, lines `j + ½` for `j = 0, 1, 2`, no zero on `Re s ≥ 3` |
| `e8_rung_rh` :654 | E8 (every prime, `p = 2` included via `ℓ ≠ p`): Euler product on `Re s > 7`, lines `j + ½` for `j = 0..6`, no zero on `Re s ≥ 7` |
| `photon_rung_rh` :689 | every `k ≥ 1`: photon eigensystem in every `Shtuka k`, its Galois rep, det, Euler product on `Re s > 8k − 1`, lines `j + ½` for `j ≤ 8k − 2`, the zero set off the integers, no zero on `Re s ≥ 8k − 1` |
| `shtuka_rh` :729 | the capstone: `gauss_rung_rh ∧ d4_rung_rh ∧ e8_rung_rh ∧ ∀ k ≥ 1, photon_rung_rh k`, statements written out in full |

The capstone's exact statement is the conjunction of the four rung statements, copied verbatim into `shtuka_rh` (no
`type_of%`), each as in the table above; read it in the file at :729.

## Proved, cited, identified

* **Proved here, no hypothesis.** The Euler product of every rung equals its L-function (Mathlib's `riemannZeta`,
  `DirichletCharacter.LFunction`, as `HasProd`); the Euler polynomial is the Frobenius determinant
  `Matrix.charpolyRev (ρ σ)` of the rung's own representation (`diagCyc`, `gaussRep`), and its linear coefficient is minus
  the Hecke eigenvalue, so the L-function is the shtuka's own, read off the Frobenius equation. `ζ_{ℚ(i)} = ζ · L(χ₄)` on
  `Re s > 1`, from OpenAI's Dedekind Euler product and Mathlib's splitting in cyclotomic fields.
* **Cited (theorems already in the tree).** RH for ζ: OpenAI's `riemannHypothesis`. GRH for χ₄: grh-compact's
  `New.zeros_on_line New.grh`. ERH for `ℚ(i)`: OpenAI's `dedekindZeta_criticalLine` through `RH.ERHBridge.fc_of_openai`.
  Nonvanishing on `Re s ≥ 1`: Mathlib (and `RH.DedekindLine` for the `ζ_{ℚ(i)}` route).
* **Exact scope of the zero statements.** They are about Mathlib's functions, which take junk values at the poles
  (`riemannZeta 1`). The product `∏ⱼ ζ(s − e j)` is a genuine meromorphic function only off the points `e j + 1`;
  `cycL_zeros` is stated off the integers, `cycL_zero_strip` inside open strips (no integers there), so no junk value
  enters. At the integers the product has the poles and the shifted trivial zeros, which can cancel; nothing is claimed
  there.

## Not done, and why

* **`p = 2` for ℤ² as a Frobenius determinant.** The Euler factor at 2 is `1 − 2^{−s}` (`gaussEulerPoly 2 = 1 − X`, since
  `χ₄(2) = 0`) and the identity with `ζ_{ℚ(i)}` covers it, but as a determinant it is the one on the inertia invariants
  of `1 ⊕ χ₄`; the tree's `chi4Gal` comes from the 2-adic cyclotomic character, so the determinant identity is stated
  only at odd `p`. D4, E8 and the photon have it at every prime, through any `ℓ ≠ p`.
* **Rank 16 beyond the photon.** The non-photon eigensystem's representation contains `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³)`, so its
  L-function would contain `L(Δ, s − j)`, `j = 0..3`. RH for `L(Δ, s)` is not in the tree; not claimed (docstring of
  `shtuka_rh`). The photon at rank 16 (`k = 2`) is covered by `photon_rung_rh`.
* **Wiring.** `Vendor.lean`, `dag/STATE.md`, `scripts/intake_modules.tsv` and the other shared files are untouched; the
  parent session adds the import and commits.
