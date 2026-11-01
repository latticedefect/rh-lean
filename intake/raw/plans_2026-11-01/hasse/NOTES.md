# Hasse–Weil bound for y² = f(x) by Stepanov's method (intake, not built)

Tom: "we have the hasse bound stuff done as well", "we haven't fully leveraged the FLT and the finite group work",
"copy and paste and see what needs fixing". Source: the thesis Lean tree `intake/raw/thesis_rh/lean_2/ClassicalRH/`
(in this repo since 14f779d0; its own pin Lean v4.31.0 / Mathlib `fabf563a`, sorry-free), read end to end, copied, and
compiled at **our pin** (Lean v4.33.1 / Mathlib `0df444a3`). Statements verbatim; only the proofs the version drift broke
were edited (22 sites, listed below). `import Mathlib` kept (intake, not a Solution).

## Files and module layout
Laid out at the pin as modules `Plans.Nov01.<Stem>` (the flat layout of the unit-16 `Plans.Oct31.*` and the stitch
`Plans.Nov01.Stitch` intakes): `import ClassicalRH.RHCurves.X` / `import ClassicalRH.X` → `import Plans.Nov01.X`.
Compiled one file at a time in dependency order with `lake env lean -o` (rh-lean's packages on `LEAN_PATH`, plus a
gitignored olean directory `.lake/hasse/build` for the `Plans.Nov01.*` modules); every file 0 errors.

| File | From | Headline |
|---|---|---|
| `HasseDerivatives.lean` | `RHCurves/` | Hasse–Leibniz for products, `(X-a)^r`, `g^(r-k) ∣ D^k(f g^r)` with degree bound, `hasse_divisibility` |
| `StepanovAuxiliary.lean` | `RHCurves/` | `auxiliary_derivatives`, `hasseDerivOp_mul_Xqpow` (D^k commutes with X^{jq}, k < q), `stepanov_form` |
| `StepanovNonSquare.lean` | `RHCurves/` | `stepanov_nonzero`: the auxiliary polynomial vanishes only trivially when f is not a square over the algebraic closure |
| `StepanovDegreeBounds.lean` | `RHCurves/` | `stepanov_polynomial_natDegree_le` |
| `StepanovVanishing.lean` | `RHCurves/` | vanishing to order ℓ at roots of f and on {f(x)^c = a} |
| `StepanovSystem.lean` | `RHCurves/` | the linear system has a nonzero solution (dimension count), `stepanov_constructed_nonzero` |
| `StepanovPolynomial.lean` | `RHCurves/` | `stepanov_polynomial`: r ≠ 0, deg r < mq + ℓq/2 + ℓ²m, vanishing to order ℓ on S_a |
| `RiemannHypothesisHEC.lean` | `RHCurves/` | `riemann_hypothesis_hec`: \|q − #{y² = f(x)}\| < 5·deg f·√q for deg f ≥ 3, f not a square over the algebraic closure, q > 6 deg f (in char 2 the count is exactly q) |
| `RamanujanBound.lean` | top level | `ihara_discriminant_nonpos` (\|λ\| ≤ 2√2 ⇒ λ² − 8 ≤ 0) |
| `IharaZeros.lean` | top level | `ihara_substitution`, `vieta_product_of_roots`, `cuspidal_on_critical_circle`, `cuspidal_nonvanishing_inside` (λ² ≤ 4q ⇒ qu² − λu + 1 ≠ 0 for ‖u‖ < 1/√q) |
| `WardIdentity.lean` | top level | `row_sum_eigenvector`, `brandt_row_sum` |
| `SigmaLocalization.lean` | top level | `sigma_localization`: L(σ₁, s) = ζ(s) ζ(s − 1) for Re s > 2 |

## Axioms (scratch `#print axioms` at the pin, as printed)
```
'riemann_hypothesis_hec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.Ihara.cuspidal_nonvanishing_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.Ihara.cuspidal_on_critical_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.Ramanujan.ihara_discriminant_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.Ward.row_sum_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.SigmaLocalization.sigma_localization' depends on axioms: [propext, Classical.choice, Quot.sound]
'stepanov_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
```
(`RiemannHypothesisHEC.lean` keeps the source's closing `#print axioms riemann_hypothesis_hec`.)

## Fixes for the pin (old → new, one per site)
Causes: at our Mathlib `Finset.antidiagonal` / `Finset.mem_antidiagonal` name the PWO-set antidiagonal (the
`HasAntidiagonal` ones are reached as `Finset.HasAntidiagonal.*`); `Finset.filter_card_add_filter_neg_card_eq_card` is
gone (`Finset.card_filter_add_card_filter_not`, same arguments); `simp` no longer closes `⊥ ≤ some _` after the `WithBot`
recursor; `LinearEquiv.ofInjective_symm_apply` is no longer reached by `simp`, and the definitional unfolding step is
`rfl`; `simp` with the set `S_a` unfolded no longer sees through the `Finset.filter` membership, so the filter is
simplified first.
- `HasseDerivatives.lean:80`: `∑ p ∈ Finset.antidiagonal k,` → `∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,`
- `HasseDerivatives.lean:91`: `∑ p ∈ Finset.antidiagonal k,` → `∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,`
- `HasseDerivatives.lean:103`: `∑ p ∈ Finset.antidiagonal k,` → `∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,`
- `HasseDerivatives.lean:112`: `(↑(Finset.antidiagonal k) : Set (ℕ × ℕ)).PairwiseDisjoint t := by` → `(↑(Finset.HasAntidiagonal.antidiagonal k) : Set (ℕ × ℕ)).PairwiseDisjoint t := by`
- `HasseDerivatives.lean:117-118`: `∑ j ∈ (Finset.antidiagonal k).biUnion t, w j = ∑ p ∈ Finset.antidiagonal k,` → `∑ j ∈ (Finset.HasAntidiagonal.antidiagonal k).biUnion t, w j = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,`
- `HasseDerivatives.lean:122`: `(s := Finset.antidiagonal k)` → `(s := Finset.HasAntidiagonal.antidiagonal k)`
- `HasseDerivatives.lean:127`: `u.piAntidiag k = (Finset.antidiagonal k).biUnion t := by` → `u.piAntidiag k = (Finset.HasAntidiagonal.antidiagonal k).biUnion t := by`
- `HasseDerivatives.lean:132`: `∀ p ∈ Finset.antidiagonal k,` → `∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,`
- `HasseDerivatives.lean:197`: `∑ p ∈ Finset.antidiagonal k,` → `∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,`
- `HasseDerivatives.lean:362`: `Finset.filter_card_add_filter_neg_card_eq_card` → `Finset.card_filter_add_card_filter_not`
- `HasseDerivatives.lean:408`: `∑ p ∈ Finset.antidiagonal k,` → `∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,`
- `HasseDerivatives.lean:414`: `simpa [Finset.mem_antidiagonal.1 hp] using this` → `simpa [Finset.HasAntidiagonal.mem_antidiagonal.1 hp] using this`
- `StepanovAuxiliary.lean:93`: `| coe _ => simp [Ftrunc]` → `| coe _ => exact bot_le`
- `StepanovAuxiliary.lean:228`: `∑ p ∈ Finset.antidiagonal (Nat.succ k'),` → `∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Nat.succ k'),`
- `StepanovAuxiliary.lean:237`: `∑ p ∈ Finset.antidiagonal (Nat.succ k'),` → `∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Nat.succ k'),`
- `StepanovAuxiliary.lean:244`: `∑ p ∈ Finset.antidiagonal (Nat.succ k'),` → `∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Nat.succ k'),`
- `StepanovAuxiliary.lean:256`: `· exact Finset.mem_antidiagonal.mpr (by simp)` → `· exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)`
- `StepanovAuxiliary.lean:262`: `Finset.mem_antidiagonal.mp hp_mem` → `Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem`
- `StepanovSystem.lean:701-704`: `simp only [stepanovHasseQuotMap, hz, g, numMap, polyMulRightLinear, LinearMap.comp_apply, polyDivRightLinear, LinearMap.codRestrict, LinearMap.coe_mk, AddHom.coe_mk] congr 2` → `rfl`
- `StepanovSystem.lean:706`: `simp [polyDivRightLinear]` → `exact LinearEquiv.ofInjective_symm_apply _ z`
- `RiemannHypothesisHEC.lean:143`: `exact_mod_cast Fintype.card_ofFinset Sfin (fun x => by simp [Sfin, S_a])` → `exact_mod_cast Fintype.card_ofFinset Sfin (fun x => by simp [Sfin])`
- `RiemannHypothesisHEC.lean:515`: `simp [N1, Sn1, S_a]` → `simp [N1, Sn1]; simp [S_a]`

The import lines (9, respelled as above) are not counted. Remaining warnings are linter/deprecation only
(`push_neg`, `Polynomial.eval_finset_sum`, `Set.mem_setOf_eq`, unused simp args, `haveI`).

## Not ported
- `EichlerSelberg.lean`, `Axioms.lean`: contain `axiom` (forbidden); the "lift to ζ" axiom in `Axioms.lean` is RH itself.
- `ClassicalRH.lean` (re-exports `Axioms.classical_riemann_hypothesis`), `ShedPositivity.lean`: not in the brief.
- Note: `RamanujanBound.lean`'s module docstring contains the word "axiom" in prose ("not as an axiom"), kept verbatim;
  `forbidden-scan` does not scan `intake/`, but a move to `Vendor/` would need that comment reworded.
