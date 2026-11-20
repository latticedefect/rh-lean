# real_zeros: the upper one-sided Landau step needs no real-zero hypothesis

`UpperLandau.lean` (namespace `RH.UpperLandau`, imports `Vendor.Whole.Nov20.GzDoor` only). It compiles with
`lake env lean` with no errors or warnings. `#print axioms` for all five theorems gives `[propext, Classical.choice, Quot.sound]`
(`scratch/axioms.out`, from the scratch copy `scratch/UpperLandau_axioms.lean`).

## What is proved
- `tailMellin_real_nonneg`: if `h ≥ 0` on `x > 1`, then at real `t` the value `tailMellin h t` is a real number `v ≥ 0`.
  This holds whether or not the integral converges.
- `landau_core_Z_pos`: the hypotheses of `landau_core_Z`, except that the real nonvanishing of `D·Z` is asked only right
  of a chosen `b₀ ≥ ½ + ε`. The conclusion is `T` holomorphic on `Re s > b₀`, the relation `(s−b)DZT = CDZ − σ(s−b)R` there,
  and `T t = v ≥ 0` (real) at every real `t > b₀`. The proof is `landau_core_Z`'s, calling the sealed Landau lemma
  `nonnegative_mellin_integrable_of_entire_relation_vendored` with `b := b₀`. That lemma already takes any `b`, and it asks
  `P ≠ 0` only at real points `> b`, so it hides neither (a) nor (b). (a) is its `b` parameter. (b) is the integral itself,
  `tailMellin_logPow_real_vendored` with `n = 0`.
- `real_zero_free_of_upper`: the requested statement, verbatim, with no extra hypotheses. `Z`, `E` do not need to be real on
  the real axis because the proof only takes real parts. Proof: `t*` is the largest zero in `[t₀, 1]` (a compact set, so
  `sSup` is attained). Landau's step is continued to `t*`. Write `Z = (s−t*)^(m+1) g` with `g(t*) ≠ 0`
  (`AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`; `Z ≢ 0` because `Z 1 ≠ 0`). For real `t ↓ t*` this gives
  `(t−b)(m+1 + (t−t*) Re g′/g) = (t−t*)((t−b)t(t−1)v − Ct(t−1) + (t−b) Re E)`. As `t ↓ t*` the left side tends to
  `(t*−b)(m+1) > 0`. On the right, the `v` term is `≤ 0` because `t(t−1) < 0` and `v ≥ 0`, and the remaining terms tend to 0.
  That is a contradiction.
- `ne_zero_of_upper`: under the same hypotheses, `Z s ≠ 0` on `Re s > ½ + ε`. It feeds `real_zero_free_of_upper` into
  `landau_core_Z_pos` with `b₀ = ½ + ε`, then runs the ODE step: `Z′ = qZ` with `q = K/(s−b)`, then
  `eventually_eq_zero_of_deriv_eq_mul`. Because the multiplier of `Z′` is `(s−b)`, there is no `N ≠ 0` side condition.
- `riemannHypothesis_of_Gz_upper`: the `σ = 1` case of `RH.GzDoor.riemannHypothesis_of_Gz_bound`, proved through
  `ne_zero_of_upper` with `Z = zetaReg`, `E = (1+γ)s − 1`, `R = Rg`, `r = rG`. Of ζ it asks only
  `zetaReg_ne_zero_of_one_le_re`. A traversal of its constant closure (`scratch/UpperLandau_deps.lean`,
  `scratch/deps.out`) shows it does not use `RH.Shot.riemannZeta_ne_zero_of_real`,
  `RH.OneSided.zetaReg_ne_zero_of_real_vendored` or `landau_core_vendored`. It does use the sealed Landau lemma.

## The mathematics in the brief
Correct as stated. One refinement: no realness of `Z` or `E` is needed, only real parts. The lower-bound sign keeps the
hypothesis: with `σ = −1` the `v` term changes sign and the contradiction is lost.

## How the outside tree handles real zeros
`Formalism.HC.Landau.landau_entire` (`Landau.lean`, line 115) asks `P ≠ 0` only on `Re s ≥ 1`. It runs the same argument
inside the proof (`hreal`, lines ~156–252):
1. It takes `β = sSup (Icc β0 1 ∩ P⁻¹{0})`.
2. It calls its Landau lemma (`landauEq`) with continuation only down to `β` (their `lan β`).
3. It reads the transform at real `σ > β` as `∫ H x x^(−σ−1) ≥ 0` (`integral_real'`).
4. Its `logDerivResidue'` gives `(s−β)P′/P → m` (the order). Since `β(β−1) < 0`, `(σ−β)Φ(σ)` tends to `m/(β(β−1)) < 0`.
   That contradicts `≥ 0`.

Our version substitutes the factorisation `Z = (s−t*)^(m+1) g` for their residue lemma, and the sealed V305 Landau lemma for
their `landauEq`.

## Not done
- Nothing is sealed or wired into `dag/`. No door in `Vendor/` applies these yet. The Gz door here is a second proof of the
  `σ = 1` case of a sealed door, not a new route.
- `GenDoor.ne_zero_of_oneSided_dilAvgPGenZ` (`hreal` for `L(χ)`) is not restated. That would need its relation in the
  `(s−1)R = −Z′ + EZ`, `s·Z·T = R` shape, and that has not been checked against that file.
