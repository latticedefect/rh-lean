# V202 actual polynomial operator separator

Author candidate, awaiting root all-constant audit and fresh independent review.
All three mathematical modules pass Lean 4.28.0 at default limits in the pinned
offline image. Final author evidence is `.build/v202-author-iter06/BUILD_RESULT.json`;
each source, object and compiler log is hashed there. All final logs are empty.
No admissions, custom axioms, native shortcuts, raised limits, or shell-enumeration
certificates are introduced. Canonical proof status is not promoted by this note.

## Exact objects and argument

`witnessA` and `witnessB` belong to the original complete `ShellIndex 2`.
Their physical `k/12` coordinates are respectively
`[0,1,0,0,0,0,0,0]` and `[1,0,0,0,1,0,0,0]`. The first uses the original
`frameAxisCoeff 5`; the second uses the existing original `history12 0`.
`witnessY : ClockSphere` is the actual metric-sphere point obtained by weighing
`witnessRaw = [-5/7,0,0,2/7,0,0,0,0]`, whose weighted norm square is one.

The literal original ordered map `V158.returnMap 2 _ witnessA witnessB` sends
this input to physical coordinates `[0,-5/14,2/7,0,0,-5/14,-2/7,0]`.
No reassociation is used. Define

```text
ell(v) = (-40/7)*v5 + (48/7)*v6
       = 8*(star v (octConj witnessRaw))5
F(v) = product_{k in Int.Icc(-5,5)} (ell(v)-k)^2.
```

`separatorPolynomial` is an explicit `MvPolynomial (Fin 8) ℝ` whose evaluation
is `F`. The proved degree bound is `totalDegree <= 22`; no equality-of-degree
theorem is asserted. Nonnegativity holds at every physical real vector, and
both raw and sphere-restricted continuity are proved.

For every original `c : ShellIndex 4`, its physical single output at `witnessY`
has `ell = integerFrame d 0` for an actual original lattice coefficient vector
`d`. The original frame identity bounds its square by 32, so this integer lies
in `[-5,5]`. Hence `F` vanishes on every such output. By contrast, the ordered
witness pair has `ell = 4/49`, which differs from every integer, so `F > 0`.
Every other term in the full ordered shell-two sum is nonnegative.

## Exact endpoint types

All constants below are in `DesertOctavian.V202`.

```lean
wordSum (f : ClockSphere → ℝ) (y : ClockSphere) : ℝ :=
  ∑ a : ShellIndex 2, ∑ b : ShellIndex 2,
    f (V158.returnMap 2 (by omega) a b y)

weightedSingleSum (w : ShellIndex 4 → ℝ) (f : ClockSphere → ℝ)
    (y : ClockSphere) : ℝ :=
  ∑ c : ShellIndex 4, w c * f (V158.shellMap 4 (by omega) c y)

wordSum_separator_pos : 0 < wordSum sphereSeparator witnessY

weightedSingleSum_separator_zero (w : ShellIndex 4 → ℝ) :
  weightedSingleSum w sphereSeparator witnessY = 0

wordSum_separator_ne (w : ShellIndex 4 → ℝ) :
  wordSum sphereSeparator witnessY ≠ weightedSingleSum w sphereSeparator witnessY

no_weighted_single_polynomial_representation :
  ¬ ∃ w : ShellIndex 4 → ℝ,
    ∀ (P : MvPolynomial (Fin 8) ℝ) (y : ClockSphere),
      wordSum (fun z => MvPolynomial.eval (unweigh z) P) y =
        weightedSingleSum w (fun z => MvPolynomial.eval (unweigh z) P) y
```

The separate `wordAverage` multiplies the full sum by the strictly positive
`(Fintype.card (ShellIndex 2) : ℝ)^(-2)`. Its strict-positive, arbitrary-weight
inequality and all-polynomial nonrepresentation versions are also proved.
This is the probability average, **not** the mixed-reader or collision
normalization in V176. Arbitrary real weights suffice for the selected scope;
no complex-weight theorem is asserted.

## Proof dependencies and evidence

The three-module chain is `PrimeSquareWitness` → `PrimeSquareSeparator` →
`PrimeSquareOperator`. Original suppliers include `HistoryMaps`, `IntegerFrame`,
`HistoryWitness`, `ProfileCongruence`, `physicalVec_norm_shell`,
`integerFrame_reconstruction` and `integerFrame_sum_sq`. Standard polynomial,
finite-sum, continuity and arithmetic proof infrastructure is used. The external
Python witness suggested the construction; no Python result is a hypothesis
or kernel certificate for any theorem.

Final source SHA256 values:

```text
PrimeSquareWitness.lean   0f3d0afb7539b9da9c40fcb839e040c18c7ab3d44094a3c86749e9b749deb26b
PrimeSquareSeparator.lean 4e43a183ee02d43e767185a0a7f1fdad9ac5b0d6e48a1c5d20a82da0f4a48f80
PrimeSquareOperator.lean  849648e45286eb09c686679cc12de9ee806ae1f0a0ffa942d314272934b3a54e
```

The image is `sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
The root-owned iteration builder verifies all 251 baseline source/object/log
identities and the compiler identity before compiling. Iteration 06 built all
three modules fresh, without reuse. Root's genuine four-target checker adds
the compiled-type/dependency/axiom audit; that audit and independent review are
still required before acceptance.

Material failed sources and compiler logs are retained under ignored
`.build/v202-author-iter01` through `iter04`. Iteration 01 exposed shell
unfolding depth and coordinate simplification failures; local shell opacity
and explicit finite-vector simplification resolved these without raising any
limit. Iteration 02 retained the residual coordinate simplifier failures.
Iteration 03 proved the witness and exposed degree-constant and continuity
elaboration failures. Iteration 04 narrowed the issue to Euclidean projection
continuity. Iteration 05 passed all modules with two harmless unused-simp
warnings; iteration 06 removes those warnings and passes cleanly.

## Scope boundary and next action

This is a complete-operator obstruction for **all coordinate-polynomial
observables**. It does not prove that a representation fails when tested only
on the natural `sphereClock` family, does not establish full-shell absence of
the maximum of that natural clock/profile, and does not rule out every
possible prime-power or height recurrence. It provides no signed mixed-reader
lower bound, signed same-height estimate, or RH implication. Proved actual
height and the accepted original uniform H-G transfer are unchanged.

No author jobs remain. The mathematical sources are frozen at the hashes above.
Next: root runs its genuine four-target build and all-constant transitive axiom
audit, freezes evidence, and dispatches fresh intended-object review. Only root
and coordinator decide subsequent registration or research scope.
