# Next swing: Fourier/finite-Born transfer audit — 2026-09-06

Read-only source audit apart from this requested note. No Lean, Lake, MCP,
Sage, build, or external subprocess computation was run. RH remains unproved.

## Result

The strongest surviving finite construction is the **Fourier-sampled quadratic
form**, after a normalization and spectral-measure repair. Its positivity and
quadratic degree are genuine. The current transfer is not a theorem: it is the
axiom `FiniteBornPositivity.scaffold_born_tower_transfer`, and its conclusion is
already enough to imply RH. The existing Kesten--McKay interface cannot supply
that axiom as written because it has a `2*pi` mass-normalization mismatch, and
even after that correction its compact Satake measure is not identified with
the zeta-zero measure.

Directly replacing the point samples in `cCoef` by autocorrelation samples does
not repair the trace-square witness. It changes its degree from quadratic to
quartic. Autocorrelation is useful instead through the already-proved
Wiener--Khinchin identity: a **linear functional of autocorrelation** is the
same quadratic data as a sum of Fourier squares. A new positive trace/kernel
identity would still be required to connect that data to the Weil form.

## What exists in Lean

* `RiemannHypothesis/FiniteBornPositivity.lean:140-166` defines
  `satakeAngle q t = arccos(t/(2*sqrt q))` and proves reconstruction only from
  `q>0` and `t^2 <= 4q`.
* `FiniteBornPositivity.lean:170-197` defines
  `finiteZeroSide g theta = 2 * sum_i (cosTransform g (theta i))^2`, proves
  `finiteZeroSide_nonneg`, specializes it to a `BrandtLevel` as `bornWitness`,
  and proves `bornWitness_nonneg` with no spectral or RH hypothesis.
* `FiniteBornPositivity.lean:245-268` proves fidelity only for the fixed
  15-dimensional level 167 spectrum, and that statement inherits the
  computation-grade sharp Ramanujan certificate described in that file. It is
  not used by the generic positivity theorem or by the transfer chain.
* `FiniteBornPositivity.lean:272-285` declares the missing supplier as the axiom
  `scaffold_born_tower_transfer`:

  ```lean
  forall x, bathtubThreshold <= x -> forall g, IsWindow x g ->
    exists bl : Nat -> BrandtLevel,
      Tendsto (fun N => bornWitness (bl N) g) atTop (nhds (weilForm x g))
  ```

  `towerLimitIdentity_of_born_scaffold` and `rh_of_born_scaffold` consume it at
  lines 287-314. Thus the open content is the whole finite-to-Weil transfer,
  not finite positivity.
* `RiemannHypothesis/BrandtTowerWitness.lean:178-195` shows why no arithmetic
  tower is present in that type: `BrandtLevel` stores an arbitrary dimension,
  level label, Hermitian matrix family, photon value/vector, and only the
  `Tm 2` Ward equation. It has no dimension-growth law, fixed Hecke prime,
  Ramanujan bound, trace formula, compatibility between levels, weights, or
  relation to zeta zeros.
* `RiemannHypothesis/TowerLimitClosed.lean:150-181` proves
  `towerLimitIdentity_iff`: existence of an arbitrary nonnegative convergent
  sequence is exactly Weil nonnegativity. At lines 304-347 its honest zeta
  version, `AtomicZeroSide`, requires critical-line ordinates and convergence
  of their Fourier-square partial sums to `weilForm`; `atomic_zero_side` is
  still `sorry` at lines 412-418.
* `RiemannHypothesis/ZeroSideForm.lean:87-115` gives the unconditional explicit
  formula `zeroForm_eq_weilForm`, with the actual `XiZeros` and multiplicities.
  Turning each term into a real square uses RH explicitly in
  `zeroForm_term_nonneg_of_rh` and `zeroForm_nonneg_of_rh` at lines 359-385.
  Off-line Mellin values are complex products, so the finite real-square
  formula is not already the zeta zero side.
* `RiemannHypothesis/TheSwing.lean:507-529` proves the exact bridge
  `cosTransform_autocorr`: on windows,
  `cosTransform (autocorr g) tau = cosTransform g tau ^ 2`.
  `TheSwing.lean:569-658` supplies Fourier inversion and Plancherel. Hence the
  Fourier-square witness can equivalently be viewed as a linear functional of
  `autocorr g`, without changing its quadratic degree.
* `RiemannHypothesis/Target.lean:93-115` proves
  `weilForm_smul`: `W_x(tg)=t^2 W_x(g)`. The proof contains the corresponding
  linear scaling of `cosTransform` and quadratic scaling of `autocorr`.
* `RiemannHypothesis/WidthInduction.lean:66-72` defines `StepCondition`. It
  needs flank positivity and Cauchy--Schwarz for the **Weil** polarized cross
  term. `FlankStep.lean:147-172` consumes precisely those facts. A finite Born
  form supplies its own Cauchy--Schwarz inequality, but it supplies the Weil
  one only after a common, bilinear-compatible transfer has been proved.
  The present transfer axiom chooses a new tower after `g` is given, so it
  cannot polarize one shared tower across `g`, `h`, and `g+h`.

## Degree audit

The current `cCoef` is linear in `g` (`BrandtTowerWitness.lean:199-212`). Thus
`Zmat` and `eCoef` are linear, and the trace-square definition of `Q5` at lines
220-227 is quadratic, matching `weilForm_smul`.

For the tempting replacement

```text
cAuto(g,m) = Lambda(m) / sqrt(m) * autocorr(g, log m),
```

one has `cAuto(tg,m)=t^2*cAuto(g,m)`. Consequently `ZAuto` and `eAuto` are
quadratic, while the existing `Tr(ZAuto^2)-eAuto^2` is quartic. If a fixed
carrier were claimed to satisfy

```text
QAuto(g) + S(g) = W(g)
```

for all scalar multiples, with the explicit arch/pole correction `S` quadratic,
then the equations at `g` and `2g` give `Q+S=W` and `16Q+4S=4W`, hence `Q=0`.
This rules out a nonzero direct autocorrelation substitution in that exact
trace-square architecture. It does not rule out a linear functional of
autocorrelation, a scale-normalized nonlinear construction, or a tower chosen
separately for every scaled window. Any such alternative needs its own
well-defined identity and positivity proof.

Fourier sampling has the correct degree: `cosTransform` is linear and its
square is quadratic. The missing project lemmas
`finiteZeroSide_smul` and `bornWitness_smul` would be routine consequences,
but degree matching alone supplies no spectral transfer.

## The Kesten--McKay route has two distinct gaps

`ClassicalRH/KestenMcKay.lean:68-75` defines `SerreWeakConvergence` using the
normalized empirical average

```text
(1/n(p)) * sum_j f(lambda_pj/sqrt(q))
```

but its limiting density is `kmDensity(q,x*sqrt(q))*sqrt(q)` with no
`1/(2*pi)`. The same source states at lines 681-682 that `kmDensity` integrates
to `2*pi`; this agrees with the displayed density at lines 30-33, which is the
usual probability density with its `1/(2*pi)` factor omitted. Taking `f=1`
therefore makes the left side identically `1` (when `n(p)>0`) and the proposed
limit `2*pi`. Thus `SerreWeakConvergence` is mathematically uninhabitable for a
nonempty empirical system as presently normalized. Its `sqrt(q)` Jacobian is
correct; the missing factor is `1/(2*pi)`.

After repairing that factor, applying weak convergence to

```text
f_g(y) = 2 * cosTransform(g, arccos(y/2))^2
```

would give a legitimate theorem for the **normalized** Born average. This is
a compact Satake-angle functional on `[0,pi]`. It is not the zeta zero-side
functional. `KMLogPotentialProved.km_log_potential_formula_proved` at
`ClassicalRH/KMLogPotentialProved.lean:1153-1292` and its conditional-angle
positivity consumer at lines 1297-1312 concern a logarithmic potential; they
do not identify the Satake empirical measure with `XiZeros`, provide zeta
ordinate scaling, or prove a Weil quadratic-form identity.

There is also a normalization mismatch inside the finite-Born scaffold.
`bornWitness` is the unweighted, unnormalized sum over `bl.dim`, whereas
Kesten--McKay convergence controls `1/dim` times an empirical sum. Every
`satakeAngle` lies in `[0,pi]` because it is an `arccos`, including clipped
non-Ramanujan and photon values. For a nonnegative narrow smooth bump whose
support lies in `[-1/4,1/4]`, its cosine transform has a uniform positive lower
bound on `[0,pi]`. Hence

```text
bornWitness(bl,g) >= 2 * bl.dim * delta^2.
```

Along any genuine tower with `bl.dim -> infinity`, the current unnormalized
witness diverges instead of tending to the finite number `weilForm x g`.
The existing scaffold evades this test only because `BrandtLevel` asserts no
dimension growth and its existential tower may depend on the individual
window. Natural vertical Brandt towers therefore require at least a `1/dim`
normalization (and probably nonuniform multiplicity/Plancherel weights) before
a transfer statement is plausible.

## Exact missing supplier

The noncircular target is an explicit arithmetic tower and a positive
spectral-measure identity, with all normalizations exposed. Schematically it
must specify levels, scales `a_N`, and positive weights `w_Ni`, then prove for
one tower shared across the required class of windows

```text
sum_i w_Ni * cosTransform(g, a_N * theta_Ni)^2
  --> zeroForm(g) = weilForm(x,g).
```

The equality on the right is already `zeroForm_eq_weilForm`; the new content
is convergence of the finite spectral measures to the zeta zero divisor (or
an equally strong trace-formula identity). Local Satake angles are bounded,
so unbounded zeta ordinates require an explicit scale and multiplicities.
Positive weights would immediately turn this all-window limit into Weil
nonnegativity and RH. It cannot be imported as routine Kesten--McKay
equidistribution: that theorem has a different compact limiting measure and,
in this tree, is only a hypothesis-shaped `Prop` even before the normalization
defect above.

## Bounded next test

The most useful falsifiable theorem to implement next is the normalization
test, without asserting any transfer:

1. Prove `satakeAngle_mem_Icc : satakeAngle q t in Icc 0 pi`.
2. Prove a generic lower bound
   `bornWitness bl g >= 2 * bl.dim * delta^2` from
   `0 < delta` and
   `forall theta in Icc 0 pi, delta <= cosTransform g theta`.
3. Deduce that if `(bl N).dim -> infinity`, then
   `bornWitness (bl N) g -> infinity`, and in particular it cannot converge to
   any finite `weilForm x g`.

The generic part is small and uses only finite sums and `arccos` bounds. A
second, separable lemma can instantiate `g` with a standard narrow
`ContDiffBump`. This test does not assume RH and does not reject a normalized
or rescaled Fourier tower. It tells the next construction exactly which
normalization must change before any expensive transfer work is attempted.

As a cheaper companion test, formalize the autocorrelation degree calculation
for a local `cAuto/ZAuto/QAuto`: `QAuto(tg)=t^4 QAuto(g)`, followed by the
fixed-carrier incompatibility with a quadratic correction. That theorem would
rule out only the direct substitution and should not be phrased as an
obstruction to arbitrary nonlinear encodings.
