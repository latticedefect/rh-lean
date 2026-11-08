# Existing subdimensional sign proofs: correction and reuse map

Reconciled 2026-10-29 PDT after the owner's correction: “we already did a
whole lean on sign at the subdimensional level.” The owner is right.
The current coordination inventory had omitted several substantial existing
Lean developments. An open final weighted inequality must not be described
as an absence of subdimensional sign proofs.

This is a focused source and saved-build reconciliation, not a new discovery,
new mathematical proof or fresh Lean compilation. Prior sources and validated
snapshots are unchanged. Paths below are relative to `research/`.

## 1. Half-dimensional sign family and the actual prime clock

Source: `lean-generations-2026-10-26/Generations/HalfFamily.lean`.
The definitions of the prime weights and magnetization are in `Gate.lean:27–41`.
For every natural cutoff N and real height t, let k be the number of primes
through N, and let Hε be `halfMag N t ε`, the sum of the signed half-clocks
with amplitudes sqrt(log p / sqrt p). Lean already proves:

| Declaration and source line | Exact established content |
| --- | --- |
| `sign_sum_mul`, 77 | For arbitrary complex vectors on a finite index set, summing over every sign choice cancels all cross-index terms exactly. |
| `magnet_eq_family`, 134 | `2^k * magnet N t = Re (sum ε, Hε^2)`. |
| `fullW_eq_family`, 146 | `2^k * fullW N = sum ε, normSq Hε`. |
| `sineMass_eq_family`, 168 | `2^k * sineMass N t = sum ε, (Im Hε)^2`. |
| `halfEuler_mul_opposite`, 223 | Every finite sign-twisted half Euler product multiplied by its opposite equals the full finite Euler product. |
| `integer_parseval`, 292 | Exact decomposition by factorization parity on a finite set S; for a set of primes these are the squarefree sign kernels. |
| `family_avg_squares`, 321 | The full sign-family sum keeps exactly squares. |
| `rs_sum_is_family_avg`, 376 | Exact quarter-power sign-family sum equals `2^k` times the half-power sum through `Nat.sqrt N`. |

These are universal finite-sum identities proved in Lean, including their
height dependence. “Average” here means an exact sum over the entire finite
family divided by its cardinality; it is not a sampled or statistical proof.
The Riemann–Siegel terminology in comments does not itself add a proved
functional-equation remainder estimate to the finite-sum theorem.

`Generations.magnet_le_iff_sineMass_ge` (`Gate.lean:52`) already proves

    magnet N t <= B  iff  (fullW N - B)/2 <= sineMass N t.

Thus the quantitative task, if this route is used, is a sufficient lower
bound on this exact family's imaginary-part square sum. The family identity,
its relation to height, and the equivalent sine-floor formulation are already
available and must not be rediscovered. `Generations.qal_rankin_range`
(`HalfDimension.lean:169`) also gives an upper bound in its explicitly stated
Rankin range; its premise is not an unrestricted desert estimate.

## 2. Desert signs, squarefree kernels and the shortened cutoff

Source: `lean-generations-2026-10-26/Generations/PartialFamily.lean`.
These statements apply to every finite set D of primes, every natural N, and
(where present) every complex w and every sign choice on D.
The partial member retains precisely the integers `1 <= n <= N` whose prime
exponents outside D are all even (`partialMember`, lines 52–54). The following
fiber statement is about that retained set.

* `partial_fiber`, line 59: a fixed desert kernel q_T has exactly the integer
  fiber `q_T * m^2`, with `1 <= m <= Nat.sqrt (N / q_T)`.
* `partial_family_walsh`, line 135: every partial sign-family member is the
  exact sum over T of its Walsh sign times
  `q_T^(-w) * sum_{m<=sqrt(N/q_T)} m^(-2w)`.
* `partial_family_sq`, line 179: its square sum separates exactly by kernel.
* `partial_family_opposite`, line 187: opposite families pair with the
  kernel sign `(-1)^T.card`, retaining those same shortened integer sums.
* `cpow_quarter_half`, line 205: the quarter-power kernel factor separates
  into its size and actual half-height clock.

The desert-sign/cut coupling is already formalized. A proposed next task
must start from this coupling rather than announce its existence as new.

## 3. Octet sign law and signed quarter/eighth junction

`lean-generations-2026-10-26/Generations/SignRule.lean:55` proves
`Generations.octSign_assoc` for all x,y,z in `(ZMod 2)^3`:

    sign(x,y) sign(x+y,z)
      = (-1)^det(x,y,z) sign(y,z) sign(x,y+z).

The same file proves the square, anticommutation, multiplication-table,
composition-norm, alternativity and character-grading identities.
`Cayley24.lean:217` connects the explicit Cayley form to the octet sign table.
This is an established arithmetic sign law, distinct from the parity of a
permutation. Do not repeat the failed permutation-sign associativity test.

`novel-V110-desert-2026-10-29/dimensions/RootJunction.lean` proves:

* `junction_identity`, line 10: the quartic norm reconstruction includes the
  signed term `48*n*b*c*d`, equivalently `(4*n/3)*C` for `C=36*b*c*d`.
* `orientation_flip`, line 18: flipping b changes the quartic norm by
  `96*n*b*c*d`.
* `scaled_norm_jump`, line 24: nine times that difference is `24*n*C`.
* `paired_witness`, line 30: the two rational witnesses have the same three
  quarter-level values but field norms `241/9` and `457/9`.

V110 `TransportCertificates.lean:18–25` proves actual octavian lattice
membership and field-modulus values for these witnesses. The universal
rational identities do not by themselves prove every proposed lattice
integrality/descent statement. `AngularKernel.lean` supplies further proved
alternating and Plücker algebra; its shell-operator identification is not a
premise-free consequence of that file.

## 4. Saved proof evidence and independent scope review

Root and the formalization reviewer checked that the complete current bodies
(after removing import lines) of Gate, HalfFamily, PartialFamily, SignRule,
Cayley24, HalfDimension and VanishingParity occur unchanged in the saved
merged `lean-generations-2026-10-26/Generations.lean`.
The saved `scratch/full_build.log` has 739 named standard-axiom audit entries,
including the declarations above; no error/warning diagnostics or
nonstandard audited axioms occur. `Generations/Audit.lean` contains the audit
commands. The original components use the project's merged build context;
they are not all standalone modules merely because they say `import Mathlib`.

Likewise, the V110 RootJunction, SubdimensionBounds, TransportCertificates
and AngularKernel component bodies occur unchanged in its saved
`certificate_bundle.lean`. Its `lean_check.log` contains 20 named audits,
only the permitted `propext`, `Classical.choice`, `Quot.sound`, and no
error/warning diagnostics. The original report records Lean 4.28 validation.

Independent source/scope review: `/root/desert_norm_transfer` and
`/root/desert_signed_discovery`; root independently inspected the main
statements, compared the above bodies with the saved combined sources, and
checked the saved audit logs. This reuses legacy build evidence and does not
claim a fresh build or a newly created historical build manifest.
The formalization reviewer also checked this map itself; its requested domain
clarification for the partial-family fiber has been incorporated.

These results were already recorded in `HALF-POWER-MAP.md:91–103`,
`OBLIGATIONS.md:5234–5250,5399`, and the recent V110–V112 audit.
The omission was in the compact current coordination inventory.

## 5. Precise boundary and continuation

The proved `magnet` is the untapered prime sum with weights `log p/sqrt p`.
The current V115 `ActualGate.lean` defines the original tapered Mangoldt sum,
including prime powers, and an actual octavian return with shell-amplitude
factors. Its literal height identity and finite discrepancy are already
proved separately. The recovered family identities are therefore directly
relevant existing arithmetic inputs, but their theorem statements do not
assert the eventual upper bound for that full observable at every height
and every polylogarithmic cutoff.

The next signed research task must trace these exact sign-family and
desert-kernel identities into the original-weight target, identify the
specific additional inequality required, and check for its existing proof
before proposing new work. Do not call a repeated identity a new estimate.
Keep the separate uniform-transfer and exact-RH-implication obligations.

The later V112–V114 signed distribution/source work must also retain its
recorded scope: the full degree-32 source assertion is paper plus exact
external evidence, while `SourceJacobi.lean` checks the stated finite
polynomial/rational algebra. This does not undo the earlier completed Lean
sign-family or junction proofs.

## 6. Further proved inputs recovered by the all-file/today audit

The broader audit in `../all-lean-rh-map-audit-2026-10-29/` checks every
workspace Lean path and then prioritizes actual creation on 29 October in
America/Los_Angeles. It additionally restores:

* `Generations.sineMass_eq_weyl` (
  `HalfPair.lean:96`): sine mass equals the weighted squared gap between the
  opposite-height half-clocks, divided by four.
* `Generations.halfPower_sineMass_ge` and `halfPower_sineMass_best_le`
  (`HalfPowerRigidity.lean:126,143`): every supplied square-root family has
  weighted distance-to-one at least the sine mass; some sign choices give
  distance at most twice it. This does not supply a lower bound on either.
* `Generations.level_family_avg` and `level_zeta_avg`
  (`RootTower.lean:91,154`): for every positive integer root level, the exact
  finite family average filters powers and gives the shortened sum with
  the original complex height weights. Half, quarter and eighth levels are
  already instances of a universal theorem.

These components are unchanged in the saved merged source and their named
endpoints have saved standard-axiom audits. The audit's `SIGNED_BOUND_REVIEW.md`
records all sixteen today-created canonical modules and all scratch files,
including explicit distinctions between exact identities, stated hypotheses,
and paper-level interpretations. Do not re-propose these proved comparisons
or all-level filtering as undiscovered mathematics.

## 7. Recovered 24-root multiplication law

`Generations/Roots24.lean` already proves `roots_star`, `roots_field`,
`roots_unit`, `roots_square`, `roots_moufang`, `roots_nonassoc`,
`mu12_assoc` and `mu12_noncomm`. The same24field-root vectors form a cyclic
group under the field product and a nonassociative Moufang loop under star.
The even-index12-root subloop is associative and noncommutative. Under star,
the18indices not divisible by4 square to -1; single-element nontrivial orders
are2,3,4,6. Field angles k/24, these star cycle orders and arbitrary RootTower
degrees are separate notions.

The source remains identical to the saved merged build and original audit
inventory; full_build.log:708–739 records the named standard-axiom audits.
The prior all-file audit SIGNED_BOUND_REVIEW.md:41 already reviewed this scope.
The [recovery note](../root-loop-recovery-2026-10-30/REPORT.md) records the
operation distinction and duplicate finite replay. Reuse this proved loop
for phase-sensitive continuation; no three-prime invariant or RH estimate
follows from the table alone.
