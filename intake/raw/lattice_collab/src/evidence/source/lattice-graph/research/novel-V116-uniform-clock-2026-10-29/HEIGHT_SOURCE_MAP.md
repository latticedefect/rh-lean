# Height connection: supplemental source map

2026-10-29, after the owner's request to check the other files. The exact
desert-to-height connection was already obtained; this audit does not
retract it. Three different assertions must be distinguished: the exact
same-height phase identity, a uniform approximation on growing cutoffs,
and an implication from the signed bound to actual RH.

Paths below are relative to `research/`. Line references name the source
declarations, not merely the summaries. Prior files were not edited.

## 1. The exact same-height connection is proved

| Source | Exact content | Proof scope |
|---|---|---|
| `novel-V115-lean-foundations-2026-10-29/ClockAlgebra.lean:381` | `coordinatePhase_two_step`: two physical norm-n steps produce `exp(-it log n)` times the normalized angular clock. | Lean; actual original multiplication via proved casts; explicit nonzero-domain condition. |
| `novel-V115-lean-foundations-2026-10-29/NaturalReturn.lean:272` | `fullNormRatioReturn_eq`: the literal norm-ratio integral over every ordered shell pair equals `exp(-it log n) A_n(t)`, for every n≥1 and every real t. | Lean; the actual probability sphere, shell completeness, inverse permutation, integrability, and null sets are included. |
| `novel-V115-lean-foundations-2026-10-29/ActualGate.lean:50` | `actualReturnGate_eq`: the original Mangoldt/taper weights give `sum w_n (A_n/L_n) cos(t log n)` at that same t, retaining every prime power. | Lean; no amplitude estimate is assumed. |
| `novel-V115-lean-foundations-2026-10-29/ActualGate.lean:65` | The difference from the original scalar gate is at most half the weighted sum of the actual `|A_n(t)-L_n|`. | Lean; unconditional finite bound. |

These are deterministic, universal identities, not statistics or
height averages. The physical and scalar heights are the same variable.
The remaining missing bound does not arise from having lost that variable.
V115's fresh complete build and axiom audit are recorded in its
`VALIDATION.json`; the individual final logs were independently reviewed.

## 2. Earlier work already connected the height analytically

`novel-V113-natural-readout-2026-10-29/REPORT.md:26` states the exact
same-height readout. Lines42–58 state the quantitative amplitude estimate
and its uniform polylogarithmic consequence. Lines65–91 transfer the
complete Mangoldt gate with a uniform vanishing error. Crucially,
lines182–196 identify those universal analytic statements as **reviewed
paper proofs**, separate from twelve scoped Lean algebra certificates.
The precise sources are `readout/NATURAL_READOUT.md`,
`readout/UNIFORM_RETURN.md`, and `readout/GATE_TRANSFER.md` in that run.

V111 and V112 also constructed an actual height-dependent clock and its
angular spectral scale; this was not merely a free torus parameter.
See `novel-V111-height-coupling-2026-10-29/REPORT.md:175` and
`novel-V112-growing-transport-2026-10-29/REPORT.md:55`. Their analytic
scope is explicitly separated from algebra certificates at V111 lines
193–204 and V112 lines240–249. For example, V111
`MellinNonvanishing.lean:30` proves a particular numerator polynomial
does not vanish on the nonzero imaginary axis. It does not by itself
formalize the clock's full spherical Mellin integral.

V114 `DeterministicTransfer.lean:76` is a fully formal conditional finite
transfer with the exact Mangoldt weights. Its `polylog_envelope_tends_zero`
at line94 proves the elementary envelope limit; `eventual_upper_iff` at
line120 requires the actual uniform approximation as `hclose`. These are
valid Lean results, not a completed proof of that analytic hypothesis.
V115 formalizes the exact geometric identities and specializes the
finite discrepancy bound to the actual amplitude. Its report lines91–108
explicitly leaves the quantitative amplitude estimate and its vanishing
uniform consequence unfinished in Lean. V116 is addressing those links.

## 3. The older subdimension identities retain height but do not bound G

In `lean-generations-2026-10-26/Generations/`, `HalfPower.lean:29` proves
that the half-height clock squares to the full clock, and line47 identifies
its imaginary square with the gate's sine mass. `RootTower.lean:154`
proves the exact all-level family average; `PartialFamily.lean:135` and
`:165` prove the squarefree-fiber and partial-average identities. These
are exact algebraic averages, not sampled statistical claims. Their
statements do not assert a signed one-height upper bound or a uniform
polylogarithmic estimate. `Gate.lean:52` expresses the desired prime-only
bound as a sine floor; line154 proves the full-alignment trivial range.

The inventories `G-INVENTORY.md` and `HALF-POWER-MAP.md` were used to
locate the relevant sources, not as substitutes for their hypotheses.
The historical assertion that G is equivalent to RH is traced there to
the V5 `[DERIV]` report, not to a declaration in these subdimension files.

## 4. Additional actual-RH theorems found by the broader audit

The following are real conditional interfaces to Mathlib's actual RH;
they are not merely finite toy models. Their original combined-build log
`lean-generations-2026-10-26/build.log` reports only `propext`,
`Classical.choice`, and `Quot.sound` at the listed audit lines. Only the
Mellin endpoint was additionally rebuilt byte-for-byte in V116; source
inspection and historical axiom reports for the others are not being
represented as fresh isolated builds.
In this table, `Generations/` abbreviates
`lean-generations-2026-10-26/Generations/`.

| Source declaration | Exact unproved input | Historical audit |
|---|---|---|
| `Generations/MellinRH.lean:329`, `riemannHypothesis_of_twisted_bound` | At one fixed t, compensated untapered sums are O(x^ε), for every ε>0 as x→∞. | Fresh V116 `rh_target_final.log`, also prints full type. |
| `Generations/Compensated.lean:567`, `riemannHypothesis_of_compTarget` | Bounded compensated analytic ratios on shrinking neighborhoods, for all late cutoffs; definition at lines129–134. | Combined audit includes this endpoint. |
| `Generations/Slack.lean:218`, `riemannHypothesis_of_speedTarget` | Some fixed t has compensated log-derivative O(X^a) for every a>0; definition at line207. | `build.log:57`. |
| `Generations/Slack.lean:265`, `riemannHypothesis_of_slackTarget` | Some fixed t has compensated ratio ≤X^a on discs of radius Ξ_a/log X, at every late X; definition at line213. | `build.log:60`. |
| `Generations/OneSided.lean:561`, `riemannHypothesis_of_swingTarget` | On some fixed window 0<a<b, every backward compensated-phase swing is ≤K_ε X^ε, uniformly for a≤t₁≤t₂≤b and every late X; definition at line537. | `build.log:75`. |
| `Generations/Hurwitz.lean:145` and `:173` | Locally uniform convergence of actual zero-free analytic approximants to zeta on the stated right-half slit. The prime specialization keeps this convergence assumption. | `build.log:104` for the general endpoint. |
| `Generations/WallLaw.lean:309`, `riemannHypothesis_of_xi_wall` | Nonnegative real log-derivative of actual xi at every nonzero point with Re(s)>1/2. | `build.log:168`. |
| `Generations/HeightDefect.lean:274` | Every actual-zero window has counting defect below2; this also forces simplicity. | `build.log:196`. |
| `Generations/CrystalRH.lean:151` and `:205` | Every actual-zero window is a perfect crystal at some depth; this also forces simplicity, for any clock. | The original combined audit prints these endpoints. |

The newly located one-sided swing theorem is particularly relevant to
the owner's concern: a height-window-to-RH bridge **does** exist. Its
all-cutoff, compensated swing hypothesis has not been established by the
desert return estimate. It must not be conflated with a one-sided bound
on a tapered cosine sum only for X≤polylog(t).

## 5. Search coverage and conclusion

The audit searched all Lean sources under `research/` for explicit
polylog/gate-to-RH links, then inspected the named declaration sources
in the complete Generations family. It also checked the historical
`discovery-msm-2026-10-24/lean` family, including the rung9 crystal/healing
and sprintC Fejér/Jackson declarations, and the V111–V115 reports and
their scope records. The old rung9 and sprintC files contain finite clock
or kernel lemmas; they do not provide the missing actual-zeta implication
for the growing-height gate. This is a bounded targeted audit, not a
claim to have revalidated every historical research file or every old
formalization snapshot.

The accurate reconstruction is: **same-height coupling is proved; the
uniform desert approximation has a reviewed paper route that is being
formalized; the signed bound is unproved; and using that particular
growing-height bound to conclude RH still requires an explicit valid
bridge.** Other verified RH interfaces exist, with the distinct inputs
listed above. Nothing in this audit erases the already proved height
connection or treats statistics as a substitute for the required proof.
