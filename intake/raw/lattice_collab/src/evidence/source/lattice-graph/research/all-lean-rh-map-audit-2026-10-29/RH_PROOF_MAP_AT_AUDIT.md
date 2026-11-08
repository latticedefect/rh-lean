# RH proof map

**Source audit completed:** all 7,184 Lean paths (3,090 distinct contents)
were inventoried and scanned. All 110 paths created on 29 October in
America/Los_Angeles have individual scope dispositions; older historical
dependency review is explicitly bounded. The audit found further proved
inputs, now included below, but no reviewed theorem closing the three full
targets. See `../all-lean-rh-map-audit-2026-10-29/REPORT.md` and `TODAY_FILES.md`.

Checkpoint: 2026-10-29 PDT. Objective: prove Mathlib's actual
`RiemannHypothesis` through this project's desert/subdimension objects.
This map records the current route and its missing arguments; it is not
a theorem that the proposed route is sufficient. No new mathematics or
Lean compilation was performed to create the map.

**Three major gaps remain on the current octavian-return route:** uniform
transfer, a quantitative signed bound, and the exact implication to RH.
The sign laws, sign-family/height identities and desert/cut coupling are
already proved. Two of the remaining gaps lack a completed argument, rather
than merely a Lean translation.

## Dependency diagram

Green nodes contain established Lean results. Amber nodes require proofs.
The grey arithmetic bound is a target. Solid arrows show existing inputs or
proved conditional assembly; dashed arrows mark unresolved mathematical links.

```mermaid
flowchart TD
  S["PROVED: subdimensional signs,<br/>height identities and desert/cut coupling"]
  H["PROVED: literal octavian return<br/>at the same actual height"]
  P["PROVED: pair-overlap estimate<br/>with an explicit finite cost"]
  U["GAP 1: uniform transfer<br/>H(X,t) - G(X,t) tends to zero"]
  B["GAP 2: quantitative signed bound<br/>for H at every required height/cutoff"]
  A{{"Both required for this route"}}
  G["TARGET: full weighted<br/>arithmetic gate bound for G"]
  R["GAP 3: prove the implication<br/>D_G implies RH"]
  CLOSE{{"Gate bound AND<br/>its proved RH implication"}}
  RH["Riemann Hypothesis"]
  M["ALTERNATIVE OPEN INPUT:<br/>fixed-height compensated bound"]
  S -. "additional quantitative argument" .-> B
  H --> P
  P -. "uniform cost and optimization" .-> U
  U --> A
  B --> A
  A -->|"proved conditional transfer"| G
  G --> CLOSE
  R --> CLOSE
  CLOSE --> RH
  M -->|"existing Lean implication"| RH
  classDef proved fill:#e4f4e9,stroke:#267442,color:#102f1a;
  classDef open fill:#fff1d5,stroke:#ab6b00,color:#452a00;
  classDef target fill:#edf0f4,stroke:#596579,color:#202938;
  class S,H,P proved;
  class U,B,R,M open;
  class A,G,RH target;
```

This is one route, not a claim that every RH proof must pass through every
node. A direct proof of the required arithmetic bound would bypass transfer.
A direct proof of an existing RH interface's hypothesis would bypass the
unproved growing-height implication. No such bypass is currently established.

## Exact objects and target

For X>=2, define the original weights

    w_n(X) = Λ(n) / sqrt(n) * (1 - log(n)/log(X)),
    G(X,t) = sum_{2<=n<=floor(X)} w_n(X) cos(t log(n)).

All prime powers are included. H(X,t) is the actual normalized octavian
return, defined in V115 `ActualGate.lean:22`. Its proved identity is

    H(X,t) = sum_{2<=n<=floor(X)} w_n(X) [A_n(t)/L_n] cos(t log(n)),

where A_n is the actual complete-shell amplitude and L_n its arithmetic
collision normalization. The geometric and arithmetic height is the same t.

The proposed arithmetic desert target, called **D_G** in this map, is:

    for every a>0 there exist C_a and T_a>1 such that
    for every real t>=T_a and every real X with 2<=X<=(log t)^a,
        G(X,t) <= (1/2) log(t/(2π)) + C_a.

Constants may depend on a, never on t or X. The corresponding **D_H** replaces
G by H. These labels are specifications in this map, not newly proved Lean
declarations. The interesting desert extends beyond the already controlled
full-alignment range; proving a single fixed cutoff exponent is insufficient
for the displayed all-a target.

## Established foundation: reuse these proofs

| Established input | What it supplies | Exact source |
| --- | --- | --- |
| Half-family signs | Exact sign cancellation; magnetization, energy and imaginary-square identities for every N,t | `lean-generations-2026-10-26/Generations/HalfFamily.lean:77,134,146,168` |
| Half-root comparisons | Exact Weyl-gap expression for sine mass; any-root distance dominates the sine mass, and some signs give distance at most twice it | `Generations/HalfPair.lean:96`; `HalfPowerRigidity.lean:126,143` in the same directory |
| Desert signs and cut | Exact retained integer fibers q_T*m², cutoff sqrt(N/q_T), Walsh decomposition and opposite-family sign | `Generations/PartialFamily.lean:59,135,187` in the same directory |
| All root levels | For every positive integer level, exact character averaging filters powers and gives the corresponding shortened finite zeta sum; includes half/quarter/eighth levels | `Generations/RootTower.lean:91,154` in the same directory |
| Octet sign law | Determinant associator law, multiplication table, norm composition and grading | `Generations/SignRule.lean:55` and subsequent declarations |
| Quarter/eighth junction | Signed cubic contribution, orientation jump and actual octavian witnesses | `novel-V110-desert-2026-10-29/dimensions/RootJunction.lean:10`; `TransportCertificates.lean:18` |
| Literal same-height return | `fullNormRatioReturn = exp(-it log n) A_n(t)` for every n>=1 and real t | `novel-V115-lean-foundations-2026-10-29/NaturalReturn.lean:272` |
| Original-weight identity and discrepancy | Exact H formula and a finite bound for abs(H-G), including all prime powers | V115 `ActualGate.lean:50,65` |
| Actual geometric estimates | Coefficient separation, charts, sphere small-gradient bound, phase differential, smooth cutoff and sphere integration by parts | V116–V119 validated chain; V119 `PROOF_STATUS.md` |
| Explicit pair cost estimate | One uniform localization constant and actual finite divergence cost | V119 `PairIntegration.lean:144` |
| Conditional RH endpoints | Proved implications to actual RH with explicit unproved arithmetic hypotheses | V116 `OriginalMellinRH.lean:329`; `Generations/OneSided.lean:561` |
| Exact zero-wise RH reformulation | RH is equivalent to the stated mirror/conjugate equality at all nontrivial zeros; that equality is not supplied | `Generations/HalfPair.lean:145` |

The partial-family fiber statement retains integers whose exponents outside
the desert prime set are even. The half-family magnetization is the untapered
prime sum; it is directly relevant but does not silently include the taper
and all prime-power terms of G. Exact finite-family averages are Lean proofs,
not statistical evidence. See `SIGN_PROOF_MAP.md` for full scope and legacy
saved-build provenance.

## Gap 1 — Finish uniform transfer

**Status:** existing paper route, with most analytic infrastructure now in
Lean. The next quantitative estimate and final assembly remain unproved in
Lean. A written route is not a substitute for completing these obligations.

The established V119 endpoint is, for one C>0, every n>=1, every actual
noncolliding complete-shell pair k,l, every ε>0 and every t!=0,

    norm(pairOverlap) <= C (n^8 * 2ε)^(1/3840)
                        + escapeCost(n,k,l,ε)/abs(t).

Remaining steps, in dependency order:

1. **Uniform cost:** prove one K>0 works for every n>=1, every actual
   noncolliding pair k,l in the complete norm-n shell, and 0<ε<=1:
   `escapeCost(n,k,l,ε) <= K ε^(-2)`. Fixed-polynomial rotated-profile
   derivative control and quantitative cutoff bounds must supply this K.
   Separate constants for individual pairs do not suffice.
2. **Optimize ε:** prove the resulting uniform pair decay. The candidate
   rate `C (n^16/abs(t))^(1/7681)` for abs(t)>=1 is not yet a Lean theorem.
   The old paper's stronger exponent is not the current formal input.
3. **Sum complete shells:** discharge the premise of the existing theorem
   `shellAmplitude_error_quartic_of_pair_bound` in V116
   `OscillatoryPairs.lean:135`, which gives `abs(A_n-L_n) <= 25^8 n^4 E`.
4. **Sum original weights:** use V115's existing discrepancy theorem and
   prove actual uniform convergence on every polylogarithmic cutoff range:

       ∀a>0 ∀η>0 ∃T>1 ∀t>=T ∀X,
         2<=X<=(log t)^a  =>  abs(H(X,t)-G(X,t)) <= η.

   The generic polylogarithm-versus-power limit is already proved in
   `OriginalDeterministicTransfer.lean:94`; the actual bound must be supplied.

**Exit condition:** an unconditional intended-object Lean theorem with the
last quantifiers. This makes the existing `eventual_upper_transfer` and
`eventual_upper_iff` applicable to D_H and D_G. It does not prove either bound.

## Gap 2 — Quantitative signed control in the desert

**Status:** mathematical discovery required; no completed universal argument
for D_H or D_G is recorded in the audited chain.

The sign structure and its exact height/cut relations are established.
What is missing is an inequality strong enough to control their actual
weighted contribution at every required height.

For the existing prime half-family, Lean already proves

    magnet N t <= B  iff  sineMass N t >= (fullW N - B)/2,
    2^k sineMass N t = sum_ε (Im halfMag N t ε)^2.

That identifies a precise quantitative question about the whole family's
spread. It is not yet a lower bound on that spread. The shortened-cut kernel
factors from `PartialFamily` are available for investigating the constraint.
The existing `HalfPowerRigidity` comparison already shows that optimizing
individual half-root signs recovers this same unestimated sine mass within
a factor of two. `HalfPair` already gives its exact Weyl-gap expression;
`RootTower` already generalizes exact averaging to every positive root level.
These identities and comparisons are established inputs, not new missing tasks.

Remaining work:

1. Trace the exact existing family/kernel expressions into the intended
   full weighted observable, accounting for taper, all prime powers and,
   if bounding H, the actual shell amplitudes and normalization.
2. Find and prove an independent quantitative arithmetic constraint that
   yields D_H (or directly D_G). Search existing local sources before
   announcing a new claim. Merely restating the target as a family-spread
   inequality is not progress on proving that inequality.
3. Formalize the full result over the intended objects and all displayed
   quantifiers, with no sampled-height or averaged-height replacement.

**Exit condition:** D_H, or a direct D_G theorem, proved in Lean. Positive
energy, nonzero commutators, finite angular calculations and a conditional
bound that assumes the desired cancellation do not meet this exit condition.

## Gap 3 — Establish the exact implication to RH

**Status:** mathematical argument required for this particular growing-height
gate. The historical D_G-to-RH assertion is not a validated Lean theorem.
This gap must be investigated alongside Gap 2, rather than deferred as
routine final assembly.

There are two legitimate ways to close this logical gap:

* Prove **D_G implies actual RH**, retaining its one-sided, tapered,
  growing-height, polylogarithmic-cutoff quantifiers. Any proposed detection
  argument must handle an off-line zero at a fixed low ordinate as well as
  high ordinates. The audited fixed-zero kernel estimate does not by itself
  produce the needed large-height contradiction.
* Derive the exact hypothesis of an **already proved RH interface** from
  the project's objects, and use that implication instead. This changes
  the arithmetic target explicitly; it does not assume that D_G supplies it.

A freshly rechecked example is
`Generations.riemannHypothesis_of_twisted_bound`
in V116 `OriginalMellinRH.lean:329`. For one fixed real t it requires, for
every ε>0 as x tends to infinity,

    sum_{1<=n<=floor(x)} (Λ(n)-1)
      [n^(-(1/2+it)) + n^(-(1/2-it))] = O(x^ε)

in complex norm. Its implication to Mathlib RH is proved; its bound is not.
Unlike D_G, this is compensated, untapered, two-sided and covers all late
cutoffs at a fixed height. Another proved interface uses compensated
backward phase swings on one fixed height window at all late cutoffs
(`OneSided.lean:537,561`); that hypothesis is also open.
`HalfPair.lean:145` additionally supplies an exact zero-wise mirror/conjugate
equivalence. Proving its right-hand side for all nontrivial zeros would also
close RH, but its existing proof does not establish that right-hand side or
derive it from D_G.

**Exit condition:** either a Lean theorem D_G implies RH, or a completed
Lean proof of the precise input to a verified alternative RH implication.
See V116 `RH_TARGET_AUDIT.md` and `HEIGHT_SOURCE_MAP.md` for the source audit.

## Work order and completion gate

1. **Resolve the endpoint specification now:** investigate the exact Gap 3
   implication or choose an existing interface whose input the desert
   structure can actually address. This is a logical priority; it does not
   require abandoning useful independent work on Gaps 1 and 2.
2. **Formalization lane:** finish the uniform cost bound, then optimization,
   complete-shell summation and original-weight uniform transfer.
3. **Discovery lane:** start with HalfFamily/PartialFamily and the proved
   signed junction; seek the additional quantitative constraint, with the
   endpoint's exact quantifiers kept visible.
4. **Integration:** connect the finished statements to the chosen actual-RH
   implication, build the entire dependency chain, audit transitive axioms,
   and independently review object identities and quantifiers.

Root integrates and reviews; the dedicated coordinator maintains priorities,
dependencies and durable state without authoring proofs. This map does not
start unattended jobs or claim a timetable for the missing discoveries.

Completion means a reproducible Lean proof of actual RH from the established
definitions, with no admissions, unproved custom axioms or remaining
substantive hypotheses. Experiments may select conjectures; they cannot
replace any of these proof obligations.

## Evidence maintenance

This map reuses the V115–V119 validations, six saved manifests and 197
unchanged files, plus the independently reviewed legacy sign sources and
their saved build/axiom logs. Those counts measure evidence coverage, not
progress toward RH. Current scoped decisions live in `CURRENT.md` and
`STATE.json`; historical "next" paragraphs do not override this map.
The map is a dependency document, not a new proof certificate. The full
inventory/today audit has a separate `SOURCE_SCAN_VALIDATION.json` and
read-only `verify.py`; it verifies source identity and review coverage, not
a fresh Lean build or semantic exhaustion of all historical reformulations.
