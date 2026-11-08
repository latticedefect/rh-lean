# RH proof map

**Goal:** a full Lean proof of Mathlib’s `RiemannHypothesis` through this
project’s actual desert/subdimension objects.

**Current checkpoint:** V157 gives explicit rational factors and all ordered
factor directions for every identity-branch admitted rational full unit on support{0,2,4},
b4≠0. It connects V156 admission to the existing V133/V144 factor-plane laws.
**Next:** reconcile the dependency map with historical work and newer connections
before choosing another proof. Wider coverage and the three RH duties remain open.

## Dependency graph

```mermaid
flowchart TD
  R["LEAN: all-degree roots, signs<br/>descent, carries and refinement"]
  F["LEAN: shifted family coefficients<br/>and actual-height readout"]
  A["LEAN: actual octavian / field algebra<br/>24-root loop and energy locks"]
  J["LEAN: integer branches<br/>and continuation obstruction"]
  Q["LEAN: quadratic branch state<br/>ordered multiplicative continuation"]
  O["LEAN: complete-shell return<br/>original weights and actual height"]
  D["LEAN: defect–Gram identity<br/>complete factor-plane laws"]
  C["LEAN: specified-family admission,<br/>factors and lattice-return laws V134–148"]
  P["LEAN V149: whole profile iff<br/>linked quadratic signs"]
  L["LEAN V150: profile symmetries<br/>are field-unit × Galois maps"]
  X["LEAN V151: actual collision extraction<br/>same-witness rational admission"]
  E["LEAN V152: fixed-e6 outer locus<br/>specified hyperplane unit conic"]
  Z["LEAN V153: complete boundary kernel<br/>full field-unit equations"]
  T["LEAN V154: zero-coordinate kernel<br/>exact separation and full units"]
  HYP["LEAN V155: full b4=0 identity law<br/>full units and unique scalar"]
  Y["LEAN V156: complete known fixed-e6 locus<br/>identity kernel, units and scalar"]
  RF["LEAN V157: identity-branch rational factors<br/>and all directions on support{0,2,4}, b4≠0"]
  COV["OPEN: remaining outers/Galois branches<br/>and factor sufficiency"]
  W["OPEN: full lattice/shell coverage<br/>multiplicities and original weights"]
  M["OPEN: richer signed-source<br/>arithmetic coefficient law"]
  K["OPEN: complete fixed-source calibration<br/>residue and pairing suppliers proved"]
  B["LEAN: root-window obstruction<br/>and constant-error P−G comparison"]
  S["OPEN: independent signed bound<br/>for H or directly for G"]
  U["OPEN: uniform H−G transfer"]
  HG{"H-bound AND transfer"}
  G["TARGET: original weighted G-bound"]
  I["OPEN: exact moving-height<br/>G-bound ⇒ RH"]
  BOTH{"G-bound AND its proved implication"}
  RH["Riemann Hypothesis"]
  R --> F
  R --> B
  A --> J
  A --> Q
  J -. "regression for state sufficiency" .-> Q
  Q --> O
  A --> D
  D --> C
  A --> P
  P --> L
  L --> X
  X --> E
  E --> Z
  E --> T
  Z --> HYP
  T --> HYP
  HYP --> Y
  E --> Y
  Y --> RF
  D -->|"reused plane classification"| RF
  RF -. "wider coverage required" .-> COV
  C -. "coverage beyond stated components" .-> COV
  COV -. "original-lattice intersections required" .-> W
  W -. "complete source law required" .-> M
  Q -. "weighted history sufficiency required" .-> M
  F -. "shell coefficient identification required" .-> M
  K -. "constrains this fixed reader" .-> M
  M -. "independent quantitative law required" .-> S
  F -. "signed estimate required" .-> S
  B -. "readout still unbounded" .-> S
  O -. "uniform error control required" .-> U
  O -. "signed estimate required" .-> S
  S -->|"if proved for H"| HG
  U --> HG
  S -->|"if proved for G"| G
  HG --> G
  G --> BOTH
  I --> BOTH
  BOTH --> RH
  classDef proved fill:#e4f4e9,stroke:#267442,color:#102f1a;
  classDef pending fill:#fff1d5,stroke:#ab6b00,color:#452a00;
  class R,F,A,J,Q,O,D,C,P,L,X,E,Z,T,HYP,Y,RF,B proved;
  class COV,W,M,K,S,U,I pending;
```

Green means Lean-proved at the linked scope; amber means open. Dashed arrows
require further proofs. Degrees16 and24 branch from8; their common refinement
is48. Counting level1/d and branch real part1/(2d) are distinct.

## Proved layers and evidence

| Layer | Preserved scope and source |
| --- | --- |
| Roots, signs and ascent | All positive root degrees; exact cuts, carries, opposite families and restored height. [Sign map](SIGN_PROOF_MAP.md), [ascent reconciliation](ASCENT_RECONCILIATION.md), [V120](../novel-V120-root-descent-2026-10-29/REPORT.md), [V121](../novel-V121-shifted-correlation-2026-10-29/REPORT.md). |
| Actual algebra and locks | Field product and octavian product remain distinct. The24-root octavian carrier is a Moufang loop. Rotation-energy identities retain their hypotheses. [Sign map](SIGN_PROOF_MAP.md). |
| Retained histories and integer branches | Exterior equality need not survive interior insertion. Quarter fibers permit at most two integers J=nine times fieldNormPoly; modulus alone cannot determine continuation. Quadratic state supports the stated bracketed multiplicative operations, modulo overall sign. [V124](../novel-V124-sign-memory-2026-10-30/REPORT.md), [V128](../novel-V128-signed-control-2026-10-30/REPORT.md), [V129](../novel-V129-integer-branches-2026-10-30/REPORT.md), [V130](../novel-V130-branch-state-2026-10-30/REPORT.md). |
| Actual shells and height | Complete ordered shells, original measure/normalization, all prime powers and actual-height weighted return. Phase, localization, sphere estimates and finite-cost pair bound are proved. [V119](../novel-V119-phase-decay-2026-10-29/PROOF_STATUS.md), [V131](../novel-V131-complete-shell-2026-10-30/REPORT.md). |
| Arithmetic support | All-lattice profile conditions, scalar-domain pairing, congruence/frame restrictions and forward outer parity are proved. Full fixed-source calibration remains open. [V125–127 and exact remaining task](../novel-V127-residue-frame-2026-10-30/NEXT_PROOF.md). |
| Defect, factors and lattice returns | Universal defect=96·Gram3; complete planes and degenerate cases. Specified balanced families have admission, factors, signed meshes and attained minima at their recorded scopes. V148 completes rational negative-epsilon factors, including scalar full8 exceptions; it does not give their original-shell coverage. [V133](../novel-V133-collision-laws-2026-10-30/REPORT.md), [V148](../novel-V148-negative-boundaries-2026-10-31/REPORT.md), [full V134–148 index](DIRECTORY_INDEX.md). |
| Universal profile/sign criterion | Rational physical isometries preserve fieldNormPoly iff the three quadratic forms transform by epsilon,delta,epsilon·delta, uniformly on all real vectors. Kernel matching, scale and radical independence are proved. [V149 proof and review](../novel-V149-profile-signs-2026-10-31/REPORT.md). |
| Universal semilinear representation | Every rational physical-isometry full-profile symmetry is fieldMul(a,galoisMap(e,d,k,·)), with one rational full FieldUnit a and fixed labels on all real inputs. The imaginary sign k is independent of the linked cm6 sign e*d. [V150 proof and review](../novel-V150-semilinear-profile-2026-10-31/REPORT.md). |
| Actual collision admission | For arbitrary rational b≠0 and ordered i,j with positive common norm, full all-real profile equality supplies the same full-unit/Galois witnesses for real and rational admission. Exact scalar 2⟨j,octConj(i)⟩/q(i); rationality, isometry and inverse outer are derived. This is necessary admission, not global factor sufficiency. [V151 proof and review](../novel-V151-collision-extraction-2026-10-31/REPORT.md). |
| Fixed-e6 outer locus | The actual fixed-e6 detector holds exactly when b4=0 or support{0,2,4}. This detects one multiplier direction; it is not a full arbitrary-outer kernel classification. [V152](../novel-V152-outer-component-2026-10-31/REPORT.md). |
| Complete identity admission on the known locus | Arbitrary full8 multipliers over characteristic-zero fields, q(b)≠0. V155 covers b4=0; V156 covers support{0,2,4}, b4≠0 with a2=a3=a4=a5=0 and a7*b2*b0=0, then joins both. Full original field-unit equations and unique scalar12a6b0b2/q(b), without a unit premise for the scalar. [V156 proof and review](../novel-V156-remaining-slice-2026-10-31/REPORT.md); prior V153–155 evidence is in the [index](DIRECTORY_INDEX.md). |
| Complete rational factors on the remaining slice | For rational full8 identity-branch admitted units on support{0,2,4}, b4≠0, explicit equal-positive-norm factors and every rational ordered pair are classified on all real inputs. Exact forced output and rational plane; every scalar operator excluded, all coordinate-zero strata retained. Reuses V144 rather than proving factor planes again. This does not cover remaining outers/Galois branches or original lattice/shells. [V157 proof and review](../novel-V157-rational-slice-factors-2026-10-31/REPORT.md). |
| Scoped obstructions and interfaces | Equal-cut prime-sign obstruction and complete constant-error P−G comparison are proved; P still needs an independent bound. Existing fixed-height compensated/zero-wise RH interfaces have distinct, open inputs. [V122](../novel-V122-root-window-correction-2026-10-29/REPORT.md), [RH endpoint review](../all-lean-rh-map-audit-2026-10-29/RH_ENDPOINT_REVIEW.md). |

Detailed component hypotheses and immutable releases are in the
[directory index](DIRECTORY_INDEX.md). The signed source and growing transport
retain their paper/external scopes. [Prime 0.1](../../../prime-language/README.md)
is executable research software with Lean certificates, not a missing estimate.

## Three open obligations on the octavian-return route

For X≥2, with **all prime powers included**, let

    w_n(X) = Λ(n)/√n · (1 − log n/log X),
    G(X,t) = Σ_{2≤n≤⌊X⌋} w_n(X) cos(t log n),
    H(X,t) = Σ_{2≤n≤⌊X⌋} w_n(X) [A_n(t)/L_n] cos(t log n).

H is the proved actual normalized octavian return.

| Obligation | Exact remaining target |
| --- | --- |
| Uniform transfer | ∀a,η>0 ∃T>1 ∀t≥T ∀2≤X≤(log t)^a, \|H−G\|≤η. Next analytic lemma: one absolute K bounds every actual escapeCost by Kε^(-2), 0<ε≤1; then optimize and sum. |
| Signed desert bound | ∀a>0 ∃C_a,T_a>1 ∀t≥T_a ∀2≤X≤(log t)^a, H(X,t)≤½log(t/(2π))+C_a, or prove this directly for G. |
| Exact RH implication | Prove the displayed G-bound implies actual RH, or establish the distinct input of an existing verified RH interface. |

Transfer and the signed H-bound together yield the G-bound. Its implication
to RH is a separate missing argument. A fixed-height, all-cutoff compensated
bound cannot be silently substituted for the displayed moving-height target.
An independent bound of the same form for rectangular P would also yield
the G-bound through the proved constant-error comparison.

## Required next step

Reconcile every active map obligation with historical Lean, paper and calculation
evidence, including connections enabled by newer results. Publish exact
proved-versus-open statements before selecting another derivation. Reuse saved
inventories and V157’s bounded historical check; do not infer a gap from an old
“open” label. Follow the
[V157 reconciliation handoff](../novel-V157-rational-slice-factors-2026-10-31/NEXT_TARGET.md).

Both history signs, factor order, parentheses, multiplicities and arithmetic
labels remain retained. A readout identity or current cancellation does not
justify discarding that information. The scaled field-norm integer J is not
the gate index n. No intrinsic full-history storage or minimal state dimension
is established.

Do not repeat resolved family proofs, the failed constant calibration or shell
scans. Exact calculations may guide discovery; completed universal claims
require Lean, reproducible standard-axiom audits and independent review. A
structural classification must still supply an independent quantitative law
for the original signed reader.
