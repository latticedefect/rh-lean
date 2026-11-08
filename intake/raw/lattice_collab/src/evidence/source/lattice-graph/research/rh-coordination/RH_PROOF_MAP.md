# RH proof map

**Goal:** a full Lean proof of Mathlib’s `RiemannHypothesis` through the actual
desert/subdimension objects. **31 October: V176 independently Lean verified.**
The full signed mixed phase reader is defined from the actual sphere histories
and ordered returns. Its independently complementary profile sum gives
`mixedGate = c_id*G + residualGate + offProfileGate` for every real X,t.
V175 bounds the arithmetic residual; the off-profile term remains explicit.

**Next:** connect the remaining correlations to their actual composite phase
and establish an applicable quantitative bound. V119's single-shell pair
estimate does not directly cover the nonpreserving composite endpoint.
Off-profile height control, baseline sign and independent reader control remain
open, alongside uniform H−G transfer and the exact moving-height RH implication.
[Exact handoff](../novel-V176-mixed-reader-2026-10-31/NEXT_TARGET.md).

## Dependency graph

```mermaid
flowchart TD
  R["LEAN: all-degree roots, signs,<br/>cuts, carries and actual-height ascent"]
  F["LEAN: shifted family readout<br/>and constant-error P−G comparison"]
  H["LEAN: complete-shell H<br/>original weights and actual height"]
  E["LEAN: actual noncollision estimate<br/>with finite escape cost"]
  A["LEAN: profile iff linked signs;<br/>unit × Galois; rational PB admission"]
  C["LEAN: scoped factor planes,<br/>lattice returns and V157 slice factors"]
  B["LEAN: complete signed history<br/>coefficient ↔ shell counts"]
  D["LEAN: preserving-profile baseline<br/>+ exact complementary residual"]
  J["LEAN: global admission obstruction;<br/>all outers and all eight Galois labels"]
  T["LEAN: four-place full-unit geometry;<br/>uniform fibers of at most two"]
  K["LEAN: actual shell/sphere ↔ PB;<br/>rational unit retained after normalization"]
  L["LEAN: nonscalar actual pair;<br/>positive Gram and exact factor fiber"]
  Y["LEAN: fixed compact polynomial envelope;<br/>raw dilation and fixed-outer Gram margin"]
  P["LEAN: admitted energy commutes;<br/>place mixing forces equal energies"]
  X["LEAN: admission-space rank ≤4<br/>for every nonpreserving outer"]
  V["LEAN: actual incidence strict derivative;<br/>kernel ≤4 and range ≥12"]
  O["LEAN: local injective projection<br/>onto ≤4 original coordinates"]
  Z["LEAN: finite original-coordinate cover;<br/>injective projections under dilation"]
  Q["LEAN: actual ordered integer-pair count<br/>C_b n² for every positive shell"]
  D2["LEAN: asymmetric signed residual bounds;<br/>|e_n| ≤ K n² / (r_n L_n)"]
  F8["LEAN: exact frame ↔ actual shell;<br/>R₈(2n) ≤ shellCard n"]
  H4["LEAN: half-norm division; integral right-ideal<br/>generators and exact norm correction"]
  A4["LEAN: actual norm-m labelled injection;<br/>m ≤ R₄(m) for every positive odd m"]
  C8["LEAN: actual odd-split injection<br/>and exact cubic finite sum"]
  D3["LEAN: actual shell cubic lower growth;<br/>D_n ≥ (4/3)n³ for every n≥1"]
  E1["LEAN: one C for every n≥1;<br/>|e_n| and |a_n−c_id| ≤ C/n"]
  N["LEAN: coefficientGate = c_id G + residual;<br/>one residual bound for all X≥2,t"]
  M0["LEAN: full mixed reader = coefficient gate<br/>+ independent off-profile source"]
  M["NEXT: actual composite-phase control;<br/>height remainder and baseline orientation"]
  W["OPEN: wider structural coverage<br/>when needed for a chosen count law"]
  U["OPEN: uniform H−G transfer"]
  S["OPEN: independent signed bound<br/>for H, G or P / calibrated joint reader"]
  HG{"H-bound + transfer"}
  G["Original weighted G-bound"]
  I["OPEN: exact moving-height<br/>G-bound ⇒ RH"]
  BOTH{"G-bound + proved implication"}
  RH["Riemann Hypothesis"]
  R --> F
  H --> E
  E -. "uniform cost, optimization, summation" .-> U
  A -->|"actual admission predicate"| J
  J -->|"proper admission submodule"| T
  A -->|"rational admission supplier"| K
  B -->|"actual shell predicate"| K
  K -->|"actual collision and normalization"| L
  C -->|"existing generic V144 plane law"| L
  L -->|"complete represented fibers"| Y
  K -->|"actual full-unit witnesses"| Y
  A -->|"literal scalar-adjoint admission"| P
  P -->|"constraints on the whole linear space"| X
  X -->|"multiplier-space dimension"| V
  V -->|"original axes and strict local injection"| O
  O -->|"compactness and exact scalar cancellation"| Z
  Y -->|"fixed intended compact set"| Z
  T -. "place fibers are not ambient projections" .-> Z
  L -. "varying represented planes" .-> Z
  Z -->|"original integer-box and finite-union bound"| Q
  Q -->|"exact complete S₂/S₃ sums"| D2
  D2 -->|"literal signed residual estimate"| E1
  H -->|"same original integral shell"| F8
  F8 -->|"same actual shell lower-count transfer"| D3
  H4 -->|"actual modular labels and norm-m generators"| A4
  A4 -->|"full sigma injection and finite cardinality"| C8
  C8 -->|"all-n exact cubic lower count"| D3
  D3 -->|"unchanged residual denominator"| E1
  E1 -->|"original weights and summable majorant"| N
  H -->|"shared actual shells and normalization"| B
  C -. "coverage beyond proved scopes" .-> W
  B -->|"original collision count"| D
  D -->|"literal residual and positive denominator"| D2
  N -->|"original weighted coefficient bridge"| M0
  B -->|"full-profile matched correlation is one"| M0
  H -->|"actual sphere phase and same-height carrier"| M0
  M0 -. "quantitative off-profile control needed" .-> M
  M -. "calibration plus independent bound" .-> S
  F -. "independent P bound still needed" .-> S
  H -. "independent H bound still needed" .-> S
  S -->|"H option"| HG
  U --> HG
  HG --> G
  S -->|"direct G or proved comparison"| G
  G --> BOTH
  I --> BOTH
  BOTH --> RH
  classDef proved fill:#e4f4e9,stroke:#267442,color:#102f1a;
  classDef pending fill:#fff1d5,stroke:#ab6b00,color:#452a00;
  class R,F,H,E,A,C,B,D,J,T,K,L,Y,P,X,V,O,Z,Q,D2,F8,H4,A4,C8,D3,E1,N,M0 proved;
  class M,W,U,S,I pending;
```

Green means proved at the stated scope. Dashed arrows are missing connections
or optional research routes, not necessary prerequisites for every RH approach.
Full structural classification is **not** required by the existing transfer
estimate, a direct G bound or the P comparison. V175 sums the proved per-shell
correction with the original weights. V176 supplies the full mixed phase-reader
identity. Quantitative off-profile control and the independent signed bound
remain separate.

## Proved inputs to retain

| Layer | Exact scope / evidence |
| --- | --- |
| Subdimension signs and ascent | All positive degrees; opposite-family signs, exact cuts/carries, refinement, restored height and shifted coefficients. Degrees 16 and 24 branch from 8; common refinement 48. Counting level 1/d differs from branch real part 1/(2d). [Sign map](SIGN_PROOF_MAP.md), [ascent](ASCENT_RECONCILIATION.md), [V120–121](DIRECTORY_INDEX.md). |
| Actual algebra and history | Field/octavian products remain distinct; 24-root Moufang loop and scoped energy locks. V124–130 retain ordered signs, integer branches and quadratic multiplicative state modulo overall sign. This does not identify the state with all history or give a weighted bound. [Index](DIRECTORY_INDEX.md). |
| Actual shells and height | V115–119 prove the complete-shell return, original prime-power weights, same-height identity, coefficient separation, sphere bounds and finite-cost pair estimate. V131 identifies its complete quadratic-shell realization with one inverse shell cardinality. [Signed/transfer audit](../rh-map-reconciliation-2026-10-31/signed-transfer/REPORT.md). |
| Complete signed coefficient | V158 independently defines the full Bool × S₂ × S₃ coefficient and proves the shell-3 minus shell-2 count identity for every n≥1. Both signs, all ordered pairs and multiplicities, whole sphere profiles and one inverse r_n are retained. The inverse lookup holds for every positive outer and return shell. This mixed source is distinct from V131's ordinary return. [Proof and independent review](../novel-V158-signed-count-2026-10-31/REPORT.md). |
| Exact baseline/residual | V159 proves every profile-preserving outer contributes r_n L_n for all n,m≥1, then a_n=c_id+e_n for all n≥1. The residual is independently defined from complete complementary counts. No value/sign/nonzero premise for c_id; V174 now bounds the residual by C/n. [Proof and independent review](../novel-V159-profile-baseline-2026-10-31/REPORT.md). |
| Universal profile structure | V149 proves the rational physical-isometry whole-profile iff linked quadratic signs. V150 proves full unit × fixed Galois representation; its imaginary sign is independent. V151 derives actual rational collision admission with the same witnesses. These replace old missing criterion/extraction premises. [Structural audit](../rh-map-reconciliation-2026-10-31/structure/REPORT.md). |
| Global admission obstruction | V160 proves that universal basis admission forces a linear operator to be zero over every characteristic-zero field. Every nonzero real outer/all eight Galois labels has a proper actual admission submodule and a full real FieldUnit witness outside it. No unit-locus dimension or count estimate is inferred. [Proof and review](../novel-V160-residual-mechanism-2026-10-31/REPORT.md). |
| Universal admitted-energy law | V165 proves energy commutation for every real a in the actual admission submodule, every nonzero outer/all labels. Any nonzero actual place block forces equal moduli for all admitted a; one separating energy forbids that block. No FieldUnit or nonpreservation premise. V166 supplies rank, V168 the projection cover and V169 the actual ordered count. [Proof and review](../novel-V165-original-projections-2026-10-31/REPORT.md). |
| Universal admission rank | V166 proves finrank≤4 for every nonzero nonpreserving real outer/all eight labels, on the entire existing admission submodule. More than four independent admitted directions force all-real field-norm preservation. Actual-place transport discharges the generic linear theorem’s hypotheses; no sampled-rank or full-unit premise. [Proof and review](../novel-V166-admission-rank-2026-10-31/REPORT.md). |
| Universal incidence differential | V167 proves a finite residual vanishes on every exact branch for nonzero outers and computes its actual strict derivative. At every branch point for every nonzero nonpreserving real outer/all eight labels, kernel finrank≤4 and range finrank≥12 in original PairR. The multiplier image has dimension≤3 and its zero fiber≤1; all zero-coordinate strata remain. V168 supplies local projections and finite cover; V169 supplies the actual ordered count. [Proof and review](../novel-V167-incidence-differential-2026-10-31/REPORT.md). |
| Original-coordinate finite cover | V168 selects original axes separating the actual derivative kernel, then proves local branch injection via a linear left inverse and strict IFT. Compactness and all-eight-label union give an exact finite cover with ≤4 original axes per piece, fixed before every positive dilation. Every nonzero nonpreserving real outer and all zero strata are included. No uniform varying-outer cover size is asserted; V169 supplies the actual ordered count. [Proof and review](../novel-V168-original-coordinate-cover-2026-10-31/REPORT.md). |
| Universal fixed-outer ordered count | V169 proves ∀m≥1, for each nonpreserving b:ShellIndex m, ∃C_b≥0 before every n≥1 with the unchanged V158.outerCount≤C_b n². Literal raw-pair injection, integer box≤27⁴n² per cover piece and an overlap-safe finite upper sum retain every ordered pair. No arbitrary-varying-outer uniformity, denominator lower bound or residual decay follows. [Proof and review](../novel-V169-shell-pair-count-2026-10-31/REPORT.md). |
| Exact signed residual bound | V170 aggregates the complete fixed outer populations before all n≥1, proves separate lower/upper bounds with C₂,C₃≥0 and the unchanged denominator r_n L_n, then |e_n|≤K n²/(r_n L_n). The identical bound applies to the full signed coefficient minus c_id. V174 supplies actual denominator growth and C/n decay; reader/height control remains open. [Proof and review](../novel-V170-signed-residual-bound-2026-10-31/REPORT.md). |
| Exact actual-shell counting bridge | V171 proves the full integer-frame image, two-sided reconstruction inverse and bijection of every ShellIndex n with the exact frame norm level. All signed ordered eight-square representations of 2n inject into the original shell; R₈(2n)≤shellCard n for every n≥0. V174 supplies a cubic lower bound and its residual consequence. [Proof and review](../novel-V171-frame-shell-2026-10-31/REPORT.md). |
| Four-square arithmetic realization | V172 proves actual Hurwitz closure/integer norm, universal half-norm division, minimal right-ideal generation with integer coordinates, and exact residue-preserving norm correction. The associative product is auxiliary; V173 supplies actual modular labels, norm-m realization and the injective lower count. [Proof and review](../novel-V172-arithmetic-count-2026-10-31/REPORT.md). |
| Universal odd four-square count | V173 proves m≤R₄(m) for every positive odd m, on the complete signed ordered integer carrier. Actual modular labels, corrected lifts and integral generators give exact norm m and label injection; every prime power, composite, m=1 and zero coordinate is retained. V174 supplies the actual eight-square injection and cubic growth. [Proof and review](../novel-V173-modular-labels-2026-10-31/REPORT.md). |
| Actual cubic growth and signed decay | V174 proves 2n³+n≤3r_n for all n≥0 through the full odd-split injection and exact finite sum. For n≥1, D_n≥4n³/3 and a single C≥0 gives both abs(e_n)≤C/n and abs(a_n−c_id)≤C/n. Original normalization, signs/order/zeros and every shell remain. V175 supplies original-weight summation; full reader/height bounds remain open. [Proof and review](../novel-V174-cubic-shell-2026-10-31/REPORT.md). |
| Original-weight signed correction | V175 defines the actual V158/V159 coefficient and residual gates on Icc 2 floor(X), with original weights and height. It proves coefficientGate=c_id*G+residualGate for all X,t, and one nonnegative constant bounds the residual for every X≥2 and real t. All prime powers remain; V176 supplies the full mixed phase-reader identity; its off-profile height estimate and independent signed bound remain open. [Proof and review](../novel-V175-weighted-correction-2026-10-31/REPORT.md). |
| Full mixed phase reader | V176 proves actual phase correlation integrands are measurable, norm one and integrable, with full-profile match giving correlation one. Independently defined complete and complementary signed sums give mixedShell=carrier*(a_n+offProfile) for every n≥1,t, and mixedGate=c_id*G+residualGate+offProfileGate for all real X,t. Original histories/order/normalization/weights remain. Quantitative off-profile control, physical ratio transport and independent reader control are separate. [Proof and review](../novel-V176-mixed-reader-2026-10-31/REPORT.md). |
| Global full-unit finite fibers | V161 proves all-real four-place reconstruction and unit-circle equivalence. For every nonzero linear functional, one place works for every affine level and every choice of the other places; the fiber has encard≤2. Proper-submodule and literal actual-admission corollaries cover every nonzero real outer/all Galois labels. No dimension/lattice estimate follows automatically. [Proof and review](../novel-V161-unit-fibers-2026-10-31/REPORT.md). |
| Actual shell admission | V162 proves the exact sphere/PB profile iff for all positive outer/return shells, physical k/12 and literal factor order. One rational full unit and fixed labels supply Q/R admission and exact scalars; the same witnesses survive real factor normalization. V161 specializes to actual outers, without an original-pair count. [Proof and review](../novel-V162-shell-admission-2026-10-31/REPORT.md). |
| Complete represented-factor fibers | V163 excludes every scalar pair operator for actual nonpreserving collisions, proves strict Gram and specializes V144 to all competing real unit inputs with forced output and varying plane. All positive shells, literal order and physical scale remain; competitors may belong to any positive shell. No dimension or count estimate. [Proof and review](../novel-V163-represented-fibers-2026-10-31/REPORT.md). |
| Fixed collision envelope | V164 proves a compact original-coordinate unit-pair envelope for every real outer/all labels, unique multiplier, exact finite branch polynomial equations and actual raw 12√n dilation containment. Each fixed nonpreserving outer has a positive Gram margin before every return shell. No dimension, lattice count or residual estimate. [Proof and review](../novel-V164-collision-envelope-2026-10-31/REPORT.md). |
| Scoped factors and arithmetic | V133 factor-plane law; V135–148 specified balanced families, full4 meshes, content/orientation, c_K strata and rational negative-boundary factors. V155–156 give identity admission on the known fixed-e6 locus. V157 gives every rational ordered factor on support{0,2,4}, b4≠0. Wider outers/Galois branches and original-shell coverage remain separate. [Structural matrix](../rh-map-reconciliation-2026-10-31/structure/MATRIX.json). |
| Existing RH interfaces | Fixed-height compensated all-cutoff Mellin bound ⇒ RH; mirror=conjugate at every nontrivial zero ⇔ RH; all-window heightDefect<2 ⇒ RH plus simplicity. Their precise inputs remain open. [Endpoint reconciliation](../rh-map-reconciliation-2026-10-31/endpoint/REPORT.md). |

## Exact remaining obligations

For X≥2, retaining **every prime power**, define

    w_n(X) = Λ(n)/√n · (1 − log n/log X),
    G(X,t) = Σ_{2≤n≤⌊X⌋} w_n(X) cos(t log n),
    H(X,t) = Σ_{2≤n≤⌊X⌋} w_n(X) [A_n(t)/L_n] cos(t log n).

| Obligation | Missing statement |
| --- | --- |
| Uniform H−G transfer | ∀a,η>0 ∃T>1 ∀t≥T ∀2≤X≤(log t)^a, ∣H−G∣≤η. Proposed supplier: one K bounds actual escapeCost by Kε⁻² for every n≥1, noncolliding k,l∈ShellIndex n and 0<ε≤1; then optimization and original-weight summation. |
| Independent signed bound | ∀a>0 ∃C_a,T_a>1 ∀t≥T_a ∀2≤X≤(log t)^a, H(X,t)≤½log(t/(2π))+C_a, or directly this bound for G. A corresponding P bound uses the proved constant-error comparison. |
| Exact RH implication | Prove the displayed moving-height G-bound ⇒ actual RH, or supply the exact premise of an existing verified interface. Fixed-height compensated bounds cannot be substituted silently. |

The signed-history coefficient/count bridge is proved in V158, and its symbolic
baseline/residual split in V159. V160–169 supply the admission obstruction, full-unit finite fibers, exact
shell-to-admission connection, represented-factor fibers, fixed compact envelope
with exact dilation, the universal admitted-energy law, nonpreserving admission
rank bound, actual differential-kernel bound and finite original-coordinate
projection cover stable under dilation and the actual fixed-outer C_b n² count.
V170 supplies exact finite signed-source aggregation and the bound |e_n|≤K n²/(r_n L_n).
V171 supplies exact shell/frame coordinates and the embedded lower-count family R₈(2n)≤r_n.
V172 supplies the actual Hurwitz arithmetic and integer right-ideal generators.
V173 supplies actual modular labels, exact norm-m injection and the universal
positive-odd four-square lower count. V174 supplies the full odd-split injection,
exact cubic sum, actual-shell/denominator cubic growth and the literal C/n
residual bound. V175 proves the literal coefficient-gate split and uniformly
bounded original-weight arithmetic correction. Baseline value/sign certification,
off-profile height remainder and an independent reader bound remain open.
V176 proves the direct mixed phase-reader decomposition with its independently
complementary signed source; physical log-ratio transport and full atom
classification are not inferred. V132’s unequal a₂,a₄ and baseline c_id=−727/15120 remain reviewed
paper/exact external evidence. The new universal decay law uses the exact
V170 residual estimate and V174 actual denominator bound. If
U=c_id G+E with c_id<0 is used, upper control of G requires lower control of U
(or upper control of the explicitly sign-reversed/normalized reader), together
with the appropriate error bound. Full details: [open-obligation table](../rh-map-reconciliation-2026-10-31/OPEN_OBLIGATIONS.md).

Do not repeat the failed constant calibration, completed family proofs or shell
scans. Preserve both signs, parentheses, multiplicities, original weights and
actual cuts. Physical norm, field norm, integer J and gate index n are distinct.
Calculations guide discovery; completed mathematics requires full Lean proofs,
reproducible standard-axiom audits and independent review.

Audit scope: all **7,576 prior Lean paths** are preserved, with five new V176
paths giving **7,581 total**. Historical semantic
review is bounded to the active dependency frontier and relevant historical
suppliers. This is not an exhaustive semantic audit of every historical theorem.
[Reconciliation and evidence](../rh-map-reconciliation-2026-10-31/REPORT.md).
