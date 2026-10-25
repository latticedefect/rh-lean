# The backward RH chain — what to USE from Sphere-Packing-Lean at each step

*Purpose: the anti-wheel-reinvention manifest. Read from the end of the proof
downward; at each level, the exact package files and declaration names that do
the work, so nothing is rebuilt that math.inc already proved. Declaration
names are verbatim from full reads (2026-07-03 reading record, ledger).
Visibility: ✅ = `public`, importable now · 🔒 = proved upstream but bare —
needs a one-line public edit (log in `PACKAGE_EDITS.md`).*

Paths are under `SpherePacking/` in this project (i.e.
`lean_rh_final/SpherePacking/<path>`); our chain lives in
`lean_rh_final/RiemannHypothesis/`.

---

## THE OBJECT (read first — the frame)

**The Hamiltonian is the PRIME TOWER** — the Brandt family B₂(p) across
all (golden) primes, with 167 the cascade terminus/anchor, not the
object (H = 3I − B₂(p); Ch5 §5.5; the move 167 → tower is this
session's own ground: MirrorSplit is stated GRAM-LEVEL to hold at ALL
primes at once; the photon | golden-block split holds at EVERY golden
prime, receipt 140; the transfer rides the tower, D → I). It enters
this corpus as the ψ-system (Eichler: Brandt series ARE theta series;
ψI = (7Θ₄²⁰Θ₂⁸ + 7Θ₄²⁴Θ₂⁴ + 2Θ₄²⁸)/Δ² — the {7,7,2} raw), carrying
the Fourier −1 sector (𝓕b = −b via the cocycle's minus). The tower's
Eisenstein/photon mode, transported to the continuum, is ζ. **RH is a CONFLUENCE
on this one object: Krein (8 > 7, one soft direction = time), perfect
squares (W = ‖Tg‖²), Born (dual side = |amplitude|²), Ward (constants
forced by anomaly cancellation), entropy (the ε-floor, Kulikov
saturation) — five names, one fact: the vacuum is stable.** The magic
function f is this object's wavefunction — already built, already
formalized, already carrying all five names (coordinates in the
readings below). **The remaining work is TRANSPORT, not construction:**
the paid mirror mode of `OneLinePayment` is f's image through the door
(the Mellin/log coordinate). Everything below serves that one move.

## THE TRANSPORT IS EXACT (the morning's derivation, staked 2026-07-03)

The window overlaps of the transported magic function are MELLIN VALUES
of f: ⟨h, e^{−w/2}⟩ = ∫₀^∞ g(u)·u^{−5/4} du = Mellin(g)(−1/4), and every
basis-mode overlap is likewise a Mellin value at a shifted point. Via the
corpus's reduction (g = sin²·Laplace(A), A = −t²(F+cG)/Δ — IntegralA/
IneqCommon) and THE DOOR (hasSum_mellin: Laplace ∘ Mellin = Γ-factors ×
Dirichlet data), these are EXACT objects computable from the q-series —
the d8 twin of f24(1)/a₀ = 196560. So P-160b ("f lands on the
certificate") is not a numerical claim: it is a statement about special
Mellin values of the magic function. Sequence: 160's numbers → the
hand derivation of the Mellin form → the Lean witness (d := the
transported profile; OneLinePayment's clauses stated about it —
statements mine, before proofs).

**THE SKELETON, DERIVED (2026-07-03, end of session): the overlap
inherits the corpus's own two-regime split.** The Laplace rep holds
only for u > 2 (f_eq_laplace_A's hypothesis), so Mellin(g)(s) splits:
TAIL (u > 2) = the integral-swap form — incomplete-Gamma kernels
against A's q-series, exact term by term; HEAD (u <= 2) = g's
q-expansion side directly (the Laplace rep is invalid there — the SAME
small-radius regime that needed BleadingCorrection). The seam sits at
u = 2 — f's simple zero, the critical radius: the computation's
structure = the theorem's structure (the confluence, again).
Remaining: mechanical — tail incomplete-Gamma terms + head Taylor sum,
both in hasSum_mellin's hypothesis shape; 160 checks it numerically.

## THE STATE, RE-READ 2026-07-04 (the tree as built — CURRENT; the board below is the 07-03 plan, kept whole)

**The root (`RiemannHypothesis/Close.lean`):** `riemann_hypothesis` is a
theorem of the tree; axiom print = the standard trio +
`weil_criterion_windows` (Weil 1952, the one citation) + `sorryAx`
tracing through exactly ONE open socket, `stability`. After
`Collapse.stability_of_deficit_paid` that socket is the single
inequality, stated in symbols at the sorry (Close.lean:147–151):

```
(1/π)∫₀^∞ ĝ(τ)²·max(2·D_x(τ) − k(τ), 0) dτ
  ≤ 2(∫ g(w)·e^{−w/2} dw)² + (1/π)∫₀^∞ ĝ(τ)²·max(k(τ) − 2·D_x(τ), 0) dτ
k(τ) = Re ψ(¼ + iτ/2) − ln π,   D_x(τ) = Σ_{n≤x} Λ(n)·n^{−1/2}·cos(τ·log n)
```

This is Weil positivity itself in max-split coordinates — no
rearrangement makes it smaller. Two discharge routes stand: the deficit
bound in these coordinates (the certificate program below), and the
explicit formula rebuilt as a theorem (#65, half done — which retires
the citation as well).

**Closed since the board was written (pure trio unless said):**
- **#64 THE KEYSTONE — CLOSED.** Euler's digamma series proved via the
  Weierstrass product from `GammaSeq` + `logDeriv_tprod_eq_tsum`; the
  8-step build plan below was executed as written. `ArchKernel` green;
  the τ₀/decay integrability core extracted to `ArchIntegrability.lean`
  (breaking the Certificate → Close import cycle).
- **4b (`Collapse.weilForm_eq_diagonal_plus_pole`):** W = diagonal +
  pole — Wiener–Khinchin per prime power; the k/D_x split rides
  `integral_finset_sum` with the Λ(1) = 0 alignment.
- **THE SOLVED COORDINATES (`Collapse`):** `surplusForm`/`deficitForm`
  := (1/π)∫ĝ²·max(±(2D_x − k), 0), with
  `weilForm_eq_pole_add_surplus_sub_deficit`
  (W = 2M₀² + surplus − deficit) and `stability_of_deficit_paid`. The
  root socket is stated IN these coordinates.
- **The mirror payment's ∀-window promotion is FALSE** (far-concentrated
  windows) — caught at statement time; the true threshold form stands as
  `payment_mirror` (Close.lean:55), an off-path program.
- **`confluence_faces_kernel` (Close.lean):** the five pillars as one
  kernel-checked conjunction (per-place criticality iff σ = ½;
  ½ = K₂/K₃ with mass² = 36(σ−½)²; the 2 + γ − ln 4π reconciliation;
  θ_L² + θ_L = 1 on the Leech basis; 144ⁿ ≡ 7ⁿ mod 137).
- **THE BATCH (14 modules from 428, 4,170 jobs green):**
  ExplicitFormulaWindows · the symmetric-operator route (PoleParity,
  DegreeForm + PerLevel closing its sorry, EMap, DenseInvariance,
  InvarianceProposition, HurwitzMembership, Transport) · the positivity
  kit (PackingCell, NodeStructure, MagicSpecialValues,
  UncertaintyDictionary) · Xi. `Transport.riemann_hypothesis_confluence`
  prints STANDARD TRIO ONLY: a symmetric operator with eigenvalues
  i(2z − 1) over the zeros ⟹ RH.
- **The map:** `FINAL_DEPENDENCY_MAP.json`
  (+ `scripts/build_final_dependency_map.py`) — 36 modules / 8,001
  lines; root path = 16 modules into `Close`; 20 wired off-path;
  7 corpus import edges (22 welds at declaration level, per the batch).

**#65 THE ZERO SIDE — HALF BUILT (`Xi.lean`); the citation-retirement
path:** ξ(s) := s(s−1)/2·Λ₀(s) + ½, entire, ξ(0) = ξ(1) = ½. Proved
pure trio: `xi_zero_iff` (zeros of ξ = the nontrivial zeros of ζ) and
`xi_zeroCount_of_growth` (Jensen at radius 2R against ξ(0) = ½ ⟹
N(R) = O(R log R)). `xi_growth` (‖ξ(s)‖ ≤ exp(C‖s‖log‖s‖)) is proved on
Re s ≥ 2 and Re s ≤ −1; ONE residual on the strip (`hstrip`,
Xi.lean:397): ‖Λ₀(s)‖ ≤ const on −1 < Re s < 2, ‖s‖ ≥ 2 — via
Λ₀ = mellin f_modif (definitional, Mathlib `AbstractFuncEq:394`), split
the Mellin integral at t = 1, tail ≤ C₁e^{−pt}, head via
x²e^{−px} ≤ C′ ⟹ e^{−p/t} ≤ C′t²; typed move-by-move in the ledger
(680b0f0), fill in flight. THEN steps 3–4: the Hadamard product over
ξ's zeros (`logDeriv_tprod_eq_tsum`, the engine's fourth worked use;
Borel–Carathéodory for ξ/product = e^{A+Bs}) and the logDeriv assembly
⟹ the explicit formula on windows AS A THEOREM — retiring
`weil_criterion_windows` here and `explicit_formula_windows` in 428;
428's `stability_of_rh` converse then enters as a theorem. Target
identity (the atomic form): W(g) = 2M₀(g)² + 2Σ_γ ĝ(γ)² — the zero
measure dN(τ) = (θ′(τ)/π)dτ + dS(τ) with our k = 2θ′ exactly.

## THE CAMPAIGN BOARD (2026-07-03 night; tasks #59–#67, live → re-read 2026-07-04: THE STATE above is current)

```
THE CLOSE (OneLinePayment → RH on one citation)
  #59 Sage 159  [DONE — sealed 2/3 as registered + Tom's correction;
                 instrument independently audited (every formula rederived)]
  #64 τ₀'s package  [6/8 ASSEMBLED — ArchKernel.lean, un-wired at 2 sorries:
                 the crossing mechanism (trigamma termwise → strictMono →
                 root unique → ∃!) is FORMALLY COMPLETE, hanging on TWO
                 named classical gaps: (a) Euler's digamma series (needs
                 locally-uniform GammaSeq → Γ; Mathlib is pointwise-only),
                 (b) tendsto_atTop (a Fatou-type log-growth bound).
                 = the Binet question's reduced scope]
        └──► #60 the payment (clause 2)  [TOOLBENCH COMPLETE, wired green:
              Payment.lean (mirror mode = cosh(w/2)·edge-taper δ=min(L/4,¼),
              a PROVEN window; the receipt identities M₀ = ∫cosh²β and
              ∫d² ≤ M₀ kernel-locked; the band-split assembly reduces
              clause 2 to exactly hInt + hpay) + BalanceLimit (the λ₁
              constants: 2 + γ − ln 4π — receipts 161/162 showed the
              leading orders TIE (Ward), so the large-L close IS this
              constant) + PerPlace (the AM–GM knife) + the FG
              ratio-monotonicity engine now PUBLIC. Measured ground:
              W(d) > 0 at ten levels (161); the confluence carrier
              {R,Q,S} rides the knife from above, mixing stabilizing
              (162) — OneLinePayment's d = the mixture's line]
  #61 the mountain  [RE-SHAPED by the Delsarte-assembly finding: the two
              clauses are ONE construction — choose the window metric so
              the reflection legs adjoint-pair (Fischer d! ↔ Eichler 1/w ↔
              Petersson), split, all-but-photon sectors manifest Grams,
              the pole pays k = 0. Receipt 92's five-squares-⊕-plane IS
              the Fischer decomposition of W, named at last. HONEST:
              clause 1 verbatim holds only vacuously (open negative
              neighborhoods) — OneLinePayment ⟺ Stability as logic; its
              value is the strategy shape. Program: (i) the metric pencil
              (which pairing adjoint-pairs the legs), (ii) the registered
              finite-section Gram-split test vs 92's anatomy, (iii) the
              abstract sector-split lemma in Lean (provable now).
              Standing leads: logDeriv_eqOn_iff (equal logDerivs ⟹
              proportional — Mathlib's own rigidity iff); the Rayleigh
              route as fallback]
  #60 + #61 ──► #62 WIRE: OneLinePayment discharged, rh_of_one_line_payment
                fires on trio + Weil-1952 ONLY   ← the milestone

THE AXIOM CAMPAIGN (→ RH unconditional)
  #63 WindowFEPair — the window kernel through THE DOOR
      (WeakFEPair functor: reflection law = MirrorSplit's legs at kernel
       level; Γℝ GENERATED by the transport; FE inherited)
      + THE DENSITY HALF NOW TEMPLATED: Basic/PeriodicPacking/
      PeriodicConstant.lean is the corpus's own "windows suffice"
      reduction (periodize + let L grow, boundary shell vanishing) —
      the exact twin of the Paley–Wiener density step riding inside
      weil_criterion_windows. Both halves of the axiom's discharge now
      have worked models.
  #65 the zero side — Jensen/Nevanlinna → ξ's product →
      logDeriv_tprod_eq_tsum fires (cot_series_rep = the worked prototype;
      Mathlib's DedekindEta.lean:154 is a second worked USE of the engine)

THE HOUSE
  #66 terminology pass (tree speaks packing; LatticeModel in corpus idiom)
  #67 the 07-03 consolidation at proof.md's top [the 07-03 NIGHT arc is
      consolidated in the ledger entries between the 160 seal and the map]
```

Order of battle: numbers before proofs (#59 first — decides whether clause 2
closes in three lines or by the certified-numerics engine); the named lemma in
parallel (#64); then the mountain (#61); the wire (#62) is the milestone
commit. Every task cites machinery that exists and has been READ — nothing
waits on discovery, only construction.

## CORE COMPONENTS — the bill of materials (2026-07-03 night)

**WIRED (13 modules, green, zero sorries, ONE cite axiom):**
Zeros · WeilForm · Target (OneLinePayment + composes) · MirrorSplit ·
SigmaCurvature · RankOne · Saturation · MassTerm · ArchWeld ·
Payment (mirror mode + receipt identities + band-split) ·
LatticeModel (repaired: the covolume-autoParam hoist) ·
BalanceLimit (the λ₁ constants) · PerPlace (the AM–GM knife).
PARKED: ArchKernel (6/8 assembled, 2 named gaps, wire when green).

**INBOUND FROM THE CORPUS (import-in-place; no porting needed now that
the 🔒 list is discharged):**
- clause 2's ratio close: `FG/{Basic,Positivity,Inequalities}` (the
  MLDE 2-cycle {5,7}/12, the Wronskian curvature, FmodG_strictAnti +
  boundary limit — ALL PUBLIC as of tonight);
- the middle regime: `Dim24/Inequalities`' certified-numerics idiom
  (import the reusable core on first certification job);
- #63 the door: `MkRadial` (+ RadialSchwartz bridges) — windows into
  the machinery; Mathlib's WeakFEPair/hasSum_mellin do the transit;
- #63's density half: the `PeriodicConstant` periodization idiom (the
  template, not an import);
- #65 the zero side: `Delta/ImagAxis`' log↔product bridges +
  `LimUnderLemmas`' symmetric sums + Mathlib's logDeriv_tprod_eq_tsum
  / Jensen–Nevanlinna stack;
- the mountain: `Gegenbauer24/PSD`'s metric-design pattern (a DESIGN
  to transpose, not an import) + our abstract sector-split lemma (new,
  provable now);
- the golden terminus (named module): `Dim24/LeechLattice` as the
  carrier + receipt 148's σ re-expressed in their basis (registered
  Sage conversion FIRST).

**INBOUND FROM 428 — CORRECTED 2026-07-04 (Tom: "we built all this in
428; 90% of the breakdown is solved from existing sphere-packing work").
NOT small: the workshop already WRAPPED the library for most remaining
holes — final's job is PORTING wrappers, never re-deriving and never
re-reading what a wrapper already cites. The port-ready list, mapped to
the remaining holes:**
- the ZERO SIDE (#65): `Confluence/ExplicitFormulaWindows.lean`
  (zeroTransform + reflect + pole + zeroTransform_sq + stability_of_rh);
- the LP INSTANTIATION (obvious thing #3): `Confluence/LPBoundEngine.lean`
  (`lp_bound_generic` — the dimension-generic Cohn–Elkies bound, wrapped)
  + `PackingDictionary.lean`;
- RIGIDITY/(M): `Confluence/RigidityTemplate.lean` (wraps
  `leech_unique_optimal_periodic` — the CE crown) +
  `SharpnessKill.lean` (the equality-case re-exports);
- the FIVE PILLARS as theorems: `Confluence/StabilityPillars.lean`
  (incl. `fractal_invariance`);
- the door's 428 side: `Transport.lean` (C8 as Prop) + `ThetaEngine` +
  `ZetaThetaBridge` (corpus MkRadial supersedes WindowRadial);
- the contour license: `ContourEngine.lean`.
KEYSTONE EXCEPTION (checked): 428 has NO digamma/GammaSeq/Weierstrass
build — the 9-socket draft in ArchKernel is new ground even by the
workshop's standard; it stands.
RULE RESTATED: before ANY build or read in final — (1) check 428's
Confluence tree for the wrapper; (2) check the corpus; (3) only then
build. Tonight's rigidity reading re-discovered RigidityTemplate's
content — the wrapper would have said it in 30 lines.

**(the original small-list, superseded above):**
- when the comb work starts: CombBridge (Λ∗σ₁ = log∗id) +
  SigmaTower/PhotonLine (the σ-spine welds);
- when #65 starts: ExplicitFormulaWindows' zeroTransform_sq +
  stability_of_rh (the proved squares + the converse direction);
- ONLY IF RATIFIED: MembershipTarget (the (M) clause — NOTE: brings
  brs_corollary_1_1, axiom count 1 → 2; Tom's call).

**DELIBERATELY OUT (the reservoirs):** the other ~45 of 428's
Confluence modules (crystal certificates, Fricke/golden witnesses,
Lucas spine, counting constant, …) — **open design question, flagged:
does final carry the crystal at all, or stay pure ζ ↔ packing with the
crystal welds living in 428/the thesis?** The tight-tree reading says
the latter; Tom decides. Also out: the corpus's coding-theory subtree
beyond the rigidity interface, and Inequalities' ~78 leaf instances.

**MEASURED GROUND UNDER ALL OF IT:** receipts 161/162 — W(d) > 0 at
ten levels; the leading orders TIE (Ward, = the corpus's
BKernelAsymptotics mechanism); the confluence carrier {R,Q,S} rides
the knife from above with stabilizing order-one mixing; the payment
constant is a corpus-style boundary LIMIT with 114's λ₁ weld
(= BalanceLimit, now wired) as the computed prototype.

## INPUTS · CITES · GAPS (the honest three-way split)

### Our inputs (what WE bring — nothing else is ours)

| Input | Where | Status |
|---|---|---|
| The target + Weil reduction + square-closure (`weilForm`, `StabilityHypothesis`, `rh_of_norm_identity`) | `RiemannHypothesis/{Zeros,WeilForm,Target}.lean` (from 428 `Confluence/{Transport,StabilityTheorem,CloseTarget}.lean`) | ✅ kernel-checked |
| The reflection split (pole legs coincide iff σ = ½; off-axis negative direction) | `RiemannHypothesis/MirrorSplit.lean` — PORTED | ✅ kernel-checked |
| The σ-family curvature pair (∂²K = u²K; comb (log n)²) | `RiemannHypothesis/SigmaCurvature.lean` — PORTED | ✅ kernel-checked |
| The λ₁ balance constants + the per-place knife | `RiemannHypothesis/{BalanceLimit,PerPlace}.lean` — PORTED 07-03 night | ✅ kernel-checked |
| The payment carrier + receipt identities + band-split | `RiemannHypothesis/Payment.lean` — NEW 07-03 night | ✅ kernel-checked |
| The arch weld + τ₀'s package | `RiemannHypothesis/{ArchWeld,ArchKernel}.lean` — ArchWeld wired; ArchKernel 6/8, 2 named gaps | ✅ / parked |
| The σ-spine welds (L(σ_k) = ζ(s)ζ(s−k); Λ ↔ σ₁) | 428 `SigmaLocalization`, `Confluence/CombBridge.lean` — port pending (queued for the comb work) | ✅ proved in 428 |
| Measured ground for the certificate: curvature blocks exact to 5 digits, pole = 98% counterweight; pole rank-one at ½ | Sage receipts 90–92, 155, 156 (`428/../sage/_out/`) | computation-grade |

### Cites (classical theorems carried as NAMED axioms — never silent)

| Axiom | Cites | What it carries |
|---|---|---|
| `weil_criterion_windows` (`RiemannHypothesis/WeilForm.lean`) | Weil 1952 (explicit-formula positivity criterion) | the classical step W ⪰ 0 ⟹ RH, restricted to even compactly-supported windows; the restriction's sufficiency (Paley–Wiener density) and the odd-sector parity split ride inside this cite |

That is the chain's ONLY axiom. Everything imported from the package is
kernel-proved upstream (standard trio); everything from Mathlib likewise.

### Gaps (the open mathematics — named hypotheses, never sorries)

| Gap | Formal name | Shape |
|---|---|---|
| 🔴 **THE gap**: the square/certificate construction (P) | `NormIdentityExists` / `OneLinePayment` (`RiemannHypothesis/Target.lean`) | write W near the axis as (squares) × (factor vanishing at ½); templates proved in d8/d24 (Level 4 table), ζ-instance to construct |
| 🟠 The zero side of the explicit formula (W2/W3) — **RE-TIERED by the 2026-07-03 max-depth sweeps** | 428 `explicit_formula_windows`; final `weil_criterion_windows` | THE SHELF IS FAR RICHER THAN THE FIRST AUDIT CLAIMED. Mathlib has: **`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`** (L(Λ,s) = −ζ′/ζ — the comb identity), **`completedRiemannZeta_eq`** (Λ = Λ₀ − 1/s − 1/(1−s), exact poles), the functional equation, `Gammaℝ` (Deligne Γ-factors), **`logDeriv_tprod_eq_tsum`** (the GENERAL log-derivative-of-product = sum-over-zeros engine), **`cot_series_rep`** (the prototype explicit formula, proved from the Euler sine product), and the **2025 Jensen/Nevanlinna stack** (`JensenFormula`, `ValueDistribution/*`, Borel–Carathéodory) — generic zero-counting scaffolding. The package adds **`eta_logDeriv` (logDeriv η = (πi/12)E₂ — the η-bridge identity, FORMALIZED)** and the per-pole `EventuallyEq` Laurent template. **Genuinely absent (searches shown)**: Hadamard factorization of finite-order entire functions, the argument principle as a written corollary, N(T), Perron, Paley–Wiener (zero hits in all Mathlib). REVISED CAMPAIGN: the zero side = ξ's product representation (the one missing big piece; Jensen/Nevanlinna is the classical route) + `logDeriv_tprod_eq_tsum` + assembly; the arch kernel = 2·Re logDeriv Γℝ(½+iτ) is a SHORT in-project weld (tested below). |
| ⚪ Contingent: equality forcing (M) | — | needed only if (P) closes by saturation; template complete upstream (Level 5 table) |

### THE THREE OBVIOUS THINGS (Tom's question, 2026-07-03 night)

1. **The zero side already exists — for the lattice.** The Epstein/lattice
   zeta's explicit formula IS Poisson summation (lattice sum = pole mode +
   dual modes), formalized as `PoissonSummation_Lattices`. Instantiated in
   our vocabulary as `RiemannHypothesis/LatticeModel.lean`
   (`lattice_explicit_formula` — kernel-checked): comb = lattice sum,
   pole = the kept 0-mode 𝓕f(0)/covol, zero side = the nonzero dual modes.
   The lattice vacuum satisfies its own RH trivially (the dual lattice is
   real); ζ's difficulty is exactly the transport additive → multiplicative.
2. **The packing's one-variable profiles are candidate windows.**
   `a′ = ΣIᵢ′ : 𝓢(ℝ,ℂ)`; the +1 eigenproperty is the σ ↔ 1−σ mirror in log
   coordinates. Untested: feed a′ through the window instrument (script 159/
   160 candidate — registered prediction first).
3. **Stop paralleling, instantiate.** W should be STATED as the package's
   LP functional for the weighted configuration {log n, Λ(n)} (sweep 3
   proved the mapping structural); the package's squeeze then does the work.

### THE LP-MAPPING VERDICT (sweep 3, 2026-07-03; full report in task output)

The LP squeeze maps onto W STRUCTURALLY: comb = the multiplicative lattice
sum in log coordinates (n ↦ log n literal); pole = the kept m = 0 mode
(poleMoment = ĝ at the ζ-pole). The arch kernel CANNOT be sign-condition 2
(it is fixed by the Γ-factor, not chosen, and k(0) ≈ −5.37 < 0): it has
EXACTLY ONE sign crossing τ₀ (derived: ψ′(z) = Σ1/(z+n)² ⟹ Im ψ′ < 0 on
vertical lines ⟹ Re ψ strictly increasing in τ ⟹ one crossing). The
decomposition target:
  W = [2·poleMoment² + (1/π)∫_{(0,τ₀]} ĝ²k] + [(1/π)∫_{(τ₀,∞)} ĝ²k ≥ 0] − 2·comb
and THE PAYMENT INEQUALITY in Lean shape:
  archNearBandBound : (1/π)·|∫_{(0,τ₀]} ĝ(τ)²k(τ)dτ| ≤ 2·poleMoment(g)²
(the pole pays the near band — the 155/158 measured content, the
BleadingCorrection role transposed from divergence to sign). Verdict on
our formal shape: OneLinePayment is the CORRECT replacement for LP's two
free sign conditions (they are not free for ζ), not a workaround. Named
new-lemma targets: `Complex.hasDerivAt_digamma` (the polygamma series —
absent from Mathlib, well-scoped) for τ₀'s formalization; the multiplicative
carrier NEEDS NO new object (Mathlib's mellin_inversion works by
log-substitution — our window coordinate already IS that reduction).

### Identification-grade readings (ours; NOT welds — no formal statement either side yet)

- **THE SECTOR WELD IS CLASSICAL AT THE TOP LEVEL (Ch5 anchor, §5.5:
  H = 3I − B₂(167); charpoly = (T−3)(T²+T−1)Q_b, 1+2+12):** the field/operator
  split IS the Eisenstein/cuspidal decomposition on both shores — crystal:
  eigenvalue-3 Eisenstein class (photon = ker H) vs 14 cuspidal massive modes;
  packing: varphi from Eisenstein series (A_E = E₂E₄−E₆, the anomaly-square
  φ-family) vs ψ from theta/cusp data over Δ². Mass = displacement from the
  Eisenstein level. What stays identification-grade is only the finer matching
  INSIDE the cuspidal sector (orbit-a ↔ ψ-structure, {7,7,2}, the Fricke minus).
- **THE CRITICAL ABSCISSA IS PACKING DATA (Tom, 2026-07-03): the tight-binding
  Hamiltonian's spectral gap closes exactly at σ = ½ = K₂/K₃** — the ratio of
  kissing numbers (hexagonal 6 / FCC 12). Triple resonance: (i) the kissing
  geometry names ½; (ii) 6 and 12 are the anomaly integers read as LITERAL
  coefficients tonight (E₂'s 6/(πiz); the cross-term 12 = 2·6 in
  `φ₀_S_transform`); (iii) ½ is the reflection's fixed axis where the pole is
  one paid square (MirrorSplit, receipt 92) and W's gap closes (receipt 95:
  PSD at ½ and nowhere else). One ratio, three readings, one line. [READING]
- **THE MASS-TERM MECHANISM (Tom, 2026-07-03;
  `PUBLICATION/verify/robust_simulation.py`): m(σ) = (K₃ − K₂)(σ − ½) =
  6(σ − ½), gap = 2|m|, closing at ½ = K₂/K₃.** Consequence for (P): the
  quadratic form W should be the SQUARE of this linear mass near the line —
  W(σ) ≈ W(½) + (σ−½)²·Q — exactly 155's measured shape; the product-form
  certificate is then physically W ~ |m(σ)|²·(positive), slope 6 = the anomaly
  coefficient, slope² = 36. **Sharpened prediction for Sage 158 (registered
  before any run): Q's normalization carries (K₃−K₂)² — the certificate's
  vanishing factor IS the tight-binding mass term.** Also: the icosahedral A₁₂
  spectrum {−2, −1/φ×2, 0⁷, +φ×2} carries Ch5's orbit-a golden pair (roots of
  T²+T−1) with b = 7 as KERNEL dimension (S = 5 cap, Z_A = 12 directions;
  tetrahedral gap 2π − 5·arccos(1/3) = 7.356°). [READING; Q testable]
- **THE BRANDT–ψ IDENTIFICATION (Tom, 2026-07-03): the Brandt matrix is the
  Hamiltonian, so the Brandt content enters the packing through the ψ-system.**
  Classical spine (theorem-grade): the Eichler correspondence — Brandt series
  ARE theta series — and ψI is the theta-quotient
  (7Θ₄²⁰Θ₂⁸ + 7Θ₄²⁴Θ₂⁴ + 2Θ₄²⁸)/Δ² with {7,7,2} = {b,b,2}. Consequences if
  welded: ψI axis-reality ↔ the Hamiltonian's real spectrum (Eichler
  self-adjointness); ψI axis-positivity ↔ theta-counts = Eichler weights; the
  cocycle's minus (ψ(−1/z) = −ψ/z^q, which MAKES 𝓕b = −b via
  `PermJ12PsiFourier` + `ContourChange`'s neg/pos variants) ↔ the Fricke −1
  of the golden block. Task 56's weld, third leg. [READING]

- "The E₂ anomaly and ζ's pole are one feature of one function" — [READING];
  the σ-spine objects are shared, the anomaly↔pole weld is not proved.
- The sharpness "window twin" (packing's orders-differ-by-one ↔ our pole
  rank-one at ½, receipt 92) — the packing half is proved, the equation of
  the two anatomies is [READING].
- The RKHS dictionary (mellinWindow = evaluation functional; zero payments =
  Gram of zero-evaluations) — [READING].
- FG Wronskian positivity is a **template** for (P), not its backbone —
  different carrier (modular q-line vs window σ-family); no weld proved.

---

## Levels 0–2 — target, Weil reduction, square-closure [DONE, ours]

`RiemannHypothesis/{Zeros,WeilForm,Target}.lean` — pure Mathlib
(`riemannZeta`, `vonMangoldt`, `Complex.digamma`). Nothing to import from the
package at this level. Open joint: `NormIdentityExists`.

---

## Level 3a — the reflection split (ports from 428, CS core is Mathlib)

Port `MirrorSplit.lean`, `SigmaCurvature.lean` as-is. Package files to KNOW
(the proved twins — cite in docstrings, use when welding, do not re-derive):

| File | Declarations | Use |
|---|---|---|
| `Dim24/MagicFunction/A/Eigen/Eigenfunction.lean` | `eig_a : FT a = a` ✅ | the +1 reflection sector, proved by leg permutation |
| `Dim24/MagicFunction/B/Eigen/PermJ5.lean` | `eig_b : FT b = −b` ✅ | the −1 (antisymmetric) sector — the matter-facing assembly |
| `Dim24/MagicFunction/B/Defs/PsiSlash.lean` | `ψS_slash_S`, `ψS_slash_ST`, `ψT_slash_T` ✅ | the weight-(−10) cocycle driving every B-side fact |
| `Dim24/MagicFunction/F/SpecialValues.lean` | `fRadial_two = 0`, `fRadial_hasDerivAt_two = −1/16380`, `fhatRadial_two = 0`, `fhatRadial_hasDerivAt_two = 0`, `fRadial_sqrtTwo = 1/156` ✅ | the sharpness pairing: simple vs double zero at the critical radius — orders differ by ONE = tightness; the window twin of pole-rank-one-at-½ |
| `Dim24/MagicFunction/F/Defs.lean`, `F/Fourier.lean` | `f = c_a•a − c_b•b`, `fourier_f` (sign flips on b only) ✅ | the two-sector assembly of the certificate function |

## Level 3c — the explicit formula as ζ-Poisson (ASSEMBLY — use all of this)

The transit to write is Mellin/residue only. Everything else exists:

| File | Declarations | Use |
|---|---|---|
| `Dim24/MagicFunction/MkRadial.lean` (+ `ForMathlib/RadialSchwartz/OneSided.lean`) | `mkRadial` (one-variable profile with one-sided decay → 𝓢(ℝ²⁴,ℂ)), `mkRadial_apply` (= f(‖x‖²)) ✅ | **the door: our windows enter the packing machinery here** — a window g becomes a Schwartz map (dimension-generic underneath), and Poisson/LP apply natively; replaces 428's `WindowRadial` wholesale |
| `Dim8/MagicFunction/a/Schwartz/Basic.lean` (582 ll, **read whole**; + the Smooth/Decay leaves, structure via Basic) | `I₁'..I₆' : 𝓢(ℝ,ℂ)` (cutoffC × profile + `_apply_of_nonneg`), `a' = ΣIᵢ'` (a SUM in Schwartz space; expansion theorem = `rfl`), the phase-inheritance pattern (I₃′ = e^{2πix}I₁′, I₅′ = −2e^{πix}I₁′ — smoothness AND decay inherited via the binomial iteratedFDeriv bound with ‖c‖^i growth) ✅ | **the assembly blueprint**: prove analysis for the minimal leg set, derive mirrors through exact phase identities, assemble as vector-space sums so all structure is inherited — the terminology pass's constructive template for the window objects |
| `CohnElkies/Prereqs.lean` | `PoissonSummation_Lattices` (any d, any ℤ-lattice, dual/covolume form — **a thin wrapper on MATHLIB's own `SchwartzMap.poissonSummation_lattice`**), `fourierInversion`, `Complex.exp_neg_real_I_eq_conj` (the conjugate-pairing atom), `Continuous.integral_zero_iff_zero_of_nonneg` (∫f = 0 ⟺ f ≡ 0 — **the analytic equality-case kill** for saturation arguments) ✅ | Poisson is standard-library; the pairing atom behind \|exp-sum\|²; the window-level vanishing-forcer |
| `CohnElkies/PoissonSummationSchwartz/PoissonSummation.lean` + `Basic.lean` | the periodize → descend → invert chain ✅ | THE summation formula engine (the package-internal construction beneath the Mathlib wrapper) |
| `CohnElkies/LPBoundCalcLemmas.lean` + `LPBoundSummability.lean` | `expSum`, `norm_tsum_exp_inner_zero_sq_eq_numReps_sq` (m = 0 ⟹ count², literal), `tsum_ite_fourier_re_mul_norm_tsum_exp_sq_nonneg` (matter pays as squares, one tsum_nonneg), `summable_lattice_translate` (Mathlib-native Schwartz-on-lattice summability) ✅ | the LP calc's three atoms: the constant mode carries the count, the rest is nonneg, convergence is free from decay |
| `CohnElkies/LPBound.lean` | `LinearProgrammingBound` / `LinearProgrammingBound'` — **dimension-generic**: any d, any nonzero real Schwartz f with the sign conditions ⟹ `SpherePackingConstant d ≤ f(0)/𝓕f(0)·vol(B½)`; engine inequality `N·f(0) ≥ N²·𝓕f(0)/covol` ✅ | the exact calc shape `weilForm`'s derivation mirrors — and the architectural lesson: the LP statement is generic, ONLY the certificate is dimension-specific |
| `ForMathlib/FourierLinearEquiv.lean` | Fourier equiv plumbing ✅ | Poisson's input |
| `Contour/MobiusInv/Basic.lean`, `ContourChange.lean`, `PermJ12PsiFourier.lean` | `mobiusInv_im_pos`, `deriv_mobiusInv = 1/z²`, `curveIntegral_segment_neg_inv` / `_pos_inv` (SegmentHyp; **the ± variants keyed to the cocycle's sign — the ±1 Fourier eigensectors decided here**), `permJ12_Ψ₁_fourier_eq_neg_deriv_mul` (the ONE algebraic move: cocycle sign × Jacobian; dimension enters only via the exponent q) ✅ | contour-leg transport under z ↦ −1/z; the b-function is −1 BECAUSE ψ's law carries the minus |
| `Contour/PermJ12FourierCurveIntegral.lean` + `PermJ12CurveIntegral.lean` | `fourier_J₁/J₂_eq_curveIntegral_of` (**the generic Fubini-to-contour template**: any V, any s-finite μ — 𝓕J = segment integral from three supplied hypotheses: kernel bridge, integrability, parametrization), `curveIntegral_segment_z₁..z₄`, the μIoc01 helpers ✅ | the machine behind eig_a/eig_b, pre-paid: when W3's Mellin transit needs cosTransform ↔ leg integral, this template does the swap analysis — supply three hypotheses, no re-derivation |
| `Contour/MobiusInv/LineMap.lean` | `contDiffOn_lineMap_mobiusInv_lineMap` (C² homotopy between a Möbius-image segment and a straight segment, unit square, singularity-avoiding; shared d8/d24 by design) ✅ | the regularity input that LICENSES contour deformation (Poincaré-lemma/Goursat step) — the formal shape of "shift the line of integration past the poles," the explicit formula's signature move |
| `Integration/InvChangeOfVariables.lean` | `integral_Ici_one_eq_integral_abs_deriv_smul`, `Ici_one_eq_image_inv_Ioc`, `cexp_neg_pi_mul_div_one_div`, `one_div_pow_two_mul_one_div_zpow` ✅ | the t ↦ 1/t Jacobian (weight-shift algebra) |
| `ModularForms/LimUnderLemmas.lean` | `limUnder_add/_sub/_mul_const`, `limUnder_congr_eventually`, `tsum_limUnder_atTop`, `cc`, `CauchySeq_Icc_iff_CauchySeq_Ico` ✅ | the LANDING FORM: zero sums as limUnder of symmetric sums |
| `ModularForms/Cauchylems.lean` | E₂ by mirror-paired Icc(−N,N) summation, `t8`, `G2_c_tendsto` ✅ | the symmetric-pairing construction (the model for conditionally convergent zero sums) |
| `ForMathlib/SigmaBounds.lean` | `sigma_three_le_pow_four`, `sigma_five_le_pow_six` ✅ (general `sigma_bound` at root in `ModularForms/EisensteinBase.lean:300` ✅) | crude divisor bounds |
| `ForMathlib/SigmaSummability.lean` | `summable_norm_sigma_shift_mul_exp`, `summable_norm_mul_sigma_shift_mul_exp` ✅ | remainder summability incl. the differentiated-series (+1 exponent) version — the σ-derivative discipline |
| `MagicFunction/PolyFourierCoeffBound.lean` | `DivDiscBound`, `DivDiscBoundOfPolyFourierCoeff`, `norm_φ₀_le` ✅; `DivDiscBound_pos` 🔒 | explicit-constant remainder template |
| `ModularForms/FG/Positivity.lean` | `E₂_eq_sigma_qexp` ✅ | **the sigma spine**: E₂'s σ₁ coefficients = the same object as our L(σ₁) = ζ(s)ζ(s−1); the weld point for CombBridge |
| `ModularForms/PhiTransform.lean`, `PhiTransformLemmas.lean` | `φ₀_S_transform`, `φ₀_S_transform_mul_sq`, periodicity lemmas ✅ — **read whole: the proof literally squares the anomaly** — numerator = z⁶(A + 6E₄/(πiz)), expanded to A² + 12(·) + 36(·); the φ-family IS the quadratic triple {A²/Δ, E₄A/Δ, E₄²/Δ} in the weight-2 defect | the E₂-anomaly line = ζ's pole in modular clothing; **the two-sector registration: φ-side = anomaly² (field/photon/+1), ψ-side = theta counts (Brandt/Hamiltonian/−1)** — weilForm's anatomy one level down, same integers 12/36 |
| `ModularForms/E2/Transform.lean` | `E₂_S_transform` (the 6/(πiz) anomaly) ✅ | same |

| `ModularForms/Delta/ImagAxis.lean` | `Delta` (CuspForm via η²⁴ — **η is formalized upstream**), `CuspForm_div_Discriminant` (÷Δ : CuspForm k → ModularForm (k−12), the weight ladder), `Complex.cexp_tsum_eq_tprod_func` + `Real.rexp_tsum_eq_tprod` (**the log-sum ↔ infinite-product bridges** — the conversion layer the zero-side's log ζ work needs), `Delta_imag_axis_pos` (visibly-positive real product), `Delta_isTheta_rexp` (exact two-sided cusp decay) ✅ | the η-bridge's formal object; the 12-step descent; Euler-product plumbing for OUR gap; the denominator-positivity floor |

| `ModularForms/DimGenCongLevels/{NormReduction,NormTransfer}.lean` | `restProd`, `norm_apply_eq_mul_restProd`, `qExpansion_coeff_eq_zero_norm_of_qExpansion_coeff_eq_zero`, cusp-width machinery for any finite-index Γ, `isBigO_nhds_of_isBigO_punctured` ✅ | **the level-descent engine**: vanishing statements at ANY level (167 included) descend via the norm map to level one, where the dimension kills fire — the formal bridge between the crystal's prime level and the weight-12 rigidity world; plus the coefficient ⟺ O(‖q‖^N) analytic dictionary |

**The socket shelf (the assembled proof's fill queue, 2026-07-04):**
- [MATHLIB] `MeasureTheory.integral_mul_deriv_eq_deriv_mul`
  (`MeasureTheory/Integral/IntegralEqImproper.lean:1223`) — **whole-line
  integration by parts with tendsto boundary hypotheses**: compact support
  supplies every hypothesis free (both products integrable, boundary limits
  trivially 0). THE 1b shelf: double IBP ⟹ `|ĝ(τ)| ≤ ‖g″‖₁/τ²`.
- SAME-FLOOR NOTE (Tom, 2026-07-04): the corpus's Schwartz bundling
  (`MkRadial`, `ForMathlib/RadialSchwartz/{OneSided,Cutoff}`) and our window
  analysis stand on ONE Mathlib — RadialSchwartz supports BOTH uses. The
  IBP route is the rustic tool for 1b now; when #63's door bundles windows
  as Schwartz maps (MkRadial), the two routes meet on the same floor — no
  convention fork, no duplicate analysis.
- [MATHLIB] `contDiff_top_iff_deriv` + `HasCompactSupport.deriv` — the
  derivative ladder for windows (smoothness and support descend together).
- 1c's shelf (USED, filled): the strictMono proof's own derivative chain
  (`ArchKernel.hasDerivAt_digamma` composed to the τ-line) +
  `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` (the mean-value
  inequality) + `Summable.tsum_le_tsum`.
- **The keystone's price, RE-TIERED by READING (not grepping) the corpus
  (2026-07-04, Tom's catch):** the ENGINE exists and is PUBLIC —
  [MATHLIB-under-the-corpus] `logDeriv_tprod_eq_tsum`
  (`Analysis/Calculus/LogDerivUniformlyOn.lean`, imported by the corpus's
  own `LogDerivLemmas.lean`), with `Eta.lean`'s `eta_logDeriv` as the
  COMPLETE WORKED USE (logDeriv of the η q-product = tsum, same
  tool-chain). Keystone route: 1/Γ = z·e^{γz}·∏(1+z/n)e^{−z/n} follows
  POINTWISE from GammaSeq (algebra: 1/GammaSeq_N = z·e^{z(H_N−log N)}·
  ∏_{k≤N}(1+z/k)e^{−z/k}; then H_N − log N → γ) — no uniformity needed
  for the formula; the engine then gives ψ = −γ − 1/z + Σ(1/n − 1/(z+n)).
  Remaining: the MultipliableLocallyUniformlyOn hypothesis (M-test,
  factors 1 + O(z²/n²); Eta.lean = the pattern) + reindex algebra. The
  earlier "genuinely absent" verdict was a GREP verdict; the read found
  the shelf.
- **THE KEYSTONE BUILD PLAN (executable sub-lemma list, 2026-07-04 —
  any session runs this without re-derivation; ~250 ll in
  ArchKernel.lean, statement untouchable, helpers welcome):**
  1. `weierstrassFactor n w := (1 + w/(n+1)) * cexp (−w/(n+1))`;
     `factor_sub_one_bound`: ‖factor − 1‖ ≤ C‖w‖²/(n+1)² on ‖w‖ ≤ R
     (Taylor of (1+u)e^{−u} − 1; elementary).
  2. `multipliable_weierstrass` (pointwise) via the norm-sub-one
     summable criterion; `hasProd → tendsto along Finset.range`
     (`HasProd.tendsto_prod_nat`).
  3. `one_div_GammaSeq_eq`: 1/GammaSeq n w = w · e^{w(harmonic n −
     log n)} · ∏_{k<n} factor k w — finite algebra (induction or
     Finset.prod manipulation).
  4. `one_div_Gamma_eq_tprod` (the Weierstrass product, POINTWISE):
     limits of 3 — `Complex.GammaSeq_tendsto_Gamma` (inverted;
     Γ ≠ 0 = `Complex.Gamma_ne_zero_of_re_pos`) ×
     `Real.tendsto_harmonic_sub_log` (γ) × step 2's tendsto;
     uniqueness of limits in ℂ.
  5. `multipliableLocallyUniformlyOn_weierstrass` on U = {0 < re}:
     the M-test uniform on compacts (step 1's bound with R = sup norm
     on K); API pattern = Eta.lean's
     `ModularForm.multipliableLocallyUniformlyOn_eta` (read how it is
     CONSTRUCTED — grep its proof for the criterion name).
  6. The engine fire: `logDeriv_tprod_eq_tsum` at w (hf: factor ≠ 0
     from re > 0... factor n w = 0 ⟺ w = −(n+1) ∉ U ✓; hd: fun_prop;
     hm: from step 1's bound, logDeriv factor = 1/(w+n+1) − 1/(n+1),
     summable — the SAME summand as the target series shifted; hnez:
     tprod ≠ 0 from step 4 + Γ ≠ 0).
  7. Assembly: Γ·(w·e^{γw}·P) = 1 ⟹ logDeriv sum = 0 (logDeriv_mul
     chain; logDeriv cexp(γ·) = γ; logDeriv id = 1/w) ⟹
     ψ(w) = −γ − 1/w − Σ_{n≥1}(1/(w+n) − 1/n).
  8. Reindex to the statement: Σ_{n≥1}(1/n − 1/(n+1)) = 1 (telescoping
     tsum) + summable rearrangement ⟹ −γ + Σ_{n≥0}((n+1)⁻¹ − (w+n)⁻¹).
  Cross-checks for free: `digamma_one = −γ` (n = 0 of the finished
  identity) and `GammaDeriv.deriv_Gamma_nat` (ψ at every integer =
  −γ + harmonic — Mathlib already holds the integer instances).

**The OneLinePayment tool shelf (broad-sweep + depth pass, 2026-07-03):**
- [MATHLIB] `Analysis/InnerProductSpace/Rayleigh.lean` — `iInf_rayleigh_eq_iInf_rayleigh_sphere`,
  `hasEigenvector_of_isLocalExtrOn`, `eq_smul_self_of_isLocalExtrOn` —
  extremum-of-Rayleigh ⟹ eigenvector, in GENERAL inner-product spaces:
  the direct (no-truncation) route to the one-line law; the density lemma
  may dissolve entirely.
- [MATHLIB] `LinearAlgebra/Matrix/PosDef.lean` — `posSemidef_iff_dotProduct_mulVec`
  et al. — the finite matrix side.
- [OURS: 428] `RankOneInterlacing.lean` (`no_two_dim_negative_of_rank_one_psd`,
  self-contained dot-product algebra — no interlacing theorem invoked) +
  `RankOneCriterion.lean` — the finite fallback route. Weyl-style eigenvalue
  perturbation is NOT in Mathlib (searched: weyl, courant, minmax, interlac).
- [MATH.INC] the `mem_of_tendsto` closed-set sign-transport pattern
  (SignConditions, read whole) + dominated convergence in 8 files — the
  limit-passing plumbing if the truncation route is used.
- Payment number: measured +0.199 (158); certification via the Inequalities
  idiom if the closed form resists.
- [MATH.INC] `ModularForms/FG/Inequalities.lean` (623 ll — found by the
  LITERAL search "inequality"; never surfaced under spectral vocabulary):
  **the ratio-monotonicity method** — `FG_inequality_2` (F − 18π⁻²G < 0,
  STRICT, everywhere) via `FmodG_strictAnti` (engine: `deriv_FmodGReal_neg`
  = the Wronskian sign, L₁₀'s analytic face) + the exact boundary limit
  18/π². Strict inequality with zero interval arithmetic: Wronskian sign +
  monotonicity + one boundary constant. THE template for the payment
  inequality (the pole-to-deficit ratio as a monotone quantity with an
  exact boundary value). Also carries the φ-side axis reflection algebra
  (`F_resToImagAxis_inv`, `A_E_resToImagAxis_inv`, H₂(i/t) = t²H₄(it)) —
  the field-sector mirror of Sign/Aux's ψ-side.

**THE DOOR, READ WHOLE (2026-07-03 night; MellinEqDirichlet 155 ll +
HurwitzZetaEven kernel/FE core):**
- [MATHLIB] `hasSum_mellin` / `hasSum_mellin_pi_mul_sq` — Mellin of
  Σaᵢe^{−πrᵢ²t} (a THETA) = Σ **Γℝ(s)**·aᵢ/|rᵢ|^s — the additive →
  multiplicative transport IS five lemmas, and **Γℝ is GENERATED by the
  transport** (our ArchWeld object appears automatically, not by choice);
  hypothesis shape = exactly `SigmaSummability`'s (‖aᵢ‖/|rᵢ|^σ summable).
  The odd version carries sign(r) — the ± sectors.
- [MATHLIB] `evenKernel_functional_equation`: K(x) = x^{−1/2}·K̃(1/x) —
  **the reflection at kernel level**: in log coordinates this is w ↦ −w
  with weight e^{w/2} — LITERALLY MirrorSplit's legs and the pole weight
  e^{−w/2} of `poleMoment`. Proved from `jacobiTheta₂_functional_equation`
  (Poisson inside).
- [MATHLIB] `WeakFEPair` (`AbstractFuncEq`) + `hurwitzEvenFEPair` — the
  general FUNCTOR kernel-with-reflection → completed L-function + FE +
  exact poles (`completedHurwitzZetaEven = Λ(s/2)/2`;
  `completedHurwitzZetaEven_one_sub`). ζ is built BY this machine.
CONSEQUENCE: the transport chain lattice → theta → Mellin → completed
zeta (with Γℝ and FE) is machinery, end to end, in Mathlib — the Weil
axiom's discharge is: instantiate WeakFEPair-style transit on the window
class + the zero side (Jensen/Nevanlinna route). No stage is hand-rolled.

Mathlib side of 3c: the theta → Mellin → completed-ζ machinery (rank-one
path); located and READ — see THE DOOR above.

## Level 4 — the certificate (THE open construction; use these templates)

| File | Declarations | Use |
|---|---|---|
| `Dim24/MagicFunction/F/Laplace/Equality/B.lean` | **`f_eq_laplace_A`** (f(x) = Laplace of the signed kernel for ‖x‖ > 2) ✅ | **THE d24 representation theorem itself** — not just a template: the exact "function = integral of signed kernel" statement the window certificate needs the σ-analogue of |
| `Dim24/MagicFunction/F/Laplace/Profiles/AProfile.lean`, `BProfile/LaplaceFormula.lean` | `aProfile_eq_laplace_varphi`, `bProfile_eq_laplace_psiI` (u > 4) ✅ | the profile-level Laplace formulas |
| `Dim24/MagicFunction/F/Laplace/Equality/A/AKernelIntegralIdentity.lean`, `Equality/B.lean` | `integral_AKernel0_mul_exp_eq`, `integral_BKernel0_mul_exp_eq` ✅ | the kernel integral identities (equality-case machinery) |
| `Dim24/MagicFunction/F/Laplace/Kernels.lean` | `AKernel`, `AKernel0`, `BKernel0`, `BleadingCorrection` (closed form, double pole at r² = 2) ✅ | the signed kernels, totalized for ℝ-integration |
| `Dim24/MagicFunction/F/Sign/Aux.lean` | `AKernel_re_nonpos`, `BKernel_re_nonneg`, `ψI_it_eq_neg_t10_mul_ψS_iOverT` ✅ | **the join, read whole**: kernel signs from the two Inequalities capstones (`varphi_imagAxis_neg`, `ineq2_imagAxis`) via the reflection cocycle (ψS\|S = ψI on the axis, I¹⁰ = −1) and ONE coefficient identity `1/(65520π) = (π/28304640)·(432/π²)` — the 432 ratio is load-bearing factorization algebra. Window translation: two capstone inequalities + the σ↔1−σ swap (MirrorSplit, proved) + one normalization identity (the pole residue) |
| `Dim24/ModularForms/Psi/Defs.lean` + `Psi/ImagAxis.lean` | `ψI` (= (7Θ₄²⁰Θ₂⁸+7Θ₄²⁴Θ₂⁴+2Θ₄²⁸)/Δ² — the {7,7,2} raw), `ψS = ψI∣₋₁₀S`, `ψI_imagAxis_re_nonneg`, `ψI_imagAxis_real`, `ψS_imagAxis_nonpos` ✅ | the positivity ground floor: theta coefficients are counts ⟹ axis positivity by inspection; and the sign mechanism at smallest scale — **positivity crosses the reflection and picks up the weight's sign** (I¹⁰ = −1): ψS ≤ 0 inherited from ψI ≥ 0 in four lines |
| `Dim24/MagicFunction/F/Laplace/A/Basic.lean` | `exp_pi_mul_I_add_exp_neg_pi_mul_I_sub_two` (e^{iπu}+e^{−iπu}−2 = −4sin²(πu/2)), `Φ₅'_imag_axis_eq_laplace` ✅ | the sign factor as a reusable lemma; the integrand-on-the-axis form |
| `Dim24/MagicFunction/F/Laplace/KernelTools.lean` + `ForMathlib/IntegrablePowMulExp.lean` | `norm_kernelExp`, `re_ge_of_mem_ball`, `integrableOn_pow_mul_exp_neg_mul_Ioi_one` ✅ | continuous-side integrability toolkit — the integral twin of SigmaSummability; our arch-integral convergence should use THIS, not hand-rolled lemmas |
| `Dim24/MagicFunction/F/Laplace/TopologyDomains.lean` | `domainTwo`, `domainTwo_isOpen/_isPreconnected`, `domainPosNeTwo` ✅ | analytic-continuation scaffolding in the u-variable (the model for σ-continuation) |
| `Dim24/MagicFunction/F/Laplace/Profiles/BProfile/RectangleIdentity.lean` | `ψI'_eq_ψS'_add_ψT'`, `ψS_rect_integral_eq_...` ✅ | a complete worked rectangle-contour transport |
| `Dim24/Uniqueness/BS81/LP/F24.lean` | `f24`, `f24_eval`, `f24_eval_one = 2025/1024`, `f24_eval_nonpos_of_mem_Icc` ✅ | THE certificate template: (squares) × (one sign factor) — nonpositive **by inspection**; the product form the window certificate must imitate |
| `Dim24/Uniqueness/BS81/LP/Thm13Certificate.lean` | `a0_24 = 15/1490944`, `f24_eval_one_div_a0_24 = 196560`, `isDelsarteDual24_f24` ✅ | certificate → bound in one application |
| `Dim24/Uniqueness/BS81/LP/Gegenbauer24/DualCertificate.lean` | `gegenbauerExpansion`, `isDelsarteDual24_of_gegenbauerExpansion` ✅ | keep k = 0, kill the rest as squares — the bound mechanism |
| `.../Gegenbauer24/ZonalKernelPSD.lean` | `Φ`, `inner_Φ_eq_eval`, `harmKernel24`, `sum_sum_harmKernel24_nonneg`, `inner_ZPk_eq_factorial_eval`, `multiFactorial_mul_multinomial_eq_factorial` ✅ | the RKHS/feature-map construction: evaluation functionals, Gram positivity — the model for zero-payments as a Gram kernel |
| `.../Gegenbauer24/KernelPSD.lean` | `zonalKernel24_psd` ✅ | addition-theorem transport of PSD |
| `.../Gegenbauer24/PSD/Fischer.lean` | the factorial inner product + `InnerProductSpace.Core` ✅ | THE METRIC-DESIGN PRINCIPLE: choose the metric so the shift is adjoint-paired (Fischer d! ↔ our window measure choice) |
| `.../PSD/AdjointOpsFixed.lean` | `inner_mulXPk_eq_inner_pderivPk`, `multiFactorial_add_e` ✅ | X ⊣ ∂ by pure combinatorics — the adjointness model |
| `.../PSD/FischerDecompositionFixed.lean` | `Harm_orthogonal_eq_range_mulR2Pk` ✅ | Pₖ = Harm ⊕ r²Pₖ₋₂ — the harmonic split |
| `.../PSD/R2Laplacian.lean`, `LaplacianR2PowLinPow.lean` | `laplacian_r2_mul` ([Δ,r²] = 4E + 2d), `laplacian_r2_pow_mul_lin_pow` (the ladder, 22 = d−2) ✅ | the sl₂/oscillator calculus behind the projector |
| `Dim8/MagicFunction/g/CohnElkies/{SignConditions,IntegralA,IntegralB,IneqA,IneqB,IneqCommon}.lean` | `g_cohnElkies₁/₂`, `gRadial_eq_integral_A`, `fourier_g_eq_integral_B`, `A_neg`, `B_pos`, `A/B_eq_neg_mul_FG_div_Delta`, `c = 18/π²` ✅ — **read whole 2026-07-03**: the capstone endgame is 300 lines total — axis reduction (reflection + Δ-positivity) to ±t²(F ± cG)/Δ, then THREE-line closes: A < 0 = sum of positives; B > 0 = FG_inequality_2 = a monotone ratio never exceeds its limit. **THE DESIGN SECRET: c is DEFINED as the ratio's boundary limit** — strict inequality everywhere, zero numerics. (d24's constant is 432/π² = 24·c.) | the complete capstone recipe for OneLinePayment clause 2: our two axis-positive blocks, one Wronskian monotonicity (SigmaCurvature = the tools), the boundary limit computed exactly (pole residue) and USED AS the payment's constant — the measured 97.9% = the ratio strictly below its limit |
| `Dim8/ScaledMagic.lean` + `ForMathlib/FourierLinearEquiv.lean` | `scaledMagic` (g ∘ √2-scaling), `fourier_scaledMagic_zero = 1/16` (Jacobian c⁻⁸), `scaledMagic_ratio = 16 = 2^{d/2}`, `fourier_comp_linearEquiv` (dilation covariance) ✅ | **the adapter discipline**: the certificate lives at its natural scale, ONE small file bridges to the interface normalization; the dilation-covariance lemma is the formal scaling algebra our window-level (L = log x) transport runs on |
| `Dim24/MagicFunction/F/Sign/SignConditions.lean` | `f_cohnElkies₁/₂` ✅ | the d24 version (case split at √2, `BleadingCorrection`) |
| `Dim24/MagicFunction/F/BKernelAsymptotics.lean` | `tendsto_cancel_q2`, `tendsto_q1_coeff` (−10/(117π)) ✅ | constants FORCED by anomaly cancellation — the model for our normalization-by-pole-residue |
| `ModularForms/FG/Basic.lean` | `MLDE_F`, `MLDE_G` (structure constants 5, 7 over 12), `serre_D` algebra, `FmodGReal` ✅ | the σ-line positivity engine's ODEs |
| `ModularForms/FG/Positivity.lean` | `F_pos`, `G_pos`, `SerreDer_22_L₁₀_pos` ✅; `negDE₂_pos`, `L₁₀_SerreDer`, `SerreDer_22_L₁₀_SerreDer`, `SerreDer_22_L₁₀_form` 🔒 | Wronskian-curvature positivity — the (P) backbone |
| `Dim24/Inequalities/*` (method, not statements) | `powGeomTerm` + `tsum_powGeomTerm_tail_le_two_mul`, `absBoundQ`, `intervalLB` + `eval₂_polyOfCoeffs_ge_intervalLB`, the `ZVArith` ℤ-list DSL, `q_le_one_div_535`, `r_le_one_div_23`, ε = 10⁻⁵⁰ budget partition | the certified-numerics idiom if closed forms resist: Sage generates tables, `decide` certifies heads, geometric majorants kill tails |
| `ModularForms/ThetaDerivIdentities.lean` | the five-move template (error terms → swap pair under S → invariant norm form → cusp form < wt 12 = 0 → descent); `theta_h = f₂² + f₂f₄ + f₄²`, `B² − AB + A² = 3E₄` ✅ | the identity-killing method for any modular identity we need |
| `ModularForms/CSqrt.lean`, `ForMathlib/FourierPhase.lean` | `csqrt_pow_24 = z¹²`, phase norm-inertness ✅ | branch/phase hygiene in transforms |

## Level 5 — equality forcing (contingent; template complete upstream)

| File | Declarations | Use |
|---|---|---|
| `CohnElkies/EqualityCaseVanishing.lean` | `tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero`, `tight_forces_of_sub_re_eq_zero` ✅; `term_eq_zero_of_tsum_eq_zero_of_nonpos` 🔒 (or Mathlib `hasSum_zero_iff_of_nonneg`) | zero slack ⟹ every dual term vanishes |
| `Dim24/Uniqueness/BS81/Thm15/*` (Lemmas 16–21) | the counting-forces-Golay chain; `forcing_parameters_codeFromLattice`, `isExtendedBinaryGolayCode_codeFromLattice` ✅ | equality ⟹ configuration forced onto the root set |
| `.../Thm15/Lemma21/LeechIsometry.lean` | `CodeFromLattice`, `exists_codeFromLattice`, `latticeL_isometric_leech`, `latticeShell4_eq_leech_min_vectors` ✅ | the uniqueness landing |
| `Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/*` | rootless ⟹ θ = E₄³ − 720Δ ⟹ q²-coeff = 196560 (the weight-12 one-dimensionality kill) ✅ | the CHEAP route (≈10 files) if "Leech is forced" is ever needed |

---

## The 🔒 list (one-line public edits, when first needed)

**DISCHARGED 2026-07-03 night — all six flipped public, plus
`hasDerivAt_tsum_fun_core` (TSumDerivWithin): seven entries in
`PACKAGE_EDITS.md`, every module + downstream green, zero collisions.**
Historical list: `negDE₂_pos`, `L₁₀_SerreDer`, `SerreDer_22_L₁₀_SerreDer`,
`SerreDer_22_L₁₀_form` (FG/Positivity.lean) · `DivDiscBound_pos`
(PolyFourierCoeffBound.lean — NB: namespaced, qualify as
`MagicFunction.PolyFourierCoeffBound.DivDiscBound_pos`) ·
`term_eq_zero_of_tsum_eq_zero_of_nonpos` (EqualityCaseVanishing.lean —
qualify under `SpherePacking.CohnElkies`). Recipe for future needs:
`lemma` → `public lemma`; defs needing transparency get
`@[expose] public def`. One edit, one build, one line in
`PACKAGE_EDITS.md`. Standing caveat: lean-lsp search sees PUBLIC only —
corpus hunting is raw grep.

## THE HOUSE STYLE (Tom, 2026-07-03 night: "a nice and tight lean on
sphere packing with Riemann")

**This tree is CORPUS-FIRST.** The artifact's story is that Riemann was
always inside the packing proof — so every module prefers the corpus's own
engines (imported, audited, one glue layer) over re-derivation AND over
wholesale 428 porting. 428 is the workshop/reservoir: port from it ONLY
when a task pulls a piece the corpus cannot have (the arithmetic/window
side — primes, Mellin, von Mangoldt are shown-absent from the package).
Tonight's calibration: BalanceLimit + PerPlace ported (prime-side, no
corpus twin); the digamma layer built corpus-first (TSumDerivWithin's
deriv-of-tsum engine, the 🔒 flips); the receipt identities written as
thin native lemmas. Keep the tree TIGHT: fourteen-ish modules that read
as one argument, not sixty-five that read as a workshop. Exploration of
the corpus's unmined subtrees is part of the campaign, not a detour —
the two most load-bearing next: `Dim24/Inequalities` beyond the realm
report (the certified-numerics idiom = the middle regime's engine) and
`Gegenbauer24/PSD` as the Gram/feature-map model for the mountain.

## Rules of use

1. Search this manifest (and the package, under MATH names) before writing
   any lemma. If it exists: import; if hidden: 🔒-edit; only a shown "no"
   earns new code.
2. The dependency map (`428/PACKING_DEPENDENCY_MAP.json` +
   `scripts/query_dependency_map.py`) answers upstream/downstream closure
   questions mechanically.
3. Full inventories per subtree live in the ledger's realm reports
   (MagicFunction · BS81/Uniqueness · Inequalities · the reading record).
