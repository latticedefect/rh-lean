# LIBRARY_MAP.md — the project's OWN two libs, inventoried

*Companion to CORPUS_MAP.md (which maps the vendored Sphere-Packing corpus).
This maps RiemannHypothesis/ (92 files) and ClassicalRH/ (113 files incl.
Confluence/ 82, Routes/ 3). Produced by read-only sweep 2026-07-11 (Explore
agent, verified spot-checks by the main session); sorry counts are GENUINE
code-position sorries (docstring mentions filtered); path flags from
FINAL_DEPENDENCY_MAP.json (07-04) corrected by live grep — THE MAP'S SORRY
COLUMN IS STALE (e.g. ArchKernel now 0/CLOSED, Close now 4). Trust grep.*

Legend: [ROOT] = on the Close→riemann_hypothesis minimal path (16 modules) ·
[wired] = in the Close closure, off minimal path · [build] = library umbrella
only · [leaf] = imported by nothing (standalone close/experiment) · sN = N
genuine sorries · ax = real axiom declaration(s).

## THE KIT PARAGRAPHS (what exists, how it could be used)

### ψ-system
NO project-side wrapper of the corpus Dim24 ψI/ψS {7,7,2} system exists —
a genuine rebuild/weld target (rebuild rule: the corpus objects live in
SpherePacking/Dim24/ModularForms/Psi). The "ψ" hits are (1) Chebyshev ψ in
PNTCite.lean (psi_div_self_tendsto_one, vonMangoldtMertensConstant_eq_neg_
eulerMascheroniConstant — the PNT citation layer on PrimeNumberTheoremAnd.
MediumPNT; one internal bridge sorry @611) and (2) digamma in ArchKernel/
GuinandWeil. The real project-side η weld: **EtaNormPSeries.lean** —
sorry-free: eta_norm_summable_iff / _of_gt_half / _not_summable_at_half —
**the η-Dirichlet norm converges IFF σ > ½: the critical line as the exact
convergence abscissa. ZERO consumers.**

### Leech
All sorry-free. GoldenTerminiLeech [ROOT]: sigma_L_order5, theta_L_golden,
G_L_eq_corpus_gram (order-5 isometry of the corpus Leech Gram; decide+kernel
74s). GoldenLeechWitness, GolayLeechChain (equality_case_lattice_is_leech),
NiemeierBackbone (theta_is_weight12_form, rootless ⟹ Leech),
LeechThetaE4Cubed (**leech_theta_eq_E4_cubed_sub_720_delta** — Θ_Leech =
E₄³ − 720Δ, the flagship identity, only reachable via axiom-carrying
GeometricRH imports), MatterOnsetRank24 [leaf] (first cusp form exactly at
rank 24).

### E8 / theta / self-duality
GoldenTermini [ROOT] (A_E8 order-5, G_E8_eq_corpus_gram). GeometricRH
re-exports the corpus optima (e8_optimal, leech_optimal, leech_unique,
theta_E8_is_E4) — carries ax geometric_prime_sieve. QuaternaryTheta
(**thetaSeries4_transform_S** — the d=4 Jacobi S-transform, UNUSED rung
between d=1 and d=8/24) and RankOneThetaViaLattice
(thetaSeries1_transform_S_imaginary_axis — the d=1 engine every close's
leg-1 leans on). ZetaThetaSelfDuality (ξ FE shares the theta engine).

### CDC faces / flows / winding
All sorry-free: CrystalDoubleCover(+251) (cover_is_double,
faces_even_degree, euler_count, cycles_bound_mod_two), CrystalFanoFlow(+251)
(flow_nowhere_zero, flow_in_quaternion_line, value_classes_10_5_6 / 13_10_9),
WindingFace (**root_count_dichotomy** — argument-principle roots-on-the-
critical-circle engine, duplicated in DressingWinding, wired into NO close),
WedgeIdentity (golden wedge/unit obstruction).

### Certificate / positivity kit (the strongest sorry-free cluster)
DelignePSD167 + DelignePSD167Kernel (the LDLᵀ certificate; Kernel = pure
trio, powers the one-axiom close). **RamanujanCertificate.deligne_of_
certificate** — LDLᵀ ⟹ PSD for ANY BrandtSystem (the abstract socket the
windowed-KH program should feed with class-number-teeth certificates).
SharpRamanujan167 (sharp cuspidal bound, deflation, no spectral theorem).
TowerSystem (BrandtSystem, forced_real_spectrum). GramWitness (both libs).
LPBoundEngine (both: lp_bound_generic, packing_constant_8/24, lp_rigidity).
Certificate.lean [ROOT, s1] + Close.lean [ROOT, s4] hold the WindowCertificate
sockets (the Delsarte assembly is proved; the per-level instantiation is the
arithmetic joint).

### Operator / transport kit
Transport (both libs; TransportHypothesis Prop + riemann_hypothesis_
confluence — the spectral joint's conditional close, sorry-free).
TransportSymmetryKernel (symmetrized_combination_eq_total_deriv).
**EichlerMetric (quasi_hermitian_real_spectrum, B167R_real_spectrum — proved
real-spectrum from the Eichler pairing; candidate feed for the Transport
joint's per-level half).** EMap, Oscillator [ROOT] (ladder + casimir_nonneg),
DressingIdentity/DressingWinding, BornConservation.

### Comb / arithmetic kit
CombBridge (Λ∗σ₁ = log∗id, both libs). **ClassNumberComb (hurwitzH, kh_one..
kh_five, H_zero_eq_zeta_neg_one — the windowed-KH seed).** CombEval
(eval_two..five). MassZetaWeld (mass_is_zeta_value, mass_zeta_identity).
SigmaSpine/SigmaTower/PhotonLine (sigma_localization, tower_line_brandt/e8/
leech, ward_row_sums). CascadeHecke (ax×3: brandt_167, cascade_pairing_22/16).
KestenMcKay (ax×1: km_log_potential_formula; EichlerSelbergHypothesis def).
HasseBound, ChebyshevIhara (ihara_eq_scaledU), IharaSubstitution
(critical_line_gives_critical_circle), OnoSaad (s3 + ax×3 — the Hurwitz
class-number trace route, UNFINISHED: hurwitzClassNumber := sorry),
GoldenIrrationality, LucasSpine, PentagonalPhase, MonsterBridge,
HurwitzMembership (hurwitz_is_mellin_of_kernel).

### Payment / envelope kit
Payment [ROOT, s0] (mirrorMode, oneLinePayment_of_confined_mirror).
PaymentRegimes (**s3** — the three regime bounds ARE the open payment gaps).
PaymentEnvelope (s0), PaymentFG (s1 — one Rosser–Schoenfeld bound),
PaymentCompact (s0 — the continuity+compactness floor engine), PaymentTeeth
(s2), EnvelopeDecomposition (s3 — the analytic leaves), CombFloor (s0),
BumpWire + BumpSecondDeriv (s0 — cosTransform ≤ ‖g″‖₁ machinery), 
MultiplierFloor (s0), Collapse [ROOT, s1], Saturation (s0), MirrorDensity (s0).

## AXIOM CENSUS (real axiom declarations, whole tree)
- RiemannHypothesis lib: WeilForm.weil_criterion_windows (the Weil-1952
  cite, retirement in flight via the knife); Closed.stability_theorem_2026
  [leaf, the held citation close].
- ClassicalRH lib: WeilFromPhysics.sigma_localization_from_resolvent (THE
  one-axiom close's axiom) · GeometricDeligne.sphere_packing_ramanujan_bridge
  · GeometricRH.geometric_prime_sieve · WickFunctionalEquation.weil_
  positivity_implies_rh · MarkovReflection.rh_from_markov (broken file) ·
  MembershipTarget.brs_corollary_1_1 · ExplicitFormulaAxiom.explicit_
  formula_windows · StabilityTheorem.weil_criterion_windows (Confluence twin)
  · KestenMcKay.km_log_potential_formula · CascadeHecke ×3 · OnoSaad ×3 ·
  WeilExplicit ×3 · Routes/HeckeOperator ×3 (quarantined).
- NOTE: the pure-trio ConfluenceClose path touches NONE of these.

## GENUINE SORRY CENSUS (code-position, live grep 2026-07-11)
Close 4 · Retirement 4 · PaymentRegimes 3 · EnvelopeDecomposition 3 ·
OnoSaad 3 · Routes/HeckeOperator 3 · PaymentTeeth 2 · Certificate 1 ·
Collapse 1 · ExplicitFormula 1 · KnifeConstruction 1 (line 2027) ·
KnifeT34 1 (line 463 — the r < -t; the knife's last) · PaymentFG 1 ·
RouteBridges 1 · MarkovReflection 1 · PeriodicPackingTorus 1 · ProofChain 1
· PNTCite 1 (internal bridge). Everything else: ZERO.

## TOP 10 UNDERUSED ASSETS (sorry-free, axiom-free, off every close's path)
1. RamanujanCertificate.deligne_of_certificate — the abstract PSD-by-
   certificate socket; the windowed-KH program's target.
2. ClassNumberComb.kh_* + H_zero_eq_zeta_neg_one — the class-number teeth.
3. EtaNormPSeries.eta_norm_summable_iff — ½ as exact convergence abscissa;
   zero consumers.
4. EichlerMetric.quasi_hermitian_real_spectrum — real spectrum from the
   Eichler pairing; candidate Transport-joint feed.
5. Oscillator.casimir_nonneg + TransportSymmetryKernel.symmetrized_
   combination_eq_total_deriv — proved positivity/exactness pair.
6. WindingFace.root_count_dichotomy — roots-on-circle engine, unconsumed.
7. LeechThetaE4Cubed.leech_theta_eq_E4_cubed_sub_720_delta — the exact
   Θ_Leech identity, only reachable through an axiom-carrying import today.
8. RankOneThetaViaLattice + QuaternaryTheta S-transforms — the d=1 (used)
   and d=4 (unused) rungs toward d=8/24.
9. SigmaLinePositivity.wronskian_curvature_positive — the MLDE curvature
   certificate, unconsumed.
10. CrystalFanoFlow.flow_in_quaternion_line + CrystalDoubleCover.cycles_
    bound_mod_two — Ward-as-geometry, carried but not load-bearing.

*Maintenance: regenerate after major landings; the full per-file tables live
in the 2026-07-11 inventory report (session transcript) and can be
regenerated by the same sweep. proof.md remains the source of truth for WHAT
was learned; this map is WHERE things are.*
