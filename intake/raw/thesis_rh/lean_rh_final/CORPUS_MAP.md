# CORPUS_MAP.md — knowing what's in there

*The cherry-picking instrument (Tom, 2026-07-03: "you have to know what's
in there"). Two layers: this file = the JUDGMENT layer (per-subtree
verdicts from the reading record, campaign relevance, honest UNREAD
flags); `CORPUS_MAP.generated.md` = the MECHANICAL layer (every file,
every public declaration with line numbers, hidden-declaration counts —
regenerable by script). Standing caveat: lean-lsp search sees PUBLIC
only; the corpus is 3,970 public + ~2,875 hidden declarations (42%
invisible) — raw grep is the instrument; 🔒 one-line publicize on need
(PACKAGE_EDITS.md).*

Coverage legend: **WHOLE** = read end-to-end, in the ledger's reading
record · **REALM** = realm-report coverage (systematic, not line-by-line)
· **PART** = load-bearing files read whole, rest surveyed · **SURVEY** =
declaration surface only · **UNREAD** = honest flag.

## Basic/ — packing foundations [PART]
Definitions, density, periodic packings. `PeriodicPacking/
PeriodicConstant.lean` WHOLE (2026-07-03): the periodization engine —
THE WINDOWS-SUFFICE TWIN (the density half of our one cite axiom has its
worked template here). Rest of Basic/ SURVEY-level. Campaign: the axiom
campaign's density step; lattice/domain glue (`dist_le_of_disjoint_ball_
subsets`, cube volumes, `finite_lattice_in_ball`).

## CohnElkies/ — the LP bound + Poisson + the equality case [WHOLE-ish]
`Prereqs` (Poisson = Mathlib-native wrapper; the conjugate-pairing atom;
the ∫=0 ⟹ f≡0 kill), `LPBound` (dimension-generic; THE assembly
template: sign kills off-diagonal → Poisson → conjugate-pair → keep
m = 0), `LPBoundAux`/`LPBoundCalcLemmas`/`LPBoundSummability` (the three
calc atoms), `EqualityCaseVanishing` WHOLE (768 ll — tightness forces
everything; the (P)-sharpness template), `PoissonSummationSchwartz/*`
(the periodize→descend→invert engine), `DualSubmoduleDiscrete`.
Campaign: weilForm's derivation mirror; Saturation's ancestor; the
LatticeModel's engine.

## Contour/ — the involution's integral mechanics [PART]
`MobiusInv/{Basic,LineMap}`, `ContourChange`, `PermJ12*` (the generic
Fubini-to-contour template; the ± cocycle-sign variants = the Fourier
eigensectors decided at leg level; the C² homotopy licensing "shift the
line past the poles"). Campaign: W3's contour toolkit; eig_a/eig_b's
engine. UNREAD: some leaf perm files.

## Dim8/ — the d8 magic function [PART]
`MagicFunction/g/CohnElkies/{SignConditions,IntegralA,IntegralB,IneqA,
IneqB,IneqCommon}` WHOLE (the 300-line capstone endgame; c = 18/π²
DEFINED as the boundary limit — THE design secret), `a/Schwartz/Basic`
WHOLE (582 ll — the assembly blueprint), `ScaledMagic` (the adapter
discipline). **UNREAD: `g/CohnElkies/AnotherIntegral/` (A′/B′ — the
u < 2 continuation; 160b stands on it — priority read).** `MainTheorem`
(30 ll, read). Campaign: the payment inequality's d8 recipe; 160b.

## Dim24/ — the d24 world [REALM + PART]
- `MagicFunction/` REALM (A/B whole, F core): eig_a/eig_b by leg
  permutation; the renormalization-shaped cancellation
  (BKernelAsymptotics = THE WARD IDENTITY, constants forced as limits);
  the sharpness pairing (orders differ by one at r = 2); the Laplace
  representation `f_eq_laplace_A` (u > 2) + kernels + Sign/Aux (the
  432 identity); `MkRadial` (THE DOOR for windows). UNREAD: the deep
  SpecialValues/DerivTwoLaurent leaves (18 files, surveyed).
- `Inequalities/` REALM (~65/143 read): the certified-numerics engine
  (six stages; ε = 10⁻⁵⁰ budget; ZVArith DSL; head tables + geometric
  tails). Campaign: the middle regime's certification idiom. UNREAD:
  ~78 leaf files (mechanical instances).
- `Uniqueness/BS81/` REALM (~85%): design → code → COUNTING FORCES
  GOLAY → Witt/octads → isometry; `LP/F24` + `Thm13Certificate` (the
  kissing certificate: f24(1)/a₀ = 196560); `LP/Gegenbauer24/PSD` WHOLE
  (11 files — the Fischer metric-design → sl₂ → Gram-PSD: THE MOUNTAIN'S
  BLUEPRINT, the Delsarte assembly); `Rigidity/Classify` (the
  weight-12 kill route, ~10 files).
- `LeechLattice/` SURVEY + Defs WHOLE (2026-07-03): the concrete integer
  Leech, decide-certified congruences, exact ℚ-inverse unimodularity,
  the Golay-shadow norm bound. **UNREAD: Norm.lean full read (1,271 ll)
  — named follow-up.** Campaign: the golden-terminus module's carrier.
- `MainTheorem` (42 ll, read): constant 24 + uniqueness.

## ForMathlib/ — the utility layer [PART]
`RadialSchwartz/{Cutoff,Multidimensional,OneSided}` (half-line profiles
→ Schwartz on any inner-product space: the windows' door),
`FourierLinearEquiv` (dilation covariance), `IntegrablePowMulExp` (the
Γ-integrand toolkit), `SigmaBounds`/`SigmaSummability` (WHOLE — the
σ-derivative discipline), `FourierPhase` (norm-inert oscillation).
UNREAD: assorted small leaves.

## Integration/ — [WHOLE]
`InvChangeOfVariables` (t ↦ 1/t Jacobian, the weight-shift algebra).

## MagicFunction/ — [WHOLE]
`PolyFourierCoeffBound` (904 ll — explicit-constant remainders;
`DivDiscBound_pos` now public).

## ModularForms/ — the shared engine room [PART, largest]
READ WHOLE: `FG/{Basic,Positivity,Inequalities}` (the MLDE 2-cycle with
structure constants {5,7}/12; the σ₁/σ₃ coefficientwise positivity; the
ratio-monotonicity method — clause 2's engine, now public),
`E2/Transform` (the anomaly = residue of order-exchange),
`PhiTransform(Lemmas)` (the split square 12/36), `ThetaDerivIdentities`
(the five-move identity-killing template; B²−AB+A² = 3E₄),
`Delta/ImagAxis` (η²⁴; the log-sum↔product bridges; two-sided cusp
decay), `Cauchylems` (mirror-paired conditional summation),
`LimUnderLemmas` (the symmetric-sum vocabulary), `TSumDerivWithin`
(deriv-of-tsum; core now public), `LogDerivLemmas` (the import hub +
logDeriv_eqOn_iff usage), `Lv1Lv2Identities` (E₄ = the hexagonal norm
form on the swap pair), `Psi/{Defs,ImagAxis}` (the {7,7,2} raw; axis
positivity crossing the reflection), `EisensteinBase` (:570 the
locally-uniform product upgrade; sigma_bound at :300),
`DimGenCongLevels/{NormReduction,NormTransfer}` (the level-descent
engine). SURVEY: `JacobiTheta`, `Eta`, `MultipliableLemmas`,
`Derivative` (uses read), `CuspFormIsoModforms`, `qExpansion` layers.
UNREAD: several mid-size leaves (see generated map for the list).

## Tactic/ — [UNREAD]
`FunPropExt` and friends — proof infrastructure, read on demand.

---
*Maintenance: regenerate the mechanical layer after any package edit;
update this layer when a subtree's coverage changes. The reading record
(proof.md) stays the source of truth for WHAT was learned; this map is
WHERE things are.*
