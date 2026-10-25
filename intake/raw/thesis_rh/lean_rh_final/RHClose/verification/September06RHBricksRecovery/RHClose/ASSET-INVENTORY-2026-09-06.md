# Available assets: RHClose and the wider corpus

**Current RH connection map:**
[RH-BRICK-CONNECTIONS-2026-09-06.md](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/RH-BRICK-CONNECTIONS-2026-09-06.md>)
maps existing inputs to outputs across the RH libraries and SpherePacking,
includes ignored RH source trees and exact duplicate locations, and records
fresh checks of selected existing results. It corrects one unnecessary bridge:
a finite Weil certificate's sign already transfers to the Pólya gap through
the existing multiplication/window identity. The latest map keeps RH as the
target and treats old proof ledgers as historical context.

Updated 2026-09-06. This is a curated inventory of capabilities, with current
source inspection and selected Lean checks. It supplements the existing maps;
it is not an exhaustive new audit of every declaration. Two GPT-5.6-Sol agents
audited the local math and SpherePacking groups; root audited arithmetic,
certificates, and comparison tools.

**Verification labels:** **MCP today** means a selected declaration passed this
inventory pass's guarded Lean MCP axiom check. **Earlier checked** refers to
the linked existing receipts. **Source inspected** means the current statement
was read, without a fresh transitive axiom audit. **Computation/notes** means
external arithmetic, paper calculations, or proposed interpretations; the
linked report distinguishes them.

The latest accepted adapters prove the fixed compact moving-profile prime-sum
estimate and normalized two-translate rate limit, using the existing PNT,
Abel summation, and interval substitution. All 24 public declarations passed
the combined axiom audit and all 11 guarded MCP requests passed. The actual
Pólya-cutoff adapter, full prime-rate summability/limit, and sharp energy
comparison remain open. See the
[moving-weight checkpoint](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/POLYA-MOVING-WEIGHT-2026-09-06.md>).
Counts include definitions and specializations, not only new mathematics.

The preceding accepted prime-tail additions provide audited weak and quantitative
PNT inputs, the actual continuum rate limit `1/8`, fixed-finite-prime escape,
moving von Mangoldt block mass, and an exact finite Abel identity with a
uniform weighted error bound. All 26 public declarations passed the combined
axiom audit and all 18 guarded MCP checks passed. The compact moving-weight
substitution is now supplied by the later adapters above. See the
[prime-tail checkpoint](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/POLYA-PRIME-TAIL-2026-09-06.md>).
The existing quantitative PNT proof has clean dependencies; porting the older
StrongPNT project is unnecessary for this input.

The preceding additions are the actual normalized Pólya probability measure,
its exact variance identity, and normal contraction of the full Pólya energy.
All 36 declarations in that swing passed the axiom audit and 11 guarded MCP
checks. The same swing verifies a counterexample to the proposed pointwise
kernel shortcut. See the [probability and contraction checkpoint](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/POLYA-PROBABILITY-CONTRACTION-2026-09-06.md>).
The sharp `1/8` gap remains unproved.

## Existing catalogs and where to look

| Catalog | What it indexes |
| --- | --- |
| [LIBRARY_MAP](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/LIBRARY_MAP.md>) | Project-owned analytic, arithmetic, matrix, oscillator, and transport modules. July descriptions and counts are historical. |
| [CORPUS_MAP](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/CORPUS_MAP.md>) and [generated declaration map](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/CORPUS_MAP.generated.md>) | Vendored SpherePacking capabilities, inspection coverage, and declaration lookup. |
| [SpherePacking declaration index](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/index/SPHEREPACKING-INDEX.tsv>), [inequalities](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/index/SPHEREPACKING-INEQUALITIES.tsv>), [purpose map](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/index/SPHEREPACKING-PURPOSE.tsv>), [toolbox](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/index/SPHEREPACKING-TOOLBOX.tsv>) | Searchable mechanical indexes. The rows include definitions and other declarations, not only theorems. |
| [Dependency map](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/DEPENDENCY_MAP_2026-09-03.md>) | Imports and module organization. An import edge does not establish a theorem's proof dependency or soundness. |
| [Wider number-theory inventory](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/../../14_number_theory/rh_proof/LIBRARY_INVENTORY.md>) | SpherePacking, RHcurves, strongpnt, and Mathlib resources across the older proof workspace. |
| [Cross-corpus reuse audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CORPUS-REUSE-2026-09-06.md>) and [parent thesis audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/PARENT-CORPUS-ENTROPY-2026-09-06.md>) | Hecke/FLT/curves and thesis-wide entropy, lattice, spectral, and physical material. Some status/agent-owner prose predates later work. |

## Concrete mathematical tools

| Capability | Current asset and useful output | Verification and scope |
| --- | --- | --- |
| Finite matrix positivity | [GramWitness](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/GramWitness.lean:28>): `quadform_nonneg_of_factor_witness` turns a supplied `M=LᵀL` factorization into nonnegative quadratic forms. | **MCP today.** General finite sum-of-squares checker. |
| Rational weighted matrix certificates | [RamanujanCertificate](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/Confluence/RamanujanCertificate.lean:44>): `deligne_of_certificate` transports a rational LDLᵀ certificate with nonnegative pivots to real PSD. | **MCP today.** General Brandt-system checker; certificate data are inputs. Its concrete B167 certificate uses bound 3. |
| Finite-to-function-space certification | [FiniteCertificate](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/FiniteCertificate.lean:513>): `headCertificate_of_finite` and `stability_band_of_finite` combine an even-polynomial block estimate, Taylor tails, complement control, and a Schur inequality. | **Source inspected.** Gives all-window positivity within a fixed band once the explicit finite and remainder bounds hold. This is substantial existing machinery to reuse. |
| Quantitative operator comparison | [HeckeBridge](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/HeckeBridge.lean:204>): relative form/eigenvalue sandwiches with factor `δ/(1−δ)`; block versions and eigenspace preservation under commutation. | **Source inspected.** Relative-error hypotheses must be proved for the chosen operators. |
| Arithmetic convolution | [CombBridge](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/CombBridge.lean:27>): `vonMangoldt_mul_sigma_one`, the all-index identity `Λ * σ₁ = log * id` under Dirichlet convolution. | **MCP today.** Exact arithmetic reindexing; not an inequality. |
| Finite class-number examples | [ClassNumberComb](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/Confluence/ClassNumberComb.lean:32>): rational Hurwitz table, five Kronecker–Hurwitz instances, and the zeta(-1) endpoint. | **Source inspected.** The table defaults to zero outside its listed values; it is not an all-discriminant class-number theory. |
| Weighted real spectra | [EichlerMetric](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/Confluence/EichlerMetric.lean>): `quasi_hermitian_real_spectrum`, positive diagonal symmetrization, and the level-167 example. | **Source inspected.** General finite spectral-reality theorem under the Eichler relation. Already used by TowerSystem and SpectralDoor. |
| Local analytic square | [Oscillator](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Oscillator.lean>): `casimir_nonneg` proves positivity of the integrated `−f''+f/4` form on the stated smooth compact-support domain. | **Source inspected.** A genuine factorization theorem for this local operator. |
| Modular sign propagation | [Derivative](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/ModularForms/Derivative.lean:704>): `antiSerreDerPos` propagates eventual positivity using holomorphy and a positive Serre derivative. | **Source inspected.** Generic sign-propagation principle with explicit hypotheses. |
| Fixed modular positivity and ratios | [SigmaLinePositivity](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/Confluence/SigmaLinePositivity.lean>) and [FG inequalities](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/ModularForms/FG/Inequalities.lean>): Wronskian-curvature positivity, MLDE formulas, and the antitone F/G ratio. | **Source inspected.** Strong fixed-function statements; Sigma's positivity wrapper reuses SpherePacking. |
| Harmonic/Gram lower-bound certificates | [Gegenbauer dual certificate](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/DualCertificate.lean:101>): a finite nonnegative Gegenbauer expansion gives a Delsarte lower bound `a₀·card(C)²`. | **Source inspected.** Current API concerns unweighted finite sets of unit vectors in dimension 24. |
| Fourier packing bounds and equality | [Cohn–Elkies LPBound](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/CohnElkies/LPBound.lean:586>) and [EqualityCaseVanishing](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/CohnElkies/EqualityCaseVanishing.lean:26>): Fourier-sign packing bounds, plus generic zero-sum vanishing and packing rigidity results. | **Source inspected.** Equality extraction becomes useful after an equality is established; it does not supply a quantitative stability constant. |
| Scalar convergence and local root algebra | [EtaNormPSeries](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/EtaNormPSeries.lean>), [WindingFace](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/Confluence/WindingFace.lean>), [DressingWinding](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/DressingWinding.lean>). | **Source inspected.** P-series threshold, conditional quadratic-root counts, and shifted-series identities. The winding-named files do not formalize the argument principle. |
| Formal transport symmetry | [TransportSymmetryKernel](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/TransportSymmetryKernel.lean>): the symmetrized integrand is a total derivative. | **Source inspected.** Pointwise product rule; operator domains and integrated boundary cancellation are separate obligations. |

## RHClose, entropy, and wider thesis resources

| Asset family | What is already available | Current evidence |
| --- | --- | --- |
| Earlier continuum-prime comparison | July's `175b_weighted_absorb_room` and the registered 175c partial-summation test already compare the prime comb to the `exp(u/2)` continuum density. | **Computation/notes:** [corrected July ledger](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/proof.md:17422>). The original room test omitted low-end-offset bookkeeping; no 175c source/receipt was found in the searched inventory. [Reuse audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06PolyaExteriorReview.md:152>) identifies the exact difference between its autocorrelation and the present weighted jump. |
| Earlier Lévy energy identity | September's `255_levy_energy_identity` already rewrites the unweighted archimedean form as translation differences; the current weighted identity and energy-limit modules supply the formal ingredients. | **Computation/notes** for the [old experiment](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/255_levy_energy_identity.sage>); accepted Lean receipts below cover the weighted modules. The proposed `L₀+E_cont=Var/8` assembly remains unformalized. |
| Existing graph-form and compression comparisons | 094 tests a log-lattice-to-Satake graph Gram map; 070b/073/074 provide q-lattice, Euler–Maclaurin, and Poisson approximation work. | **Computation/notes:** [comparison audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06ExistingComparisonReuse.md>). The corrected ledger rejects the 094 sampler; the q-lattice arithmetic coupling remains open. Later 077/079/100/101 do not supply a repaired all-window form map. |
| Pólya weighted energy | Actual infinite prime and archimedean jump energies, summability, cutoff limits, exact weighted Weil identity, and quotient-window coverage. | **Earlier checked:** [accepted six-module checkpoint](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/POLYA-ENERGY-LIMIT-2026-09-06.md>) and [43-declaration acceptance manifest](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06PolyaEnergyLimits.accepted-manifest.json>). The sharp inequality remains unproved. |
| Reversible graph entropy | [GraphRelativeEntropy](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/GraphRelativeEntropy.lean:90>) and [EvolvingBrandtEntropy](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/EvolvingBrandtEntropy.lean:135>) give exact reverse-log entropy dissipation, including symmetric time-varying rate multipliers. | **Earlier checked:** [graph MCP record](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06GraphRelativeEntropy.mcp.md>) and [evolving-rate MCP record](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06EvolvingBrandtEntropy.mcp.md>). These provide dissipation identities, not a uniform rate under arbitrary rate rescaling. |
| Exact lattice-shell arithmetic | [HomShellFinite167](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HomShellFinite167.lean:37>) and [HomShellArithmetic167](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HomShellArithmetic167.lean:146>) certify all 225 explicit norm-two shells, reduced-norm interpretation, and the Brandt conductance/energy formulas. | **Earlier checked:** [finite acceptance](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06HomShellAcceptedManifest.json>) and [arithmetic MCP receipt](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06HomShellArithmetic167.safe-mcp.json>). Full ideal-class classification is outside these statements. |
| Hecke operators and finite-field curves | Existing Hecke tower definitions and photon factor identity, RHcurves hyperelliptic point-count bounds, plus the FLT abstract Hecke operator and partial local port. | [Exact paths and conditions](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CORPUS-REUSE-2026-09-06.md>). Port compatibility and theorem hypotheses must be retained; the older audit records differing Lean versions. |
| Fourier, theta, Poisson, Mellin, contour tools | SpherePacking's analytic infrastructure, QuaternaryTheta, and the existing RH explicit-formula modules. | Use the corpus maps above to select precise transform and integrability APIs. These were cataloged earlier, not all freshly checked here. |
| Chemical potentials | Positive-density graph chemical-potential calculations, imaginary-fugacity primon constructions, phase normalization records, and the saved phase-script audit. | [Recovered source inventory](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CHEMICAL-POTENTIAL-ROUTE-2026-09-06.md>) and [primon paper audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/PRIMON-PAPER-2026-09-06.md>). **Computation/notes**, alongside separately formalized graph entropy. |
| Two-shell and [111] geometry | Exact external E8 projection/adjacency checks, the 120/120 shell split, two-state quotient, Bloch parametrization, and existing Lean dot-product identities. | [Bloch/shell source and evidence map](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/BLOCH-SHELL-ROUTE-2026-09-06.md>). The geometric shell partition is not yet a Lean theorem merely because the arithmetic was checked externally. |
| Ricci, entropy, and UV/IR | Existing flow/entropy modules, finite graph obstructions, and thesis discussions of curvature and scale. | [Ricci/entropy audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/RICCI-ENTROPY-2026-09-06.md>) and [Turok entropy audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/TUROK-ENTROPY-BRIDGE-2026-09-06.md>). These notes distinguish mathematical inputs from physical identifications. |
| Vacuum stability, Kerr/Myers–Perry, Ward, scalar, double copy, Krein | Parent-thesis cell/Hessian calculations, conservation identities, operator proposals, and current correspondence material. | [Parent-corpus map](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/PARENT-CORPUS-ENTROPY-2026-09-06.md>) and [Kerr/vacuum audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/KERR-VACUUM-BRIDGE-2026-09-06.md>). The claimed physical identification with RH has not been established. |
| Current thesis evidence ledgers | Chapter-derived results inventory and the Turok correspondence verification ledger. | [Results inventory](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/../../notes/turok_send/results_inventory.md>) and [verification ledger](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/../../notes/Turok Correspondance/7_verification_ledger.md>). These track scientific claims and computations, not a blanket Lean proof status. |

## Corrections needed when reading older maps

- The older `Certificate.nearBlock_nonneg` is retained with a `sorry` and
  a comment reporting its refutation. Do not confuse it with the separate
  `FiniteCertificate` engine and its explicit complement/cross-term bounds.
- “Deligne by certificate” denotes a checker supplied with a certificate.
  “Winding” denotes conditional root algebra in the inspected files.
- Sigma's old visibility warnings are stale: the current vendored positivity
  declarations are public. Eichler's “unused” description is also stale.
- Some parent-corpus notes still describe shell enumeration as external or
  future work. The later HomShell receipts above supersede that status for
  the explicit finite lattices, without supplying ideal-class classification.
- Build/source counts in historical maps should not be presented as fresh
  counts or proof totals.

For selecting reusable components, the most actionable general tools found
here are **finite certificates with remainder control**, **Gram/LDL
positivity checkers**, **relative form comparison**, and **exact graph
dissipation**. Oscillator factorization and harmonic/Gram expansions are
additional analytic patterns with precisely specified domains. Each can be
looked up independently of a proposed RH proof route.

## Audit records and resource use

Follow-up on the user's lattice/Kerr/billiard hypothesis:
[Lattice and billiard audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/LATTICE-BILLIARD-AUDIT-2026-09-06.md>).
It recovers the icosian/E8, quaternionic billiard, and DeWitt-metric material
from the newer Turok notes, and distinguishes a possible packing-Hessian
route from the separate positive-process route. This is source research,
not a new Lean proof.

Detailed current inspections:

- [Arithmetic, certificates, comparison](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06InventoryArithmeticAudit.md>)
- [Five project-owned math groups — Sol](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06InventoryOwnMathAudit.md>)
- [SpherePacking groups — Sol](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06InventorySphereAudit.md>)

The three **MCP today** declarations all returned complete verification with
axioms exactly `[propext, Classical.choice, Quot.sound]` and no warnings.
[Raw MCP receipt](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06InventoryArithmetic.safe-mcp.json>)
contains source hashes and responses.

Root used the actual guarded Lean MCP, with a 4096 MiB cap and dependency
builds disabled. Both Sol agents performed read-only source audits and ran no
Lean processes. The MCP session exited zero; a subsequent host process check
found no Lean/Lake workers. No Lean source, chapter text, previous acceptance
manifest, or recovery snapshot was changed in this inventory pass. The older
maps are preserved.
