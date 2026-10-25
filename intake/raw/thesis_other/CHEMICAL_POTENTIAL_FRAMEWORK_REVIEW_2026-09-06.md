# Chemical potentials across the framework — reading and first joint-source tests

Follow-up: [rigorous Sage tests with exact source classification and certified oscillator bounds](</Users/tbids/Projects/New Physics/thesis_final/CHEMICAL_POTENTIAL_SAGE_TESTS_2026-09-06.md>).

Further follow-up: [the actual Ricci flow, its chemical-equilibrium step principle, induced phase evolution, and exact integrability obstruction](</Users/tbids/Projects/New Physics/thesis_final/CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP_2026-09-06.md>).

6 September 2026. The earlier phase-first experiment was premature. This review follows the existing connections through the canonical chapters and their calculation sources before choosing further applications. It records a review of the relevant sections and receipts, not a line-by-line certification of every chapter. No chapter text was changed during this work.

**The substantive next step is to specify how sources act across sectors.** The local Euler-factor correspondence, modular-corner character rows, four-condensate picture, cross-Hecke traces, mass/g−2 partition-function equations, and walk-to-heat transform already exist. Repeating them would not extend the framework. The tests below instead ask whether the existing trace relations become connected responses of an explicit ensemble, and whether a literal source at a CM corner reaches the golden sector.

**1. What the broader reading establishes as the starting point**

This table maps existing work. Its physical interpretations retain the qualifications in the cited chapters and later audits.

| Chapters | Existing construction reviewed | What a chemical-potential application should do next |
|---|---|---|
| [1](</Users/tbids/Projects/New Physics/thesis_final/01_introduction/chapter.md>), [2](</Users/tbids/Projects/New Physics/thesis_final/02_background_sm_precision/chapter.md:865>), [3](</Users/tbids/Projects/New Physics/thesis_final/03_background_modular_lattices/chapter.md>) | Primon thermodynamics, modular arithmetic, and the proposed common generating object. Ch2 already tests Sato–Tate across primes below 4000; both cuspidal orbits have the expected generic statistics. | Preserve the individual joint Hecke data. Another marginal phase histogram will not distinguish the sectors. |
| [4: seam](</Users/tbids/Projects/New Physics/thesis_final/04_substrate/chapter.md:932>) | The two CM corners, their modular stabilizers, the level cover, root-number/parity distinction, photon exclusion, Kesten–McKay limit, and golden eigenvectors vanishing at CM cells. | Define the source operator that implements each corner character; distinguish a character insertion from a potential localized at the corresponding graph vertex. |
| [4: shells](</Users/tbids/Projects/New Physics/thesis_final/04_substrate/chapter.md:4531>), [dimensional ladder](</Users/tbids/Projects/New Physics/thesis_final/04_substrate/chapter.md:4816>) | Two 120-root shells; same-shell/cross-shell adjacency; Bloch-state and population distinctions; Gaussian/Eisenstein/icosian stages. | Separate real population bias, arithmetic phase twist, and coherent shell mixing. An angular source should have a specified action on the shell space. |
| [5](</Users/tbids/Projects/New Physics/thesis_final/05_brandt_hamiltonian/chapter.md:2561>) | Weight-two local Euler factors and the finite Brandt determinant; a precision note already limits the relation to Hartnoll–Yang. The existing level-selection and height constructions must be retained. | Carry the half-unit normalization shift, the photon factor, the form label, and the level label throughout a joint construction. |
| [6](</Users/tbids/Projects/New Physics/thesis_final/06_alpha/chapter.md:774>) | Eight constraint rows; modular-corner interpretation; Weil representation; the 4×3 digit table and its margins/moments. Literal corner theta-coefficient guesses have already failed. | Derive a source-to-margin map. The rows alone do not produce the per-particle right-hand sides. Do not rerun the registered theta/eta guesses. |
| [7](</Users/tbids/Projects/New Physics/thesis_final/07_mass_spectrum/chapter.md:1493>) | g−2 fixed points, golden heights, subtractive families, quarks as differences between Hecke operators, and cross-sector mixing claims. | Derive mixed response coefficients from a stated action; obtain particle dependence from source/defect data rather than supplying a different RHS table for each particle. |
| [8](</Users/tbids/Projects/New Physics/thesis_final/08_gauge_group_fcc/chapter.md:1382>) | Fano gauge/matter partition, color triality, root interaction tables, and the exceptional-group ladder. T5 acts as −I on the golden pair; the chapter distinguishes its role from the three resolving frequencies. | Establish actual conserved charges and their representation. A discrete Z3 projection does not by itself implement the full SU(3) singlet constraint or confinement dynamics. |
| [9](</Users/tbids/Projects/New Physics/thesis_final/09_strong_yangmills_qed_precision/chapter.md:770>), [15](</Users/tbids/Projects/New Physics/thesis_final/15_self_energy_synthesis/chapter.md:119>) | Four condensates at q=2,3,5,7; diagonal trace squares; paired cross-Hecke identities. | Test the full response matrix, including connected subtraction and the photon contribution. These are not fixed by the diagonal trace squares. |
| [10](</Users/tbids/Projects/New Physics/thesis_final/10_sm_lagrangian/chapter.md>), [action audit](</Users/tbids/Projects/New Physics/thesis_final/10_sm_lagrangian/sage/_out/independent_chapter10_audit.md>) | Several scalar actions share or approximate a fixed point but have different derivatives. The audit already includes the delta term needed by the full alpha equation. | Choose the action and source normalization before interpreting its Hessian as a gauge coupling or a mixing angle. |
| [11](</Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/chapter.md>), [heat-kernel work](</Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/GR_HEAT_KERNEL_ENTROPY_PROBE.md>) | Exact walk/Chebyshev/Bessel/heat/resolvent transformations; a conditional continuum induced-gravity calculation. | Add explicit sources to the existing transform. Do not identify a walk coefficient directly with a curvature coefficient or repeat the completed finite transform. |
| [12](</Users/tbids/Projects/New Physics/thesis_final/12_cosmology_gravity/chapter.md>), [reading notes](</Users/tbids/Projects/New Physics/thesis_final/12_cosmology_gravity/CHAPTER_12_READING_NOTES.md>) | Photon/matter sectors, quartic and bounce constructions, horizon entropy, and distinct statistical ensembles. | Identify the gravitational constraint and the physical ensemble. A twisted gas, spectral Gibbs state, graph-density entropy, and constrained gravitational saddle have different response rules. |
| [13](</Users/tbids/Projects/New Physics/thesis_final/13_engagements_open_conclusions/chapter.md:1608>) | Blacker–Hartnoll boundary-source/banner interpretation; lepton mode gaps; Möbius/statistics interpretation. | Test a boundary-to-state source map, including cross terms. A scalar determinant or a count of extra modes does not specify that map. |
| [14](</Users/tbids/Projects/New Physics/thesis_final/14_number_theory/chapter.md:1208>), [16 chemical-potential route](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CHEMICAL-POTENTIAL-ROUTE-2026-09-06.md>) | Local phase laws, Eisenstein separation, reverse-entropy gradients, and the explicit remaining all-places/limit questions. | Keep positivity of a real density distinct from a complex twist and from global zero-location claims. The chemical-potential entropy rewriting is already recorded. |

The two source scripts particularly relevant to choosing a new calculation were read in full: [94, sector Hessians](</Users/tbids/Projects/New Physics/fresh_derivation/50_hy_bridge/94_hessian_sector_decomposition.sage>) and [95, cross Hessians](</Users/tbids/Projects/New Physics/fresh_derivation/50_hy_bridge/95_weinberg_from_hessian_cross.sage>). Script 95 acknowledges that the separable action has no cross term and then tries candidate formulas. A match within a numerical tolerance would not make those candidates derivatives of that action. This is the precise place where a source-defined calculation improves the work.

**2. What is transferred from Hartnoll, with its normalization fixed**

**Theorem-grade local algebra; identification-grade physical transfer.** For a fixed cuspidal eigenform f,

\[
a_f(q)=2\sqrt q\cos\theta_{f,q},\qquad
Z_{f,q}(\beta,\eta_q)
=\frac1{1-2q^{-\beta}\cos(\theta_{f,q}+\eta_q)+q^{-2\beta}}.
\]

This is the charged two-oscillator trace with energy log q per quantum and charge equal to the difference of the two occupation numbers. The dimensionless angle eta is an additional imaginary chemical-potential source; mu=i(theta+eta)/beta. The weight-two arithmetic variable is s=beta+1/2, so u=q^(−s). The full Brandt module additionally contains the photon factor (1−u)^(−1)(1−qu)^(−1), which has no real-angle parametrization. [Hartnoll–Yang, §6](https://arxiv.org/html/2502.02661v2#S6).

**Important extension from the source, already geometrically anticipated by Ch4:** De Clerck–Hartnoll–Yang use both a charge twist theta and an angular insertion n arg(pi). They act respectively on occupation difference and occupation sum. Their unit-character sum imposes different selection rules for Gaussian and Eisenstein integers. This supplies a precise possible way to develop the time/color corner source map; one must retain both insertions and the unit character. It does not yet derive the framework's eight RHS integers. [De Clerck–Hartnoll–Yang, §§4–5](https://arxiv.org/html/2507.08788v1#S5).

The icosian group and E8 shell construction are existing inputs; the relevant quaternionic quantum billiard and a source map to the Brandt module are not supplied by this local polynomial identity.

**3. A joint-source model that can actually be differentiated**

**Identification-grade choice of ensemble; theorem-grade finite identities conditional on that choice.** Keep the same eigenform label across the four primes. Define

\[
G_q(u_q)=(I-u_qT_q+q u_q^2 I)^{-1},\qquad
\mathcal Z_P(\mathbf u)=\frac{\operatorname{Tr}\!\left[P\prod_{q=2,3,5,7}G_q(u_q)\right]}{\operatorname{Tr}P}.
\]

P is either I or the cuspidal projector. The projector commutes with every Tq. For the cuspidal choice this is an equal-prior mixture of the fixed-form gases. The full-module version is a comparison including the photon. The normalization makes Z(0)=1. Equal prior is a declared baseline, not a derived physical measure.

This differs from multiplying the gases over all forms, or averaging their logarithms. Those latter constructions are additive across independent prime sources in log Z, and therefore have **zero mixed derivatives between distinct prime sources**. The mixture preserves correlations carried by the shared form label; it introduces no direct oscillator interaction. Such correlations should not be called force interactions without a further physical identification.

At zero fugacity the exact mixed derivative is

\[
\boxed{\partial_{u_q}\partial_{u_r}\log\mathcal Z_P(0)
=\frac{\operatorname{Tr}(PT_qT_r)}{h_P}
-\frac{\operatorname{Tr}(PT_q)\operatorname{Tr}(PT_r)}{h_P^2}},\qquad q\ne r.
\]

Here hP=Tr P. This makes the existing cross-Hecke traces part of a response law with no guessed denominator. At finite sources, set M=product Gq and Kq=(Tq−2quq I)Gq. Then the mixed derivative is the M-weighted covariance of Kq and Kr. This formula was evaluated using exact rational matrices.

The same construction accepts Hartnoll's **angle sources directly** on the cusp. Writing wf proportional to product Zf,q and sq(f)=partial_etaq log Zf,q gives, for distinct primes,

\[
\partial_{\eta_q}\partial_{\eta_r}\log\mathcal Z
=\langle s_qs_r\rangle_w-\langle s_q\rangle_w\langle s_r\rangle_w,
\quad
s_q(f)=\frac{-2r_q\sin\theta_{f,q}}{1-2r_q\cos\theta_{f,q}+r_q^2}.
\]

The numerical convention is theta=arccos(a/(2sqrt q)) in [0,pi]. Relabeling charge orientation changes the associated source convention; these angle-response numbers are not invariant physical couplings. The fugacity calculation avoids that orientation choice.

**4. New test results**

**Computation-grade.** [The executable calculation](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/chemical_joint_sources.sage>) constructs fresh Brandt matrices at levels 167,197,263,349 and q=2,3,5,7. Exact arithmetic is used for matrix pairing, commuting operators, projectors, zero-source covariances, and finite rational-source responses. Numerical differentiation of the shared spectral representation independently checks the response formulas at 50 and 80 decimal digits.

At level 167 the existing raw table is recovered:

\[
\operatorname{Tr}(T_qT_r)=
\begin{pmatrix}50&4&16&22\\4&72&22&16\\16&22&136&26\\22&16&26&192\end{pmatrix},
\quad \operatorname{Tr}T_q=(4,6,8,14).
\]

But the paired response identities do **not** follow:

| Response at zero fugacity | Full module | Cuspidal module |
|---|---:|---:|
| chi(2,7) | 274/225 | −17/98 |
| chi(3,5) | 282/225 | −16/98 |
| Their difference | −8/225 | −1/98 |
| chi(2,3) | 4/25 | −57/98 |

The photon inclusion even reverses the sign of the EM/strong mixed response in this ensemble. Thus a cuspidal Hartnoll gas and the full fifteen-mode construction cannot be exchanged silently in a mixing calculation.

The difference chi(2,7)−chi(3,5) is also source-dependent. With all uq set to the same u it is approximately −0.01850 at u=1/1000, +0.14113 at u=1/100, and +7.13917 at u=1/10 in the full module. These are diagnostic source points, not a temperature calibration or fits to alpha. All are inside the full local-factor convergence domain. The JSON includes every pair at all four levels, for both projectors.

For the actual angle sources on the cusp at beta=1, chi_eta(2,7)=−0.00733300… while chi_eta(3,5)=+0.00349731…. The source-defined formulation distinguishes the two even in sign. Again, this tests an ensemble extension; it does not retract the original exact trace equality or claim a physical mixing-angle prediction.

**A second result concerns the corner-to-matter connection.** The existing golden eigenvectors vanish on vertices 0,11,12. Let Pg be their exact rational spectral projector and Cv the projector onto one of those cells. Fresh arithmetic gives

\[
P_g C_v=C_vP_g=0,\qquad \operatorname{rank}[B,C_v]=2.
\]

Consequently any potential V supported entirely on these cells leaves the golden block unchanged: (B+V)Pg=BPg. Its characteristic polynomial retains the factor x²+x−1 for **arbitrary source strengths**, by the displayed invariant-subspace argument. Two rational/integer deformations were also checked directly.

**Theorem-grade implication of the checked projector identities:** a literal CM-cell occupation source cannot drive the golden pair or mix it with orbit-b. These cell occupations are also not conserved charges of H=3I−B, since their commutators are nonzero. They remain legitimate external sources. This tests one concrete implementation of the corner proposal; it does not identify the existing modular-character rows with these vertex projectors or falsify those rows.

All **28 checks passed**. The independent fugacity-Hessian discrepancy is below 4.4×10^−47, limited by the saved decimal rendering of the exact rational results. Angle-Hessian checks at 80 digits agree below 3×10^−82. [Machine-readable results](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/chemical_joint_sources.json>).

**5. Where the next application should land**

**Identification-grade research directions, now constrained by the readings and tests:**

1. **Sources and alpha/masses (Ch6–8).** Construct the operator implementing the Gaussian/Eisenstein angular and unit-character insertions on the relevant state space. Derive its action on the 4×3 digit table and moments. A successful rule must produce more than alpha: test other particle RHS tables without using their digits as inputs. Literal diagonal CM-cell potentials have the obstruction above; a nonlocal insertion, an edge source with suitable support, or an explicit inter-space map needs to be specified.
2. **Four-sector response and mixing (Ch7,9,10,15).** Select and justify the ensemble/action. Derive the entire Hessian, retain the photon explicitly, and reconcile T5's scalar golden restriction with its weak-sector role. The new calculation supplies a reproducible baseline; it does not select a Weinberg angle from a menu of expressions.
3. **Shell populations and entropy (Ch4,11,12).** Use the existing shell matrix 32I+24 sigma_x. Shell imbalance sigma_z does not commute with it, so a shell bias is an external Hamiltonian term, not automatically a conserved-number chemical potential. Determine how the proposed angular source produces both populations and coherence before transferring it into the completed heat-kernel/proper-time machinery.
4. **Boundary dynamics and global limits (Ch13–16).** A source map should say how it acts on boundary data, arithmetic states, and the photon sector. The finite response results neither supply Einstein's interactions between spatial points nor the global trace-formula limit required by the RH route. Those require their respective operators and limits.

The level-197 phase correction is ancillary: the [older script](</Users/tbids/Projects/New Physics/thesis_final/06_alpha/sage/05_chemical_potentials_pfaffian.sage>) now computes a2=−2 on E197 explicitly and keeps it separate from the two level-167 golden eigenvalues. Its doubled phases generate Z4; the modular-corner work already supplies the separate mod-3 structure. The corrected phase/Pfaffian script also completed successfully; its existing Pfaffian remains −621/16. That correction is ancillary to the joint-source application.

**Reuse and verification record.** Before building, searches under trace, determinant, logarithmic derivative, covariance, entropy, and Chebyshev swept SpherePacking, its Mathlib, ClassicalRH (including Confluence), RiemannHypothesis, and PrimeNumberTheoremAnd. The existing reductions used are [ChebyshevIhara](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/ChebyshevIhara.lean>), the completed [heat transform](</Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/GR_HEAT_KERNEL_ENTROPY_PROBE.md>), and Mathlib's matrix trace/determinant algebra. No new Lean theorem or kernel certification is claimed. Run the new calculation with `DOT_SAGE=/private/tmp/newphysics-chemical-sage sage thesis_final/experiments/sage/chemical_joint_sources.sage` from the project root.
