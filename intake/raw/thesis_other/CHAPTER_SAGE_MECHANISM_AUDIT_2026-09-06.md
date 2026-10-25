# Chapter Sage audit: the existing mechanism

2026-09-06. This audit responds to the instruction to investigate the chapter Sage calculations before constructing a new model. Spacetime-as-black-hole-substrate is the framework's physical premise. Fifteen counts supersingular configurations; it is not the spacetime dimension.

## The existing scalar connection

**Computation-grade.** Chapter 4 already implements `H = 3I - B_2(167)` and `H2 = H*H` in [receipt 46](04_substrate/sage/46_perfect_square_H2_dim0_scalar.sage). The Ward relation gives `H*1 = 0`; both kernels have dimension one. Its golden-sector traces are `Tr(H|gold)=7` and `Tr(H²|gold)=27`; the complementary cuspidal sector gives 34 and 134. The fresh rerun reproduces the saved output.

The direct connection to the chemical phases is therefore, for a cuspidal eigenmode inside the q=2 band,

\[
\lambda_a=2\sqrt2\cos\theta_a,\qquad
H_a=3-2\sqrt2\cos\theta_a,\qquad
(H^2)_a=(3-2\sqrt2\cos\theta_a)^2.
\]

These are three functions of the **same mode**: its Hecke phase, its Laplacian eigenvalue, and its squared-Laplacian eigenvalue. The last is the chapter's candidate four-derivative kinetic operator. The photon is handled separately by `lambda=3`, `H=0`; it is outside the real-angle cuspidal band. This identity does not identify an imaginary chemical twist with a real relaxation force.

**Identification-grade.** Reading these modes as collective excitations of the black-hole packing, and the squared operator as a continuum scalar kinetic term, is the framework's physical interpretation. It was already present before the new scale-action experiment. That experiment is an optional deformation ansatz, not a prerequisite or replacement for this chapter construction.

## What changes under Ricci evolution

[Receipt 51](11_qm_brandt_arithmetic/sage/51_ward_rowsum_under_ricci_flow.sage) actually tests the raw flowing weights and finds that their row sums split. Its first saved step has spread 0.229885 and constant-vector residual 0.0224374. Its later trajectory uses curvature updates every ten steps, so it is not an acceptable current-protocol flow rerun.

[Receipt 53](11_qm_brandt_arithmetic/sage/53_surgery_invariance_exact.sage) explicitly corrects the invariant being sought: the original golden sector has support `{4,6,7,8}` and zero support on the proposed shed set `{0,11,12}`. The fresh exact rerun reproduces this, the two-dimensional kernel of `B²+B-I`, and the original principal-core determinant 21. These are algebraic tests conditional on the specified surgery, not a new integration of the flow.

Consequently, raw `W`, row-normalized `T=3P`, and the original arithmetic `B` must remain distinct. The recent chemical/Ricci experiment supplies an actual curvature-to-eigenvalue-to-phase evolution for `T`. Preserving `T*1=3*1` by row normalization is a chosen construction; it is not evidence that raw `W*1=3*1` survives.

## What the other chapter scripts contribute

**Computation-grade, reproduced in Sage:**

- [Substrate 45](04_substrate/sage/45_turok_krein_anomaly_tests.sage) constructs the positive Brandt pairing and the separate sign grading of inertia `(8,7)`. For column vectors the positive pairing is `D^-1` in its reported matrix convention `B D = D B^t`. Its anomaly matrix has null ray `(1,4,0,3)`; inserting `(12,48,0,36)` cancels all three coefficients.
- [Substrate 46](04_substrate/sage/46_perfect_square_H2_dim0_scalar.sage) separately computes 36 as `42-6` in the oriented module. It explicitly distinguishes that count from `H²` on the 15-state module. The script does not construct a field-theoretic map between them.
- [Chapter 6 receipt 05](06_alpha/sage/05_chemical_potentials_pfaffian.sage) computes the E197 phases `3pi/4, pi/2` and separately the individual golden phases. Its doubled E197 phases generate order four. It explicitly assigns the mod-three rows to separate modular-corner data. The constraint matrix is supplied, not derived from these phases.
- [Substrate 25](04_substrate/sage/25_golden_eigenform_hecke_norms.sage) reports the failure of a universal equality between the golden Hecke norm and `q²-3q+1`: 24 mismatches in its 25-prime test. [Receipt 26](04_substrate/sage/26_weyl_ricci_curvature_decomposition.sage) computes their sum; calling the two summands Weyl and Ricci curvature is an interpretation, not an optimal-transport curvature calculation.
- [Chapter 11 receipt 115](11_qm_brandt_arithmetic/sage/115_kerr_cft_closed_forms.sage) reproduces all four symbolic identities for d=4 through 16. At d=8: `(r0/a)²=1/5`, `2pi T_i=3sqrt(5)`, `c_i/J_i=4/5`. This tests the specified Myers–Perry/Cardy formulae, not a BPS identification.

**Read with existing outputs, not fully rerun:** [133](11_qm_brandt_arithmetic/sage/133_mass_free_selection_chase.sage) and [133b](11_qm_brandt_arithmetic/sage/133b_selection_rules_all_primes.sage) classify levels using explicit predicates; golden + balanced + curved returns `{167,383}`. This does not replace the independently stated curve route in Chapter 5 §5.4.5. [123c](11_qm_brandt_arithmetic/sage/123c_cm_identification_of_exact_shed.sage) identifies CM reductions on previously computed shed cells; it does not integrate a BPS central-charge equation. Fingerprint uniqueness must be checked wherever the saved match lists are ambiguous.

## A reproduced error that must not enter the synthesis

[Chapter 15 receipt 19](15_self_energy_synthesis/paper/sage/19_krein_born_trace.sage) applies an ordinary Euclidean dot product to eigenvectors of the nonsymmetric raw Brandt matrix. Its fresh output reproduces a total cuspidal overlap of 0.090725 while its prose claims zero. It therefore cannot certify the Born claim; the weighted pairing in substrate receipt 45 is essential. A count of eight positive and seven negative eigenvalues also does not itself prove dynamical stability. The sign grading and the 13+2 sheet/parity split are different operators.

## Verification record

Thirteen original chapter scripts were rerun: substrate 25,26,29,45,46,47; chapter 6 receipt 05; chapter 7 receipt 25; chapter 11 receipts 39,50,53,115; chapter 15 receipt 19. Ten outputs were reported byte-identical to saved receipts by the auditing agents. These are successful reproductions, not thirteen proof certificates: several scripts print interpretations their computations do not establish.

Fresh stdout is under `/private/tmp/newphysics-chapter-originals-20260906/`, `/private/tmp/newphysics-scalar-audit-runs/`, and the chemical agent's `/private/tmp/*fresh.txt` files. An additional bounded arithmetic probe is `/private/tmp/newphysics-flow-audit-rerun.txt`. The originals and old receipts were preserved. No Lean source was used in this audit.

The immediate synthesis should begin with the existing `B -> H -> H²` construction, its correct pairing, the chapter's actual chemical phases, and the symmetry preserved by the flow. A microscopic action deriving packing interactions, the continuum scalar identification, and occupation selection together has not been established by the scripts audited here.
