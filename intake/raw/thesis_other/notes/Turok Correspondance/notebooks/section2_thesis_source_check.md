# Section 2 — source check within thesis_final

This is a source audit of the letter's §2, not a claim to have read every chapter or independently proved the thesis. All source searches and substantive readings for this check were confined to `thesis_final`. The source audit is supplemented by a bounded independent Sol buddy review requested by the user; no new numerical calculations were commissioned. The chapter passages and scripts below were inspected; earlier verification outputs remain the computational record.

## Existing material supporting the letter

| Letter material | Thesis source | What the source supplies |
|---|---|---|
| Brandt matrix, row sum, weighted symmetry | `05_brandt_hamiltonian/chapter.md`, §§5.1.2, 5.1.5–5.1.6 | Definition, fifteen-dimensional space and inverse-automorphism-weight symmetrisation for the row-sum convention |
| Constant, golden and wild sectors | Same chapter, §§5.3.1–5.3.5 | Characteristic factorisation, golden eigenvalues, degree-twelve factor and Galois-group claim |
| Nonnegative Hamiltonian and gap | Same chapter, §§5.5.1–5.5.2 | `H = 3I − B`, the constant zero mode and Deligne lower bound |
| Sheet parity and its sign convention | Same chapter, §5.5.7; Chapter 11 §11.5.2 | Brandt `U_p` multiplicities 13/2 and the opposite cuspidal Fricke convention |
| Positive and indefinite metrics | `11_qm_brandt_arithmetic/chapter.md`, §§11.2.4–11.2.6 | Pontryagin construction, signature 8/7, spectral ghost parity and free-sector decoupling |
| Distinct Hecke and Galois operations | Same chapter, §11.4.3 | `U_p = −I` on the golden space, whereas the field automorphism exchanges its embeddings |
| Measurement proposals | Same chapter, §§11.5.2–11.5.2b | Sheet-sector selection and the theta-space/eigenvector-support account of observer access |
| Kinetic square and trace 27 | Same chapter, §11.6.8e; `sage/39_four_derivative_H2_krein.sage` and saved output | The square, its one-dimensional kernel and golden trace already exist; notebook 165 strengthens certification |
| Alternative squared-generator evolution | Same chapter, §11.6.8e; `sage/42_bh_information_finite_unitary.sage` | An explicit `exp(+itH²)` construction, not merely `exp(−itB)` |
| Action and hopping route | `10_sm_lagrangian/chapter.md`, §§10.1.1–10.1.1b, 10.3.1–10.3.2; `sage/12_wilson_hopping_is_the_lepton_kernel.sage` | Grassmann determinant representation and the exact affine hopping identity; a separate Wilson–Dirac continuum construction |

The core Chapter 11 scripts `22_generalized_krein_hilbert_space.sage` and `23_ghost_decoupling_superselection.sage` already perform numerical signature, metric-preservation and ghost-sector checks. These are not new discoveries of the correspondence notebooks. Script 22 even explicitly notes isotropic vectors, despite the chapter's ambiguous phrase “none null.”

The Galois claim retains the direct-computation provenance of notebook 09 and Chapter 5's `03d_wild_orbit_b_and_galois.sage`. This source audit does not rerun that calculation or certify the chapter's separate subgroup-elimination sketch.

## Changes made to the letter after checking

1. **Preserve the generator alternatives.** The transition example chooses Chapter 5's `h = 3I − S`. The letter now acknowledges Chapter 11's squared-generator evolution rather than implying that this alternative was never used. A kinetic square does not alone select the physical time generator.

2. **Acknowledge the existing action.** The unresolved task is the specific identification with the interacting four-derivative scalar and its causal propagator, not the absence of any action or continuum work in the thesis. The exact identity `I − κB = (1 − 3κ)I + κH` links §2 directly to Chapter 10 without importing the lepton fit or its chemical-potential discussion.

3. **Acknowledge the existing measurement proposals.** Sheet-parity projectors and theta-space access belong in the comparison. Applying an involution is not itself a projection: the corresponding projectors are `(I ± U)/2`. Their physical interpretation remains distinct from their algebra.

4. **State a concrete compatibility issue.** Notebook 166's exchange observable and coherent preparations mix the `U`-even constant mode with the `U`-odd positive golden mode. They preserve `J`, but not sheet parity. If the physical prescription imposes `U` superselection as well as ghost symmetry, this particular experiment is inadmissible. That does not invalidate its conditional probability calculation; it specifies what must be checked against the proposed measurement model.

5. **Correct the coordinate description.** The constant right eigenvector belongs to Brandt coordinates. In the letter's orthonormal coordinates, its indefinite-unit representative is `e₀ = Π^(1/2)1/√3`, because the stationary weights sum to one. It is not the Euclidean constant vector.

6. **Carry the sign convention explicitly.** The 13/2 table uses Brandt `U_p`; on cusp forms the Fricke signs are opposite. No fermion or ghost label is inferred from this convention change.

## Adjacent material inspected but not imported wholesale

Chapter 11 §§11.6.8d–11.6.8f develops continuum probes, quantum-gravity identifications and proposed interaction vertices. The sourced field equation and rigorous scattering construction are not uniformly closed there. These proposals should be acknowledged when the letter reaches its interactions and geometry discussion, not treated as absent.

Chapter 15 §§15.10.8 and 15.10.10b develops resolvent Gaussian measures, finite positivity checks and a proposed continuum reconstruction. This is existing work, but it concerns a different measure/kernel from the indefinite-metric scalar comparison. A non-diagonal Gaussian covariance does not by itself supply a non-Gaussian interaction, and positivity of a Schur complement is not by itself the specified reflected-field inequality needed for spacetime reflection positivity. The letter therefore keeps the finite even-step Gram identity without promoting it to the full spacetime result. No Chapter 15 calculations were rerun or chapters edited in this pass.

The later additions to Chapter 5 §5.3.3 already connect the golden sector to an RM abelian surface, periods and height normalisation. Those belong with the letter's later arithmetic discussion, not a longer §2.

## Reading boundary and follow-up discipline

The Sol buddy review identified an important stronger point about item 4: Chapter 11 §11.2.6 explicitly equates ghost superselection with Atkin–Lehner sector selection, and script 39 labels its level-prime operator `J = W`. The letter now explicitly identifies that conflation as needing correction, rather than treating the disagreement as merely a hypothetical extra rule. The exact 7/1/6/1 joint table rules out `U = J`.

The buddy also queried the provenance of the sheet/CPT wording. Checking Chapter 4 §4.5.6's opening mirror discussion and convention paragraph confirms that the thesis does make this interpretation, while Chapter 11 §11.4.3 separates the golden-sector sign from Galois conjugation. The letter now attributes *sheet parity* specifically to Chapter 4 and does not call the linear involution a complete CPT operation. The buddy's suggestion to discard the mirror interpretation altogether was therefore not adopted.

On the user's requested second check, the same Sol reviewer confirmed both earlier findings resolved, withdrew the overbroad objection to the mirror attribution, and checked the constant-mode normalization, generator convention and conditional transition example against the revised text. It identified one further source passage: `04_substrate/chapter.md:5257` equates ghost parity with Galois exchange. The parent verified that passage. On the golden eigenbasis, metric-sign parity is diagonal with signs `(+1, −1)`, whereas Galois conjugation exchanges the embeddings; they are not the same operation. The revised letter already distinguishes them. This additional chapter correction is recorded here, not applied to the thesis. The verdict remains a bounded source-consistency check, not a full validation of the theory.

The relevant operator, metric, involution, measurement, action and hopping subsections listed above were read as passages, not inferred from search hits alone. Searches also located related substrate, continuum and scattering material; this is not a full review of Chapters 4, 10, 11 or 15. Before assigning further calculations, check these chapter-local sources and their receipts first. The next calculation should resolve a specified compatibility question, not repeat the existing spectrum, signature, golden trace or free-decoupling checks under a new filename.
