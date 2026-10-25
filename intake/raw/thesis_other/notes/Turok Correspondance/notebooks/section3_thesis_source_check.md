# Section 3 — thesis sources and scope of the comparison

This editorial/source check uses only material held within `thesis_final`. The initial pass introduced no new calculation. The subsequent revision incorporates two Sol-agent checks: [thesis alignment](section3_sol_alignment_review.md) and the bounded exact [discrete product-rule test](168_section3_discrete_scalar_product_rule.md). Neither introduces a thesis-derived field action, counterterm Ward identity or continuum proof.

## Sources read

- The complete current letter §3 and the double-copy discussion in the detailed pre-redraft record.
- Complete thesis §§4.6.6–4.6.7 in `04_substrate/chapter.md`, including the later corrections to the heat-flow entropy claim, curvature-recomputation interval, initial-curvature selection argument, endpoint distance convention and two gap conventions.
- Chapter 11 §11.6.8f's complete perturbative-vertex discussion; Chapter 10's determinant action and hopping construction were read during the preceding §2 source check and are retained as existing work.
- Correspondence scripts `124_exact_kappa_star_algebraic.sage`, `135_gap_under_the_exact_flow.sage` and `135b_signed_vs_absolute_gap.sage`, with the saved 124 and 135b text outputs. The field-equation probe and the chapter's receipt-125b qualification locate the intrinsic-distance issue; no new flow was run.
- The locally held Anderson–Bateman–Herzog–Turok paper, `../turok papers/2026_anderson_bateman_herzog_turok_four_derivative_scalar_2608.12210.txt`: the cubic counterterm argument and complete §5.
- The locally held Johansson–Nohle paper, `../../../Refs/_inbox/1707.02965.txt`: complete §§3.1 and 4.2, including the distinction between pure Weyl gravity and the additional states in the double copy.

## Changes that matter scientifically

### 1. Protecting a zero mode is not protecting the interacting square

The flow's fixed-point identity and the row-normalised Laplacian's constant kernel are genuine finite statements. They do not themselves forbid independent kinetic, cubic and quartic counterterms. The revised opening identifies that difference rather than presenting the zero mode as an already-established analogue of the gravitational Ward identity.

The flow update is written with an explicit normalization factor. It applies to positive live-edge weights and a step preserving positivity. The self-loop treatment and off-diagonal normalization in receipt 124 remain in the script rather than being replaced by an unspecified continuum flow. The geometric-flow parameter is not identified with the unitary time of §2.

### 2. The endpoint depends on the distance used for transport

Receipt 124 retains the original graph distance when solving transport on the surviving core. The fixed-point curvature is constant in that ambient metric. Chapter 4 §4.6.7's receipt-125b qualification says that recomputing distances intrinsically on the cut core changes three pairwise distances and the curvatures of four surviving edges. The letter includes this dependence rather than calling the intrinsic cut graph uniformly curved without qualification.

The twelve-vertex/fifteen-edge count does not prove that the core is combinatorially the FCC cuboctahedral graph. The revised section uses “core”; it does not promote the thesis's geometric identification to a graph-isomorphism result.

### 3. Specify the operator and the gap

At each weighting, `P_w` is row-normalized and `H_w = 3(I − P_w)`. Initially this is exactly the Chapter 5 operator. On the endpoint graph, isolated vertices are removed before taking the normalized walk on the connected core. No preservation of a unique zero mode on the full disconnected fifteen-vertex space is asserted.

The table compares the original operator with the weighted fixed-point core, both using Perron-three random-walk normalization. It distinguishes the signed Laplacian gap from the absolute gap. It does not assert monotonicity along the whole trajectory or a Deligne bound on reweighted graphs.

Receipt 135b's first printed row applies a symmetric-matrix eigenvalue routine to the unsymmetric raw Brandt matrix and is not valid original-spectrum data. Its final line explicitly computes the true Brandt eigenvalues; those give the original `0.3607` values used in the letter. The symmetric weighted-core rows supply the endpoint values. No new rerun or silent correction of the script was made.

The raw cut-adjacency Perron number from the earlier draft is left out of the main narrative: it is a different operator from both the normalized core and its evolved weighting. The explicit normalization now states which operator has the enforced constant mode without relying on an ambiguous comparison.

### 4. Keep the two non-renormalisation mechanisms separate

The scalar paper's purely cubic result `Z₁ = 1` is stated at quartic coupling `λ₄ = 0`. Its Gram-determinant momentum dependence improves the divergence counting. The perfect-square trajectory instead relates the cubic and quartic couplings and is protected by the gravitational Ward identity discussed in §5. The letter no longer allows these statements to read as one theorem about the same coupling regime.

The thesis already supplies walk counts, an effective action and proposed colour/kinematic interpretations. They are credited explicitly. The remaining task is an interaction with the specified momentum dependence and counterterm constraints, not another verification that the cubic walk count is 18.

### 5. Match the actual gravitational action before using a double copy

Johansson–Nohle §3.1 writes the pure Weyl-squared action and its conformal invariance. A conformally flat metric has vanishing Weyl tensor, so restricting that pure action cannot yield the nonzero Ricci-squared conformal-factor action in the scalar paper. Their §4.2 construction includes dilaton/two-form states and is not identified in the letter with a pure metric action or automatically with the scalar paper's parent theory.

The special-Galileon discussion is retained as an existing lead, not an established derivation of the purely cubic theory. `Refs/_inbox/MANIFEST.md` lists the named special-Galileon sources and the higher-derivative-QCD/quadratic-gravity paper as still to fetch. This thesis-only pass does not claim to have checked those missing papers or rely on their unverified details to close the argument.

## Integration of the Sol checks

- Total-edge-weight normalisation and row normalisation are explicitly separated. Chapter 7 already computes their distinct initial tangents; the zero mode of `H_w` is enforced by the latter, not a consequence of the former alone.
- The FCC derivative, graph hopping kernel and determinant action are credited as existing constructions. The open task is their specific interacting scalar correspondence, not another derivative or determinant calculation. The cell-action audit's later Chapter 10 correction supersedes its earlier objections about the determinant sign and subtraction.
- Receipt 168 extends the existing second-order exponential check. With pointwise multiplication and the specified `H`, its exact higher coefficient disproves two-term exponential-chain-rule truncation at finite graph size. This does not exclude another discretization or a controlled continuum limit. Constant-shift invariance survives even in the presence of those terms.
- The double-copy paragraph restores the thesis's arithmetic distinction: `Tr(z²)=27`, `N(z)=11`, and the same-place square are not interchangeable. Rational test numerators do not discriminate a field norm from ordinary squaring. No new amplitude or Lorentz-covariant numerator is claimed.
- Parent integration is confined to letter §3 and this editorial record; §§1–2 and the thesis chapters remain unchanged by this revision. The new scalar receipt is the agent's separate calculation, not a replacement for the existing flow or double-copy receipts.
- Both Sol agents reviewed the integrated section against their findings. Their final wording corrections were applied: the receipt establishes higher-order terms, not a derived interacting action; the editorial record calls the zero mode enforced by row normalisation. Exact receipt assertions passed in Sage, and the letter's display-math delimiters and notebook links passed structural checks.

## Remaining focused questions

- Which joint geometry–field action selects the row normalisation dynamically?
- Which interaction built on the existing derivative construction reproduces the cubic momentum structure and accounts for the finite chain-rule correction?
- Which action symmetry constrains kinetic and interaction counterterms to remain on the perfect-square trajectory?
- How does the proposed interaction respect the distinct state-space symmetries and observable prescription of §2?
- Which double-copy field content and limit yield the required conformal-factor action and its Ward identity?
- Does a genuinely irrational kinematic numerator realise the proposed Galois-norm construction?

These are matching questions between already specified constructions. The finite spectral calculation, the geometric weight flow, the algebraic fixed-point iteration and a Wilsonian renormalisation flow are not treated as interchangeable.
