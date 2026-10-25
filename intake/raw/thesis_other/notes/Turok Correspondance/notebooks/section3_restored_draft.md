## 3. Geometric protection and the double copy

Your gravitational Ward identity does more than keep a massless mode at zero. It ties the kinetic, cubic and quartic counterterms together so that the interacting Lagrangian remains on a perfect-square trajectory. The finite construction has not yet derived that identity, but it supplies two ingredients from which an analogue could grow: a tested geometric flow with a numerically stable endpoint, and a kinetic/interaction dictionary on the same finite state space. The useful question is therefore not whether a row-sum identity already *is* your Ward identity. It is whether the geometric selection and the interaction algebra can be joined so that a symmetry of the parent geometry protects the finite field theory.

### Why the flow could provide geometric protection

The thesis evolves positive edge weights by normalised Ollivier–Ricci flow,

$$
w_e^{\mathrm{new}}=s\,w_e\bigl(1-\delta\kappa_e(w)\bigr),
$$

where $s$ preserves the chosen total edge weight. For a positivity-preserving step, a live weighting is fixed precisely when every live edge has the same curvature: $s(1-\delta\kappa_e)=1$. This exact fixed-point condition is the finite analogue of $\operatorname{Ric}=\Lambda g$ used in the thesis. The gravitational interpretation remains an identification. Unequal curvature changes relative edge weights, and persistently higher-curvature edges lose their share; in the level-167 tests this leaves a constant-curvature core. The flow is therefore a candidate geometric selector of the structure that an interacting Ward identity would have to protect, not evidence that the protected coupling relations have already been derived.

At level 167, recomputing the curvature after each step leaves a twelve-vertex, fifteen-edge core with

$$
\kappa_*=-0.2176131078\ldots .
$$

Brandt weights, uniform weights, substantial random perturbations and changes to the self-loops all reach the same numerical weighting in the tested basin. The linearised endpoint calculation supports local contraction. This is strong numerical evidence for a selected geometry, not a theorem of global convergence from every positive weighting. The endpoint is also distance-dependent in a precise way: its curvature is constant when transport uses the ambient distance inherited from the original graph. Replacing that distance by the intrinsic distance of the cut core changes three pairwise distances and four edge curvatures. The numerical claim is therefore local and convention-specific, rather than a global uniqueness statement about an abstract twelve-vertex graph.

Two normalisations must remain separate. The Ricci update preserves raw total edge weight; it does not preserve equal row sums. At each weighting one may separately form the row-normalised walk $P_w$ on the positive-degree vertices and define

$$
H_w=3(I-P_w),
\qquad H_w\mathbf 1=0,
\qquad H_w^2\mathbf 1=0.
$$

Initially $P_w=B/3$, so this is the operator of §2. On the endpoint it is defined after deleting the isolated vertices. Its constant mode is enforced anew by row normalisation; it is not preserved by the raw total-weight flow. Chapter 7 already computes the unequal initial tangents of the total-weight Ricci evolution and the Ward-row-normalised path. A successful parent action would have to explain why the field kinetic operator follows the latter normalisation while the metric follows the former, or replace both by one coupled rule. That is exactly where geometric selection could become protection rather than a post-processing convention.

The endpoint comparison shows what such protection would act on. With both operators scaled to Perron eigenvalue three,

| Quantity | Original Brandt operator | Weighted fixed-point core |
|---|---:|---:|
| Signed Laplacian gap $3-\lambda_2$ | $0.3607$ | $0.8798$ |
| Absolute gap $3-\max_{k\ne0}|\lambda_k|$ | $0.3607$ | $0.0587$ |

The graph-Laplacian gap opens, while a negative adjacency mode approaches the mirror of the Perron mode and therefore closes the absolute gap. These are endpoint numbers, not a monotonicity theorem, and Deligne's bound controls the original arithmetic operator rather than every reweighted endpoint. The tested flow selects a candidate constant-curvature geometry, removes particular transport channels, and enlarges the minimum $H_w$ eigenvalue over all nonconstant modes. If a joint action makes the row-normalised $H_w$ its matter operator and ties its interaction coefficients to the metric equation, that endpoint could stabilise the same algebraic locus that a Ward identity protects perturbatively. Establishing such stabilisation remains the interaction test.

### From the existing kinetic theory to the interaction

The field-theory side does not begin from missing operators. Chapter 10 already gives the determinant action, the FCC finite-difference derivative, the exact hopping kernel $K=I-uB=(1-3u)I+uH$, the critical hopping value and its small-momentum expansion. Chapter 11 already proposes the vertex dictionary in which the cubic walk count

$$
N_{B_3}=18=3\times6
$$

is read as colour times kinematics. What remains is to use the existing derivative and hopping construction to derive an interaction with definite momentum dependence, then ask whether a symmetry constrains its kinetic, cubic and quartic counterterms. Recomputing the determinant, the derivative or the integer $18$ would not answer that question.

Your calculation gives two distinct targets. On the interacting perfect-square trajectory, diffeomorphism invariance of the quadratic-gravity parent yields the identities written in its §5,

$$
Z_3 Z_\sigma^{1/2}=Z_4 Z_\sigma=1.
$$

With the paper's definitions $Z_1=Z_\sigma^{3/2}Z_3$ and $Z_2=Z_\sigma^2Z_4$, these identities tie the kinetic, cubic and quartic terms together. Separately, in the purely cubic theory with the quartic coupling set to zero, the vertex

$$
V_3(p_1,p_2,-p_1-p_2)
=2\bigl[(p_1\!\cdot p_2)^2-p_1^2p_2^2\bigr]
$$

is a Gram determinant. Its enhanced momentum factorisation gives $Z_1=1$ to all orders. The pure-cubic non-renormalisation theorem is not the same statement as the gravitational Ward identity on the interacting square. A graph interaction must therefore pass two separate tests: reproduce the Gram-determinant or corresponding soft structure in the pure-cubic limit, and possess a parent symmetry that keeps all three couplings on the perfect-square trajectory when the quartic term is present.

One literal route has now failed cleanly, and the failure is useful. With the existing $H=3I-B$, ordinary pointwise multiplication and $\Omega=e^{\lambda\sigma}$, define

$$
\Gamma_i(\sigma,\sigma)
=\frac12\sum_jB_{ij}(\sigma_i-\sigma_j)^2.
$$

The finite expression is exactly

$$
\frac{e^{-\lambda\sigma_i}(He^{\lambda\sigma})_i}{\lambda}
=\frac{3-\sum_jB_{ij}e^{\lambda(\sigma_j-\sigma_i)}}{\lambda},
$$

and hence, pointwise,

$$
=(H\sigma)_i-\lambda\Gamma_i(\sigma,\sigma)
-\frac{\lambda^2}{6}\sum_jB_{ij}(\sigma_j-\sigma_i)^3
-\frac{\lambda^3}{24}\sum_jB_{ij}(\sigma_j-\sigma_i)^4+\cdots .
$$

For every $n\ge1$, the coefficient of $\lambda^{n-1}$ is exactly

$$
-\frac1{n!}\sum_jB_{ij}(\sigma_j-\sigma_i)^n.
$$

The higher terms are not formal possibilities: for the indicator of vertex zero, the $\lambda^2$ coefficient is exactly $(1/3,-1/6,0,\ldots,0)$. Thus the specified finite $H$ with pointwise multiplication does not obey the continuum two-term exponential chain rule. This is not a no-go theorem for a finite scalar theory. It narrows the viable routes to a deformed product or derivative calculus, an auxiliary-field formulation, or a controlled continuum limit in which the higher difference terms are organised or suppressed. Constant-shift invariance survives exactly because every term depends only on field differences.

### Loops, IR and UV: the useful contrast

Your theory and the finite model solve different finiteness problems. In your calculation, divergent loop constants are related by a gravitational Ward identity. The held paper proves that off-shell correlation functions are IR finite to all orders in perturbation theory by an effective infrared degree count: every interaction vertex supplies at least one power of each adjacent soft momentum, including the separately treated one-line case. This is a theorem for that derivative theory and off-shell regime, not a generic consequence of shift symmetry. The lattice continuum limit and the on-shell degenerate-state analysis remain separate work.

In the finite model there are no ultraviolet momentum integrals and no $Z$-factor subtraction, but finiteness of the state space does not make every series converge. The matrix resolvent $(\beta I-B)^{-1}$ is a meromorphic function with poles at the finite spectrum. Its Neumann/walk expansion converges only for $|\beta|>\rho(B)$; the chosen point $\beta=137$ lies far outside the level-167 spectrum. Likewise, each closed-walk generating series requires its own spectral-radius domain. The Ramanujan bound controls the cuspidal spectral contribution and its convergence rate within the stated domain; it does not remove the resolvent poles. This still gives the useful opposite comparison: your program begins with the continuum interaction and seeks non-perturbative lattice control, whereas this one begins with finite spectral control in a specified analytic domain and still lacks the continuum interaction.

The fixed points also point in opposite scale directions. Your gravitational fixed point is ultraviolet in the Wetterich flow. The graph's constant-curvature endpoint is reached under a Ricci-type geometric evolution read, conditionally through the sigma-model analogy, as infrared coarse-graining. These flows should not be identified, but their contrast suggests a testable bridge: can the UV Ward relation among couplings descend to an IR-selected finite geometry without being spoiled by the surgery and row normalisation?

The old core/shed decomposition is useful only as a diagnostic of that question. Receipt 43 evaluates the diagonal trace of the **full-graph** resolvent $B(137I-B)^{-1}$ at the chosen fixed point $\beta=137$ and partitions its vertex contributions: $29.4\%$ lie on the twelve vertices later retained as the core and $70.6\%$ on the three later shed vertices. Likewise, the mnemonic $\alpha^{-1}=144-7$ separates a full-graph walk count from a core-computable invariant. These are exact or numerical decompositions of a finite operator, not a Wilsonian integration of high-momentum modes. Their value is to specify which matrix sectors a genuine coarse-graining map would have to reproduce.

The reversible walk supplies an exact relative-entropy dissipation formula with respect to its Markov time, using the stationary Eichler mass measure and symmetric conductances. Whether that time can be compared to the geometric-flow parameter, and whether edge decay precedes heat equilibration in a physically meaningful common clock, are separate questions. The rate comparison and its thermodynamic interpretation belong in §6; here they remain a forward link, not evidence for a protected low-energy sector.

### How the double copy could join geometry and interaction

The double copy is relevant because it provides a known pattern in which a gravitational symmetry and a flat-space interaction algebra are two sides of one construction. In a colour-kinematics representation,

$$
\mathcal A_{\mathrm{gauge}}=\sum_i\frac{c_i n_i}{D_i},
\qquad
\mathcal M_{\mathrm{grav}}=\sum_i\frac{n_i\tilde n_i}{D_i}.
$$

The gauge numerators must be arranged to obey the Jacobi relations of the colour factors, while the copied object carries gravitational gauge symmetry. This supplies a possible reason—not merely a numerical analogy—for geometric protection: if the quadratic-gravity Ward identity is assembled from gauge-side identities, then the same algebra that makes the interaction a kinematic square could force the flat scalar counterterms to remain a perfect square. On the finite side, the tested Ricci endpoint is a candidate geometry on which that numerator algebra could be represented, while the existing hopping derivative would supply the kinematic data. Neither half alone is sufficient; together they define a concrete program.

The walk-count replacement $3\times6\mapsto6^2=36$ is only the first arithmetic shadow of this program. Ordinary squaring, squaring at one real embedding and taking a Galois norm are distinct operations. For the golden kinetic eigenvalue $z=(7-\sqrt5)/2$,

$$
z+\bar z=7,
\qquad z\bar z=11,
\qquad z^2+\bar z^2=27.
$$

Thus the norm, the same-place square and the trace of the square cannot be interchanged. The tested numerator $6$ is rational, so $6^2=6\bar6=36$ cannot demonstrate a norm construction. The discriminating test is a genuinely irrational numerator in $\mathbb Q(\sqrt5)$ whose gravitational numerator is shown to be its Galois norm and whose momentum and polarisation dependence obeys colour-kinematics identities. Nor can the required Galois operation be supplied by the involutions of §2: $U$ is sheet parity and acts as $-I$ on the whole golden sector, while $J$ is the fundamental symmetry of the indefinite form; neither exchanges the two real embeddings.

The gravitational parent must also be matched before drawing the scalar conclusion. A pure Weyl-squared action vanishes on a conformally flat metric, so it cannot by itself reduce to the nonzero Ricci-scalar-squared conformal-factor action. The $(DF)^2\otimes\mathrm{YM}$ construction is relevant as a higher-derivative example, but its extra scalar and two-form states and the required $R^2$ sector must be retained and controlled. The conditional route is to identify a double-copy theory with the correct quadratic-gravity field content, take its conformal-factor limit, and then show that its gauge-side identities induce the Ward relation above. Similarity of the words “square” is not enough.

The special-Galileon route addresses the other target. If the pure-cubic Gram determinant and enhanced soft behaviour can be obtained from a shift-symmetric double copy, it may explain the all-orders $Z_1=1$ result without conflating it with the interacting gravitational trajectory. This route should be tested through the actual vertex produced by the existing derivative, not through the integer $18$ alone.

The decisive calculation is a coupled one: construct an interaction from the existing hopping/FCC derivative, determine its momentum numerator, and test whether either a discrete parent symmetry or a correctly matched double copy ties its counterterms to the row-normalised kinetic square on the candidate flow endpoint. The literal exponential substitution has eliminated one exact finite route; the two gap conventions specify the spectral target; and an irrational numerator would decide whether the arithmetic proposal is genuinely a Galois norm.

*Thesis sources and receipts: §§4.6.6–4.6.7; Chapter 7's Ricci-tangent comparison; §§10.1, 10.3.1–10.3.2 and 11.6.8e–11.6.8f; flow receipts 121–125 and 135–135b; interaction and double-copy context 13 and 113; exact finite product-rule check [168](168_section3_discrete_scalar_product_rule.md). Editorial checks: [source and scope](section3_thesis_source_check.md) and [thesis alignment](section3_sol_alignment_review.md).*
