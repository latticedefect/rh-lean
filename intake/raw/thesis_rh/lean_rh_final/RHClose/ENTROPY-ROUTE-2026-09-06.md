# Entropy route: objects, checks, and the missing estimate

The user selected entropy as the mechanism to investigate across the Brandt and
de Bruijn routes. Heat time is a parameter; it is not itself entropy. RH remains
unproved. This note separates exact calculations, Lean proofs, numerical checks,
and proposed transfers.

## Physical hypothesis guiding this work

User clarification, 2026-09-06: investigate RH as **photonic spacetime vacuum
stability**, arising from a proposed substrate of Planck-scale extremal
Kerr/Myers–Perry black-hole cells. Keep 8D as a proposed setting and 16D/24D
as additional possibilities. This is the working physical hypothesis, not an
established equivalence between a gravitational model and zeta.

The user's subsequent priority is explicit: **follow where the Lean mathematics
takes us; do not force an assumption to fit the physical interpretation.**
Prove the hypotheses of each concrete application from existing definitions.
An unproved geometry, dimension, or graph-to-zeta identification must remain
an open research question, never an added proof axiom or a claimed conclusion.

The source `Framework/Riemann/ExtremalityHalf.lean` defines the spin count and
proves the rational identity `spinCount(d)/(d-2) = 1/2` for even `d >= 4`,
including 8, 16, and 24. Its formal statement contains no metric, horizon
equation, perturbation problem, entropy, or zeta zero. Identifying its ratio
with the critical line therefore requires additional mathematics.

The dimensional alternatives remain open. The existing issue
`thesis_final/issues/Open/0003-photon-8d-shear-vs-24d-symmetric-mode.md` records
the distinction between an 8D electromagnetic shear mode and a proposed 24D
uniform/Eisenstein photon mode. The lattice dimensions of E8, E8 x E8, and
Leech, the proposed spacetime dimension, and the 15-dimensional Brandt matrix
are distinct quantities until an explicit construction relates them.

The usable mathematical meaning of stability is already precise:
`RiemannHypothesis.TheSwing.stability_iff_rh` relates RH to nonnegativity of
`weilForm x g` for every `x > 1` and every admissible window `g`. A physical
vacuum-stability argument must construct the fluctuation space, conserved
photon mode, boundary/domain conditions, and second-variation or entropy form,
then identify that form with the arithmetic target. A shared value `1/2` or
a stable finite photon mode alone does not establish this identification.

## 1. Correct graph entropy

Use the concrete matrix `ClassicalRH.BrandtData.B167`, with rows summing to 3,
and positive diagonal weights `D = diag(w)`. The proved Eichler relation is
`B D = D Bᵀ`. Consequently

    B_ij / w_i = B_ji / w_j,
    pi_i = (1/w_i) / sum_j (1/w_j),
    pi B = 3 pi.

For ROW probability vectors the Markov evolution is

    Q = B - 3I,   p(t) = p(0) exp(t Q),   p'(t) = p(t) Q.

This differs from the Wick partition function `Tr exp(-beta S)` in
`BrandtUnitary.lean`: that trace does not by itself define a probability heat
semigroup on the graph.

The old `experiments/sage/ch14_number_theory/265_heat_kernel_entropy_limit.sage`
uses `D/sum D` as the stationary row distribution, although the reciprocal is
required. It also evolves a row distribution and then uses `L @ u` in its
Fisher calculation. Its saved long-time Shannon entropy is approximately
`2.678607236388013`, inconsistent with its claimed stationary entropy
`2.630253356389264`; the reciprocal weights explain the discrepancy.
Its failed test of the quantity called `W` is not a disproof of a correctly
formulated entropy theorem. Original scripts and receipts are preserved.

With `f_i = p_i/pi_i > 0` and `c_ij = pi_i B_ij = c_ji`, use

    D(p || pi) = sum_i pi_i f_i log f_i,
    R(p) = D(pi || p) = -sum_i pi_i log f_i.

Direct differentiation and pair symmetrization give

    D' = -(1/2) sum_ij c_ij (f_i-f_j)(log f_i-log f_j) <= 0,
    R' = -(1/2) sum_ij c_ij (f_i-f_j)^2/(f_i f_j) <= 0.

The reverse identity and its nonpositive derivative are now proved in
`GraphRelativeEntropy.lean`, together with nonnegativity of the normalized
barrier. The six public declarations pass the selected build, the complete
standard-trio axiom manifest, and the agent's MCP checks. The root independently
verified the main derivative theorem through MCP; raw response is in
`verification/September06GraphRelativeEntropy.root-mcp.json`. The forward
identity remains a paper derivation here. The entropy interpretation requires
positive probabilities and the reversible Markov generator above. The second expression
is especially relevant: it uses a logarithmic barrier, and `R` diverges when a
probability of positive stationary mass tends to zero. Forward KL on a fixed
finite graph is instead bounded above by `log(1/min_i pi_i)`.

`BrandtGraphEntropy.lean` now discharges all static hypotheses for the actual
`B167`. Its 17 public declarations define the reciprocal stationary weights,
prove their normalization and detailed balance, prove first-order weighted-mass
conservation, and specialize the exact dissipation identity. Only positivity
of the evolving density and its stated ODE remain as dynamical hypotheses.
The selected build, complete public axiom manifest, and root MCP check pass
with only the standard three axioms. Raw receipts and the source hash are in
`verification/September06BrandtGraphEntropy*`. Gate imports and all print
entries are wired; a full Gate build was not run.

`EvolvingBrandtEntropy.lean` extends this to raw rates
`B_ij(t)=B167_ij*a_ij(t)` with symmetric nonnegative multipliers. It proves
fixed-weight detailed balance, the constant mode, first-order mass
conservation, and exact entropy dissipation at each time. No derivative of
the edge multipliers or constant row-sum assumption is needed. All nine
public declarations pass the selected build and standard-trio manifest;
the root independently verified the nonpositive derivative using Lean MCP.
This applies conditionally to the paired-edge update used by the Ricci
notebooks. It does not establish a continuous Ricci trajectory or an RG scale.
Row-normalizing evolving rates instead changes the stationary measure and
requires the correction term in `RICCI-ENTROPY-2026-09-06.md`.

The naive four-derivative replacement has a checked obstruction:
`BrandtSquaredFlowObstruction.lean` proves that `K=-(3I-B167)^2` has
`K(0,2)=-2`, despite zero row sums, and exhibits a positive normalized density
with exact reverse-entropy rate `1453383/41500 > 0`. Its 15 public declarations
pass the same build/axiom checks and root MCP verification. Thus the scalar
field's probability dynamics must be derived before applying this entropy law.

`verification/September06GraphEntropy.py` checks the actual matrix with exact
rational structural arithmetic and numerical heat evolution. Its JSON records
both divergences for all 15 initial vertices on nine positive times. Numerical
derivative identities and sampled monotonicity are checks, not proofs for every
time or for an infinite tower.

The root reran the final script successfully. All exact structural residuals
were zero. Both sampled divergences were nonincreasing; maximum derivative
residuals were `1.43e-14` and `1.14e-13`, mass error below `7.78e-15`, and the
recorded Poisson truncation bound below `8.42e-16`. These tolerances include
floating-point checks; the Poisson bound alone is not a rounding-error certificate.

## 2. The zero-gas functional

For finitely many distinct real particles define

    v_i(x) = sum_{j != i} 2/(x_i-x_j),
    E(x) = -2 sum_{i<j} log|x_i-x_j|.

Along `x_i' = v_i`, differentiation gives

    dE/dt = -sum_i v_i^2 <= 0.

`FiniteLogGas.lean` now proves this finite identity, the arbitrary-velocity
derivative, and the nonpositive derivative corollary. Its selected module build
passes. The GPT-5.6-Luna agent used MCP diagnostics and axiom checks; the root
independently ran the seven-declaration axiom manifest and MCP `lean_verify` on
`hasDerivAt_energy_force`. Every public declaration has only `propext`,
`Classical.choice`, and `Quot.sound`; the root MCP check has no source warnings.
Raw root output is in `verification/September06FiniteLogGas.out` and
`September06FiniteLogGas.root-mcp.json`. Gate imports/prints are wired, but no
full Gate build was run. The theorem assumes distinct real particles and the
force ODE at the evaluation time; it does not assert an infinite zeta dynamics
or a no-collision theorem.

`../sage/88_debruijn_zero_gas_entropy.sage` uses the first 120 computed
critical-line zeros, unfolds them, and evolves a finite gas of positive
ordinates. This neither enumerates possible off-line zeros nor proves there
are none. Despite its header, the implementation does not include mirror
particles. Nonlinear unfolding also changes the ODE, so applying the original
force law directly to unfolded positions is a model experiment.

Its `mean(log(gaps))` is a diagnostic, not the full pair energy. The initial
sample uses all gaps and subsequent samples an interior subset, so even its
initial jump compares different quantities. The endpoint check is not a
monotonicity proof. The finite Coulomb-energy descent is a separate observation.

## 3. Why direction matters

Our actual transform satisfies `partial_t H = -partial_z^2 H`, and the project
proves real-rooted approximation at `t = 1/8`. Increasing heat time preserves
that class. RH requires reaching `t = 0`.

For a finite gas, integration in the required direction gives

    E(t) = E(T) + integral_t^T sum_i v_i(s)^2 ds,   t <= T.

Thus forward dissipation does not bound the energy while moving backwards.
A two-particle solution makes the issue explicit: for any `a > 0`,

    F_t(z) = z^2 - 2(t-a)

solves the same backward heat equation. For `t > a` its real roots have gap
`sqrt(8(t-a))` and decreasing log energy, but they collide at the positive time
`a` and become nonreal for `t < a`. This elementary example rules out a general
argument from forward dissipation alone, not an argument using special facts
about Phi.

One sufficient finite estimate is an upper bound `E(t) <= C`, together with
an upper bound `D > 0` on all pair distances. If there are `m` unordered pairs,
then each distance delta satisfies

    delta >= exp(-C/2) D^{-(m-1)} > 0.

This follows by bounding the other `m-1` logarithms above by `log D`.
The dependence on `m` is explicit; it is not an infinite-gas estimate.

## 4. The research target joining the two sides

Investigate a concrete transfer between graph reverse relative entropy and a
localized logarithmic barrier for gaps of `H_t`. For example, the nonnegative
potential `r - 1 - log r`, where `r` is a gap divided by a specified reference
gap, has the needed divergence as `r` tends to zero. No map realizing this
transfer was found in the inspected sources.

A useful transfer must specify the graph/tower, probability measure, zero or
transform approximants, reference density, and relation between the two time
parameters. It must control local gaps as a possible positive collision time
is approached; the bound cannot assume the gap is already positive by a
uniform amount. Boundary terms, mirror zeros, and errors in the limit must
remain controlled. Average bounds that permit a single collapsing gap are
insufficient. Collisions exactly at zero need not be excluded to obtain RH.

The practical next mathematical question is therefore whether the corrected
graph entropy can bound a local zero-gap barrier on every compact positive-time
interval, with a genuine approximation or transform identity connecting the
objects. A finite graph spectral gap, a thermodynamic analogy, or a fixed
entropy normalization such as `S = 5` does not supply that identity.

For comparison, [Rodgers and Tao, corrected version 5](https://arxiv.org/abs/1801.05914v5)
prove the complementary lower bound on the Newman constant. Their proof uses
localized, renormalized zero energies under a contradiction hypothesis and
handles boundary contributions explicitly. It does not prove the upper bound
needed for RH. In our normalization their heat parameter is four times ours.

The Bekenstein file in `Framework/Riemann/BekensteinEntropy.lean` supplies
arithmetic and `True` declarations with structural commentary, not a theorem
that off-line zeros exceed an information bound. Any use of that idea needs
an actual encoding and a proved capacity inequality.

## 5. The fluctuation-energy target for vacuum stability

There is also a direct window-side target for entropy, complementary to the
zero-collision approach. `RiemannHypothesis/GroundState.lean` gives

    W_x(g) = E_x(g) - kappa(x) integral g^2,
    E_x(g) = 2 M0(g)^2 + levyEnergy(g) + combEnergy_x(g),
    kappa(x) = 2 combMass(x) - archKernel(0).

Here `E_x(g) >= 0` is already proved. The missing quantitative statement is

    E_x(g) >= kappa(x) integral g^2

for EVERY admissible window at EVERY `x > 1`. The theorem
`GroundState.groundState_iff_rh` identifies that full statement with RH.

For a finite reversible graph, perturb the equilibrium density by
`f_i(epsilon) = 1 + epsilon h_i`. Positivity holds near zero, and the
probability constraint is `sum pi_i h_i = 0`. Direct differentiation gives

    (d^2/d epsilon^2) R(f(epsilon)) at 0 = sum_i pi_i h_i^2,
    lim_{epsilon -> 0} dissipation(f(epsilon))/epsilon^2
      = (1/2) sum_ij pi_i B_ij (h_i-h_j)^2.

These finite second-variation calculations are paper derivations here. They
identify the entropy Hessian with a fluctuation norm and the quadratic part
of entropy dissipation with the graph Dirichlet form. This gives an explicit
candidate mechanism for the physical stability interpretation.

The arithmetic target already contains jump forms. In `LevyEnergy.lean`,

    combEnergy_x(g)
      = sum_{n<=x} 2 Lambda(n)/sqrt(n) (integral g^2 - A_g(log n)),
    levyTerm_n(g)
      = integral_{u>0} 2 exp(-(2n+1/2)u) (integral g^2 - A_g(u)) du.

For real square-integrable `g`, each bracket is half the squared L2 norm of
the translation difference. Thus a proposed transfer should identify the
graph's discrete differences with these prime and archimedean translations,
include the pole term, and transport a sufficiently strong lower bound
relative to the fluctuation norm. This identity must be constructed from
specified geometry/arithmetic; choosing arbitrary positive forms whose limit
is assumed to be `W_x` would merely assume the desired conclusion.

This selects a sharper task than generic entropy monotonicity: determine
whether an explicitly constructed entropy Hessian and dissipation carry the
required `kappa(x)` bound on the actual window images. The existing positive
gap of the finite B2(167) matrix has not been shown to imply that bound.

The parent-corpus audit did find an independent arithmetic entry point:
`sage/68_brandt_theta_degree_form.sage` constructs quaternion ideal lattices,
counts their reduced-norm shells, and checks
`r_ij(2)=2*w_j*B167_ij`. For raw `B167` rates this would identify
`pi_i B167_ij = 3*r_ij(2)/(83*w_i*w_j)`; rates `B167/3` remove the factor 3.
The independent export has now been regenerated with all 225 bases, Hessians,
scaled inverses, bounds and shell vectors. A second Python integer/Fraction
check confirms 98 vectors across 32,591 bounded-box points and recovers the
active Brandt matrix. `QuadraticShellBound.lean` has passed its generic
completeness proof, selected build and public axiom audit. Concrete data and
shell-count verification resumed after the OOM under the user's two-worker
limit; those pending checks must not yet be described as kernel-certified
cardinalities. See `AGENT-RECOVERY-2026-09-06.md` and
`PARENT-CORPUS-ENTROPY-2026-09-06.md` for the source audit and exact target.
The later comparison to zero gaps or the sharp Weil-energy bound remains open.

The chemical-potential material recalled by the user has also been located in
both thesis trees; see `CHEMICAL-POTENTIAL-ROUTE-2026-09-06.md`. It supplies the
Hartnoll–Yang imaginary phase potential and a separate proposed constraint-row
interpretation. The latter's saved script contains an arccosine/level mismatch.
For the present positive graph density, the real variational potential
`muR_i=-1/f_i` rewrites reverse-entropy dissipation with positive mobility
`pi_i B_ij f_i f_j`; this additional notation is a paper derivation pending a
small Lean corollary. Relating it to the arithmetic imaginary phases still
requires an explicit construction.
