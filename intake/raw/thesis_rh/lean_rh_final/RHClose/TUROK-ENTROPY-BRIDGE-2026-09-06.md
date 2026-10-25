# Turok writeup: usable entropy structures and exact missing maps

This is a research audit of the local writeups, not a claim about a proved
physical model or RH. User direction: investigate Ward identities, the scalar
field, double copy, Krein spaces, and Ricci versus entropy flow across UV/IR;
let the actual mathematics decide the assumptions.

The principal local sources are
`thesis_final/notes/Turok Correspondance/4_writeup_for_turok.md` (header v0.48,
2026-09-05) and `5_note_for_turok_pared.md`. They contain differing revisions;
the pared note corrects some claims still present in the longer writeup.
No correspondence was sent or edited.

## 1. The established finite starting point

`B167` satisfies `B 1 = 3 1` and `B D = D B^T`. For column functions the
self-adjoint metric is proportional to `D^(-1)`. For row probabilities the
stationary weight is `pi_i = 6/(83 w_i)`. The unitary, signed Krein, and
probability pairings must each specify their coordinates; a raw expression
using `D` cannot be substituted for the reciprocal metric on column functions.

`BrandtGraphEntropy.lean` now proves all the static graph hypotheses and
specializes reverse-relative-entropy dissipation. Its 17 public declarations
pass a selected build, full axiom manifest, and root MCP audit using only the
standard three axioms. This establishes a concrete mathematical base for an
entropy transfer. It does not construct the spacetime or identify its energy
with the Weil form.

The row identity preserves a constant mode. The scalar theory's gravitational
Ward identity would require an action, its symmetry, and a relation among its
counterterms. The pared note itself marks the cubic Gram-determinant analogue
as open (§7, lines 1065–1068). Literal identities such as `6^2=36` in
`YMClay/WardPerfectSquares.lean` do not fill that gap.

## 2. Squaring an operator does not give an entropy generator

Set `L = 3I-B` and `K = -L^2`. Although `L^2` is nonnegative in the correct
Hilbert metric and annihilates constants, the literal matrix gives

    K(0,2) = -2,
    K(0,.) = (-6,10,-2,-2,0,...,0).

Thus `K` fails the nonnegative off-diagonal condition of a Markov generator.
There is also an exact strictly-positive density counterexample. Let

    f = (1/100, 1, 10, 1, ..., 1),
    m = sum_i pi_i f_i = 13403/8300,
    g = f/m.

Then `sum pi_i g_i = 1`, `sum pi_i (Kg)_i = 0`, but

    -sum_i pi_i (Kg)_i/g_i = 1453383/41500 > 0.

This is the directional derivative of `R(g)=-sum pi_i log(g_i)` along the
proposed squared flow. It prevents importing the Markov entropy theorem into
that flow. It says nothing against real-time unitary scalar evolution or a
separately constructed physical probability evolution.

The exact Fraction calculation, parsed from the actual Lean matrix and
weights and bound to their source hash, is saved in
`verification/September06SquaredFlowProbe.py` and its JSON.
`BrandtSquaredFlowObstruction.lean` now proves the negative entry, zero row
sums, failure of off-diagonal nonnegativity, positive normalized witness,
and exact positive entropy-rate expression. All 15 public declarations pass
the selected build and complete standard-trio axiom manifest; the root
independently MCP-verified `witness_squaredEntropyRate_pos`, with no warnings.
This is an algebraic rate certificate, not a constructed global ODE solution.

## 3. A constructive amplitude-to-rate candidate

There is a different finite operation worth testing. With
`S = D^(-1/2) B D^(1/2)`, Eichler gives a real symmetric matrix and

    S_ij^2 = B_ij B_ji.

Define `A_ij = S_ij^2` for `i != j` and
`A_ii = -sum_{j != i} A_ij`. This is a symmetric Markov generator with the
uniform stationary distribution. The exact rational probe checks its
symmetry, off-diagonal signs, and row sums on the actual matrix.

The reason to investigate it is mathematical: for `U(t)=exp(-itS)`, an
off-diagonal Born probability starts as `|U_ij(t)|^2 = t^2 S_ij^2 + O(t^4)`.
The full Born probability matrix is stochastic, but generally is not a time
semigroup. Its first derivative at zero is zero, so it cannot simply equal
`exp(tA)`. A measurement, open-system, or coarse-graining construction would
have to justify the rate equation and its time scaling. This is a candidate
derived from finite matrix algebra, not a derived BCJ double-copy model.

It also changes the stationary measure from reciprocal Eichler to uniform.
Any transfer back to the existing entropy or Weil form must account for that
change; matching the word "square" is insufficient.

## 4. Ricci flow and the two clocks

The long writeup §4c (lines 1101–1115), and the pared note §4c (lines
855–867), explicitly leave the UV/IR meaning of graph time open until a scale
is attached. Their §7c still contains stronger prose. The pared §7c adds a
material correction: the older rate comparison held curvature fixed, while
recomputing curvature changes the reported bridge rate from about 0.655 to
about 0.218. These are notebook reports, not new validated continuum limits.

Sharing a transition matrix does not by itself set the relative coefficient
of two differential equations. Replacing an edge equation by
`dw/dt = -a (kappa-kappa_bar) w` rescales the geometric clock. A physical
comparison with heat time needs `a` and the relation to an RG scale specified.
The normalized equation needs the `kappa_bar` term; `dw=-kappa*w` by itself
does not generally conserve total edge weight.

If Ricci evolution changes the stationary probability, the entropy identity
also changes. For reversible `Q(t)`, stationary `pi(t)`, and row `p'=pQ`, set
`f=p/pi` and assume positive normalized probabilities. Direct differentiation
gives

    R' = -(1/2) sum_ij pi_i Q_ij (f_i-f_j)^2/(f_i f_j)
         - sum_i pi_i' log f_i.

The second term has no general sign. Keeping `pi` fixed allows time-varying
reversible rates with the same pointwise dissipation calculation. The actual
Ricci model must decide which case applies. The companion
`RICCI-ENTROPY-2026-09-06.md` audits the corpus and the correction term.

The fixed-reference case is now formalized in `EvolvingBrandtEntropy.lean`:
symmetric nonnegative multipliers of the actual Brandt entries preserve
detailed balance and the constant mode, and give the exact entropy derivative
for a positive density following those raw rates. All nine public declarations
pass the selected build, full standard-trio manifest, and root MCP audit.
The baseline notebook's paired-edge multipliers have this form; the theorem
leaves the trajectory and density ODE explicit.

There is a separate limit on the gap claim. For symmetric multipliers of the
raw Brandt rates, take `h=1_{0}-pi_0`. Its mean is zero, its variance is
`240/6889`, and its Dirichlet energy is `6 a_01/83`. Its Rayleigh quotient is
therefore `83 a_01/40`. When the bridge to vertex 0 vanishes, the full-graph
gap cannot retain a uniform positive lower bound. Growth of a core-only gap
does not change this test vector on all fifteen vertices. A core projection
must account for the discarded modes before yielding an RH-facing bound.

Notebook `18_ricci_flow_munch_entropy.sage` evolves a column
`exp(-t(I-B/3)) delta_v` and sums `u log u` with counting measure. That column
is not generally a normalized probability; interpreting it as a density
instead requires the stationary weights and the correct initial normalization.
Its recorded quantity cannot be silently identified with the verified KL
functional. The pared note's curvature qualification is therefore useful but
does not on its own validate that numerical functional.

## 5. Krein counts and the actual scalar function

`YMClay/KreinSignature.lean` defines `rankE8=8` and `b_frustration=7`, then
proves `8>7`. It does not certify the matrix inertia, weighted quartic
positivity, or vacuum stability. Counts alone cannot control the magnitudes
of signed spectral contributions.

There is a more useful exact observation about the function actually tested
in `notebooks/11_phi4_quartic_and_the_27.sage`:

    F4(beta) = 6 sum_i lambda_i/(beta-lambda_i)^4.

For real eigenvalues and `beta > max(0,max_i lambda_i)`, each term obeys
`lambda_i/(beta-lambda_i)^4 >= lambda_i/beta^4`. For positive `lambda_i` the
denominator is smaller; for negative `lambda_i` it is larger and division
reduces the magnitude of the negative term. Consequently

    F4(beta) >= 6 tr(B)/beta^4 = 24/beta^4 > 0.

This is a paper proof for the tested function using the actual trace, stronger
than an inference from the signature counts. It is not yet a new Lean lemma.
The notebook's `beta=137.036` is explicitly an input.

The function must be named accurately. The writeup §2c also prints
`Gamma(z)=-z+log det(zI-B)+122 log z`. On `z>3`, its fourth derivative is
`-6 sum_i 1/(z-lambda_i)^4 - 732/z^4`, which is negative and is not `F4`.
The physical effective action therefore needs an explicit, consistent
definition before either sign can be interpreted as scalar stability.

## 6. The RH-facing target stays quantitative

The strongest current route is to construct a probability evolution and its
entropy form, derive the geometric/arithmetic map, and then transport a bound
to the actual window energy. The needed statement is still

    E_x(g) >= kappa(x) integral g^2

for every admissible window and every `x>1`, or the separate uniform local
zero-gap barrier bound described in `ENTROPY-COLLISION-TARGET-2026-09-06.md`.
Finite entropy dissipation, a protected constant mode, and stable finite
spectra are ingredients; no verified transfer to either RH target was found
in the writeup.
