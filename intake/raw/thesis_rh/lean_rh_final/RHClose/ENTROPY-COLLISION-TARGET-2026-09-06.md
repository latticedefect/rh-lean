# Entropy collision target: a local Bregman barrier with the correct direction

This note isolates one sufficient collision-prevention statement.  It is a
research target, not a theorem about the zeros of `H`, and it does not supply a
graph-to-Xi map.  The project currently proves

    RealRootedApprox (H (1/8)),
    partial_t H = -partial_z^2 H,
    RH <-> Lambda' <= 0.

Thus the missing direction is from `T = 1/8` down to every positive time and
then, by closedness/local uniform convergence, to time zero.

## 1. Exact finite gap system, without unfolding

Let

    x_1 < ... < x_n,
    g_i = x_{i+1} - x_i,
    d_ab = x_b - x_a = sum_{a <= k < b} g_k,

and suppose the roots follow the finite heat-zero ODE

    x_i' = sum_{j != i} 2/(x_i-x_j).

For an adjacent gap, direct subtraction of the two velocities gives

    g_i' = 4/g_i - 2 g_i A_i,

    A_i = sum_{j != i,i+1}
            1 / ((x_{i+1}-x_j)(x_i-x_j)) >= 0.                 (1)

Every product in (1) is positive because no other root lies inside an
adjacent gap.  Therefore the squared gap `q_i = g_i^2` satisfies the exact
scalar equation

    q_i' + 4 A_i q_i = 8.                                      (2)

If `A_i` is locally integrable, (2) also gives the exact backwards formula

    q_i(t) = exp(int_t^T 4A_i)
             [q_i(T) - 8 int_t^T exp(-int_s^T 4A_i) ds].       (3)

Consequently a proposed direct screening estimate has the correct direction
only if it proves

    q_i(T) > 8 int_t^T exp(-int_s^T 4A_i) ds                   (4)

for every `t > 0`.  Merely using `A_i >= 0` gives an upper bound on the
integral in (4), not the strict inequality needed for all positive times.  In
the two-root example `A_i=0`, (3) is `q(t)=q(T)-8(T-t)` and recovers the
positive-time collision in `z^2-2(t-a)`.

There is also an exact nonlinear-diffusion form.  Let `D` be the incidence
matrix with `(Dx)_i=x_{i+1}-x_i`, and put

    E(g) = -2 sum_{a<b} log d_ab(g),
    M = D D^T.

Then

    x' = -grad_x E,                 g' = -M grad_g E.           (5)

Here `M` is symmetric positive definite, with diagonal `2` and adjacent
off-diagonal entries `-1`.  It is the edge-path mobility.  On a finite free
line its boundary row sums do not vanish, so it is not itself a conservative
Markov generator.  On the formal two-sided infinite path the corresponding
operator is the reversible counting-measure Laplacian, but passage to that
form requires tail convergence and boundary control.

No nonlinear unfolding of the ordinates is permitted in (1)-(5).  If
`y_i=F(x_i)`, then `y_i'=F'(x_i)x_i'`; applying the original ODE directly to
the `y_i` drops this factor and changes all denominators.

## 2. The relative log barrier

Fix an ordered positive reference configuration `xi_1 < ... < xi_n`, such as
the classical locations, and write `delta_ab = xi_b-xi_a`.  For

    phi(r) = r - 1 - log r,   r > 0,

the Bregman divergence of `E` at the reference gaps is exactly

    B(x | xi)
      = E(g)-E(g*)-<grad E(g*),g-g*>
      = 2 sum_{a<b} phi(d_ab/delta_ab).                         (6)

This is the same convex renormalization as Rodgers--Tao's
`L(r)=log(1/|r|)+|r|-1` when the ordered ratio is positive.  Its decisive
advantage over the unrenormalized total energy is that every summand in (6) is
nonnegative.  In particular, a bound `B <= C` implies for every adjacent gap

    phi(g_i/delta_i) <= C/2,
    g_i >= delta_i exp(-1-C/2),                                (7)

because `phi(r) >= -1-log r`.  No upper bound on the other pair distances is
needed.

For a localized weighted version

    B_W(x | xi) = 2 sum_{a<b} W_ab phi(d_ab/delta_ab),
    W_ab >= 0,                                                  (8)

the exact pointwise consequence is

    g_i >= delta_i exp(-1-C/(2 W_{i,i+1}))                     (9)

whenever `B_W <= C` and `W_{i,i+1}>0`.  This displays the indispensable local
weight condition: on every core window whose gaps are to be protected,
`W_{i,i+1}` must have a positive lower bound in the graph/tower limit.

An averaged global entropy with vanishing atom weights does not suffice. As
a scalar diagnostic, if `0 < w_N < 1` and `w_N -> 0`, set
`r_N=exp(-1/w_N)`. Then

    w_N phi(r_N) = 1-w_N+w_N exp(-1/w_N) <= 1,

while `r_N -> 0`. This also has a geometrically consistent three-particle
example: take current gaps `(r_N,1)`, reference gaps `(1,1)`, and pair weights
`W_12=w_N`, `W_23=W_13=(1-w_N)/2`. The three pair ratios are respectively
`r_N`, `1`, and `(1+r_N)/2`; their weighted barrier (8) is at most
`2 + log 2 - 1/2`, while the first adjacent gap tends to zero. It is not
necessary or consistent to hold all the other pair ratios equal to one.
Thus a bounded probability-normalized entropy can hide one collapsing gap.
The repair is a local conditional entropy, a pointwise
entropy-density estimate, or a transfer for which `C_N/W_{i,i+1}` stays
bounded on each protected window.  Positivity of each weight at a fixed finite
level is not a uniform tower statement.

## 3. The monotonicity that is false

Equation (5) does not make (6) a Lyapunov function for a fixed arbitrary
reference.  Differentiation gives

    B'(x | xi)
      = -(grad E(g)-grad E(g*))^T M grad E(g),                  (10)

which has no fixed sign.

There is already an exact three-particle counterexample.  With current gaps
`g=(1,2)` and reference gaps `g*=(1,1)`,

    grad E(g)  = (-8/3,-5/3),
    grad E(g*) = (-3,-3),
    g'         = -M grad E(g) = (11/3,2/3),

and hence

    B' = (1/3,4/3) dot (11/3,2/3) = 19/9 > 0.

So the desired upper bound cannot be obtained by asserting that the
finite-gas Bregman gap energy dissipates.  A stationary reference would repair
the algebra, but the finite free log gas has no stationary scale: its cloud
expands.  Confinement, a moving/self-similar reference, or an infinite
renormalized equilibrium introduces extra terms which must be estimated
rather than discarded.

The standard finite repair also shows why equal gaps are the wrong finite
reference.  Around a putative collision time `a`, write

    x(t) = sqrt(t-a) y(tau),   tau = log(t-a).

Homogeneity of the force turns the ODE into

    dy/dtau = force(y) - y/2
            = -grad_y (E(y) + (1/4) sum_i y_i^2).              (10a)

The stationary configuration is a suitably scaled Hermite-root
configuration, whose gaps are not all equal once there are at least four
particles.  This rescaling depends on the candidate time `a`; it does not
produce an a priori barrier against an unknown collision.  It also must not be
confused with the arithmetic-progression equilibrium of the renormalized
two-sided infinite gas or with a graph's uniform density.

## 4. One sufficient local collision criterion

The strongest clean target suggested by (6)-(9) is the following.  Start a
compatible polynomial approximation `P_N(T,.)` with simple real roots at
`T=1/8`, and evolve it backwards by the same heat equation for as long as its
roots remain real and simple.  Use the original ordered ordinates, with a
fixed positive reference spacing.  For every `epsilon>0` and every fixed core
index/spatial window `J`, require an a priori estimate, valid up to the first
possible collision,

    sup_N sup_{epsilon <= t <= T} B_{N,J}(t) <= C_{epsilon,J},  (11)

where `B_{N,J}` is of the form (8), all adjacent pairs in the core have
`W_{i,i+1} >= w_{epsilon,J}>0`, and their reference gaps have
`delta_i >= delta_{epsilon,J}>0`.  The cutoff may taper only in a padded
window outside the core.

Then (9) gives the uniform core estimate

    g_i^N(t) >= delta_{epsilon,J}
                exp(-1-C_{epsilon,J}/(2w_{epsilon,J})) > 0.    (12)

At a first finite-polynomial loss of real-rootedness, two adjacent real roots
must collide.  Taking a core containing that pair contradicts (12).  Hence the
approximants remain real-rooted for every `t in [epsilon,T]`.  Given the
separate, still-required locally uniform convergence `P_N(t,.) -> H_t`, this
puts every `t>0` in `ApproxTimes`.  The proved closedness of `ApproxTimes` and
`H_t -> H_0` locally uniformly then put `0` in `ApproxTimes`, which is enough
for `Lambda'<=0` and RH in the present project.

The constants in (11) are deliberately allowed to diverge as `epsilon -> 0`.
A bound uniform through `t=0` would force the limiting adjacent gaps to stay
positive and would therefore prove simplicity at time zero.  Simplicity is
stronger than RH and is not needed.  Compact-positive-time collision
prevention plus closedness at zero allows multiple real zeros at time zero.

The criterion is an implication, not a construction.  It also needs a
compatible polynomial heat approximation; `RealRootedApprox(H(T))` alone does
not automatically say that arbitrary approximants may be heat-evolved
backwards while retaining locally uniform convergence.

## 5. Exact graph-entropy direction and the missing transfer

For a reversible graph density with mean one, reverse relative entropy is

    R_G(f) = -sum_e pi_e log f_e
           =  sum_e pi_e phi(f_e),

and along graph forward time `tau`, `R_G'(tau)<=0`.  To supply (11), a transfer
must have the direction

    B_{N,J}(t) <= A_J R_G^N(T-t) + b_J,                        (13)

with `R_G^N(0)` uniformly finite and the local atom/edge weights required
above.  Since `tau=T-t` increases while Xi heat time decreases,

    R_G^N(T-t) <= R_G^N(0),

and (13) yields the needed *upper* bound on the zero barrier.  Matching graph
time to `t` in the same orientation gives only forward dissipation and does
not control the backwards journey.  A lower bound on `B`, or an inequality
`R_G <= B`, is also useless for excluding `B -> +infinity`.

No identity or inequality of the form (13) is currently known in the project.
For (13) to arise coordinatewise from graph entropy, the graph density
component must be quantitatively comparable to the normalized original gap
or pair distance, and its stationary weight cannot vanish on a fixed core as
the tower grows.  The graph normalization `sum pi_e f_e=1` is substantive:
raw gap ratios do not satisfy it, so one cannot simply rename them `f_e`.

## 6. Mirror, tail, and boundary terms that the missing estimate must include

For the actual even function, use the full ordered set of zeros
`x_{-j}=-x_j`.  In the positive-half description, (1) includes the mirror
terms

    1 / ((x_{i+1}+x_m)(x_i+x_m)),   m>=1,

including the mirrors of the two selected roots.  The central adjacent gap is
`x_1-x_{-1}=2x_1`; it too must be protected against a positive-time collision
at the origin.  Omitting negative zeros changes `A_i` and the dynamics.

The individual infinite velocities are principal-value sums.  Their
difference in (1) has one extra inverse-distance power and is expected to be
absolutely convergent under the classical-location bounds, but this
convergence, differentiation, and uniformity in time must be proved.  For a
localized version of (5) or (10), summation by parts creates flux/commutator
terms where the cutoff changes.  Interactions with roots outside the padded
window are tail terms, not zero.  A valid proof of (11) must bound all three:

1. mirror and central-gap contributions;
2. principal-value/tail limits from distant roots;
3. cutoff boundary flux, uniformly in the approximation/tower limit.

These are exactly the places where a formal infinite reversible diffusion can
cease to justify a finite localized entropy estimate.

## 7. Relation to Rodgers--Tao

Rodgers and Tao, *The de Bruijn--Newman constant is non-negative*, corrected
version 5, [arXiv:1801.05914v5](https://arxiv.org/abs/1801.05914v5), assume for
contradiction that the Newman constant is negative.  That assumption already
gives a real, simple zero flow on an interval to the left of time zero.  They
prove quantitative individual gap bounds and then use smoothly truncated,
renormalized Hamiltonian and inverse-square energies; version 5 specifically
repairs boundary contributions in the energy argument.  Their
`L((x_j-x_k)/(xi_j-xi_k))` is precisely the pair Bregman summand in (6).

Their result is the complementary lower bound on the Newman constant.  It
cannot be reversed into the upper bound required for RH, because its real-zero
ODE and gap estimates are used only after assuming the existence of the real
interval on which the ODE is valid.  In the normalization specified for this
project, Rodgers--Tao time is four times project time.

The single zeta-specific missing input is therefore (13), including compatible
approximants and the local-weight, mirror, tail, and boundary estimates needed
to make (11) hold on every compact positive-time window.  Establishing only
the finite identities (1), (5), or graph entropy dissipation does not provide
that input.
