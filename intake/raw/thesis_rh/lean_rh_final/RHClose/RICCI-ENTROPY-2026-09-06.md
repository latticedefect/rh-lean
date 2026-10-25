# Ricci flow and graph entropy: equation-level audit

Date: 2026-09-06

This note treats Ricci flow as a possible additional mechanism in the RH
stability programme.  It does not identify the arithmetic graph with a
spacetime, an RG trajectory, or a Perelman flow.  The useful result is narrower:
the current curvature-driven edge update preserves the original Eichler
reversibility measure if it is used as a family of **raw rates**, and then the
proved reverse-relative-entropy identity extends pointwise to the evolving
generator.  Row-normalising the rates instead makes the stationary measure move
and creates an extra term with no fixed sign.

## 1. Three evolutions in the corpus

They should not be called the same flow.

| Object | Actual equation | Status |
|---|---|---|
| `ClassicalRH/RicciFlow.lean` | `flowStep dt κ w = (1-dt κ)w` | A one-variable contraction lemma.  There is no graph, curvature definition, evolving metric, or entropy. |
| `RiemannHypothesis/RicciClip.lean` | `x_{n+1}=x_n-dt T x_n` for one fixed symmetric positive operator `T` | A genuine spectral-filter theorem: positive modes decay and the kernel is fixed.  Since `T` does not evolve, this is fixed-generator heat/gradient descent, not a Ricci flow of geometry. |
| notebooks 121--130 | `W_e <- s W_e(1-dt κ_e(W))`, with curvature recomputed either periodically or every step | Numerical explicit-Euler evolution of edge weights, followed by a threshold cut.  This is the only corpus object in which curvature feeds back into weights. |

Other declarations with “Ricci” or “curvature” in their names do not add a
geometric evolution.  `Framework/YangMills/RicciFlowMassGap.lean` proves
fourteen concrete nonzero-entry checks for each of two matrices and two row
eigenvector identities; its final theorem only packages those facts and does
not state the Perron--Frobenius simplicity or a positive first eigenvalue.
`YMClay/WeylRicci.lean` uses a finite arithmetic lookup called
`ricciCurvature`, while the `SigmaCurvature` files prove second-derivative
identities in a scalar parameter.  `PhotonFlow.lean`, like `RicciClip.lean`,
uses a fixed operator.  These results can be useful in their own roles, but they
do not supply an evolving metric or an entropy law along one.

The closest published graph equation is the normalized Ollivier--Lin--Lu--Yau
flow of Bai--Lin--Lu--Wang--Yau.  With positive edge lengths summing to one it is

\[
 \dot w_e=(-\kappa_e(w)+\bar\kappa_w)w_e,
 \qquad
 \bar\kappa_w=\sum_h\kappa_h(w)w_h.
\]

For an arbitrary fixed total edge length, the average is
`barκ_w=(Σ_h κ_h w_h)/(Σ_h w_h)`.  The unnormalised equation
`dot w_e=-κ_e w_e` does **not** conserve total weight.  The post-step rescaling
in the notebooks is the discrete normalization; prose that writes only
`dw/dt=-κw` and simultaneously claims conservation omits the normalization
term.  See equations (2), (4), and (9) of
[Bai et al., *Ollivier Ricci-flow on weighted graphs*](https://arxiv.org/html/2010.01802v9).

There is also a convention difference.  In the published flow, `w` is an edge
length, determines the shortest-path distance, and enters the neighbour measure
through a chosen function `γ(w)`.  In notebooks 121 and 122c,

* `dist[(i,j)] = G.distance(i,j)` is computed once from the unweighted support;
* the transport measures are `μ_i(j)=W_ij/Σ_k W_ik`;
* `W_ij` is evolved while the distance is held fixed.

Thus the notebooks implement a fixed-distance, curvature-reweighted Markov
geometry.  They are useful computations, but are not direct numerical solutions
of the metric flow in Bai et al.

## 2. What the newer computations establish

There are exact algebraic observations inside a mostly numerical workflow.

* For the normalized discrete update
  `w_e^+ = s w_e(1-dt κ_e)`, a positive live weighting is fixed exactly when
  `κ_e` is constant on all live edges.  This follows by cancelling `w_e` and is
  independent of the numerical experiment.
* The one-step share identity is exact:
  \[
  \frac{w_e^+}{\sum_h w_h^+}
   =\frac{1-dt\,\kappa_e}{1-dt\,\bar\kappa_w}
     \frac{w_e}{\sum_h w_h}.
  \]
  Hence an edge share shrinks exactly when `κ_e>barκ_w`, as long as all Euler
  factors are positive.
* Notebook 122 computes initial curvatures with rational LP data and PPL for
  several fixed weightings.  That is an exact finite computation under its
  fixed-distance convention.
* Notebook 122c recomputes curvature every Euler step with floating-point GLPK.
  At level 167 it finds a twelve-vertex component, constant live-edge curvature
  about `-0.2176131078`, and finite-difference Jacobian eigenvalues with largest
  displayed modulus about `0.993587`.  The script reports `0.992639` because it
  sorts by decreasing modulus and then takes the maximum after dropping the
  first eigenvalue; the projected mean-zero mode is instead the near-zero last
  eigenvalue.  Both numbers are below one, so the sampled local-stability verdict
  is unchanged, but the reported radius is understated.  These are numerical
  endpoint and local-stability data.
* Notebook 124 refines the same endpoint numerically and verifies the active
  optimal-transport potentials against rationalized high-precision weights.
  `algdep` outputs candidate polynomials; it does not prove that the endpoint or
  `κ*` is algebraic.
* Notebook 130 verifies negative weighted mean curvature along four sampled
  trajectories and tests a static predictor at 70 primes.  The predictor equals
  the final shed set at only 21 of 70 levels; the dynamics cannot be replaced by
  the initial curvature ordering.

The phrase "the gap grows" needs a definition.  Notebook 135 gives two different
endpoint comparisons.  The continuous-time normalized-Laplacian gap relevant to
heat decay changes from about `0.1202` initially to `0.293263` at the computed
fixed-point core.  The absolute-eigenvalue discrete-time gap, scaled to Perron
value 3, changes from `0.360673` to `0.058717` because an eigenvalue approaches
`-1`.  The first grows and the second shrinks.  The notebook samples endpoints;
it does not prove either quantity is monotone along the trajectory.

There is a sharper obstruction before taking the core.  Let the multiplier on
the unique non-loop edge from vertex `0` be `a_{01}`.  The concrete data give
`π_0=3/83` and `B_{01}=2`.  For
`h=1_{\{0\}}-π_0`,

\[
 \operatorname{Var}_\pi(h)=\pi_0(1-\pi_0)=\frac{240}{6889},
 \qquad
 \mathcal E_a(h)=\frac12\sum_{ij}\pi_iB_{ij}a_{ij}(h_i-h_j)^2
                 =\frac6{83}a_{01}.
\]

Therefore the global mean-zero Poincare gap of the evolving raw-rate graph is
at most

\[
 \frac{\mathcal E_a(h)}{\operatorname{Var}_\pi(h)}
 =\frac{83}{40}a_{01}\longrightarrow0
\]

when that bridge is shed.  Core-only heat gaps may grow while the full
fifteen-state gap collapses.  Any RH coercivity argument must project to the
core and account separately for the shed modes; entropy monotonicity on the
full evolving graph cannot provide a uniform positive gap through surgery.

Notebook 34's rates are from a different model: the surgery split is obtained
with curvature refreshed every 50 steps, but the fitted decay rate freezes
curvature at its **initial** value.  The later every-step calculations are the
more relevant dynamic test.  Neither rate comparison fixes a physical clock.

## 3. The strongest proved entropy theorem already available

`RHClose/GraphRelativeEntropy.lean` defines

\[
 R_\pi(f)=-\sum_i\pi_i\log f_i,
 \qquad
 \dot f_i=\sum_j B_{ij}(f_j-f_i),
\]

and proves, under positivity and detailed balance
`π_i B_ij=π_j B_ji`,

\[
 \frac{d}{dt}R_\pi(f_t)
 =-\frac12\sum_{i,j}(\pi_iB_{ij})
   \frac{(f_i-f_j)^2}{f_if_j}\leq0. \tag{1}
\]

With `p_i=π_i f_i` and both masses normalized this is
`D(π || p)`.  The theorem is finite-dimensional and theorem-grade.  It does not
differentiate `B`.  The concrete time-dependent raw-rate specialization is now
proved in [`EvolvingBrandtEntropy.lean`](EvolvingBrandtEntropy.lean), as
described in section 5.

Notebook 18 does not instantiate (1).  It uses `L=I-B/3`, evolves a coordinate
column `u=exp(-tL)δ_v`, and computes `Σ_i u_i log u_i` and a Fisher expression
with counting-measure sums.  It neither inserts the Eichler stationary weight
`π_i proportional to 1/w_i` nor first proves that the chosen coordinate column
is a probability in that convention.  Its sampled `W=tI+N` monotonicity should
therefore be treated as a numerical statistic until the functional is rebuilt
with the reversible measure.

## 4. Moving stationary measures: exact obstruction

Let `Q(t)` be a row generator, let `π(t)>0` be an instantaneous stationary
probability with detailed balance, and let

\[
 \dot p=Q(t)^T p,\qquad f_i=p_i/\pi_i,
 \qquad R(t)=D(\pi(t)\Vert p(t))=-\sum_i\pi_i\log f_i.
\]

Since

\[
 \dot p_i=\dot\pi_i f_i+\pi_i\dot f_i
          =\pi_i(Qf)_i,
\]

we have

\[
 \dot f_i=(Qf)_i-\frac{\dot\pi_i}{\pi_i}f_i.
\]

Using `Σ_i dotπ_i=0` and symmetrising with detailed balance gives

\[
 \boxed{
 \dot R
 =-\frac12\sum_{i,j}\pi_iQ_{ij}
       \frac{(f_i-f_j)^2}{f_if_j}
   -\sum_i\dot\pi_i\log f_i .} \tag{2}
\]

The second term has no fixed sign.  A two-state counterexample is exact.  Put,
locally near `t=0`,

\[
 \pi(t)=(\tfrac12-t,\tfrac12+t),\qquad
 Q(t)=\begin{pmatrix}-\pi_2(t)&\pi_2(t)\\
                       \pi_1(t)&-\pi_1(t)\end{pmatrix}.
\]

This generator is reversible with stationary measure `π(t)`.  At `t=0` choose
`f=(3/2,1/2)`, so `p=(3/4,1/4)`.  The conductance is `1/4`, hence the first term
of (2) is `-1/3`, while

\[
 -\sum_i\dot\pi_i\log f_i=\log 3.
\]

Therefore `dot R(0)=log 3-1/3>0`.  Instantaneous reversibility does not make
reverse relative entropy monotone when its reference measure moves.

This obstruction shows why a moving-geometry monotonicity statement needs a
coupled functional rather than plain relative entropy.  In the smooth setting,
Perelman uses

\[
 \mathcal W(g,f,\tau)=\int_M
 [\tau(R+|\nabla f|^2)+f-n](4\pi\tau)^{-n/2}e^{-f}\,dV,
\]

together with `dot g=-2 Ric`, the conjugate heat equation for
`u=(4πτ)^(-n/2)e^(-f)`, and `dotτ=-1`.  The exact derivative is a nonnegative
square,

\[
 \frac{d\mathcal W}{dt}=2\tau\int_M
 |\operatorname{Ric}+\nabla^2f-g/(2\tau)|^2u\,dV\geq0.
\]

These are equations (3.1)--(3.4) in
[Perelman, *The entropy formula for the Ricci flow and its geometric applications*](https://arxiv.org/html/math/0211159v1#S3).
No corresponding state-local graph functional tied to the corpus's edge flow is
currently defined or proved.

## 5. A concrete Ricci-to-entropy bridge that avoids the obstruction

The baseline Brandt edge evolution has a useful invariant.  Let `B^0` satisfy
the Eichler relation with fixed diagonal Eichler weights `d_i^E` and
`π_i proportional to 1/d_i^E`, so
`π_iB^0_ij=π_jB^0_ji`.  Suppose the geometric flow multiplies both orientations
of each undirected edge by one positive symmetric factor:

\[
 B_{ij}(t)=a_{\{i,j\}}(t)B^0_{ij},
 \qquad a_{\{i,j\}}=a_{\{j,i\}}.
\]

Then

\[
 \pi_iB_{ij}(t)=\pi_jB_{ji}(t)
\]

for every time.  The edge factors and the global rescaling in notebooks
121--124 have precisely this orientation-symmetric form when started from the
Brandt weighting.  Thus one can couple a density to the evolving **raw rate**
matrix by

\[
 \dot f_i=\sum_jB_{ij}(t)(f_j-f_i), \tag{3}
\]

keep `π` fixed, and obtain (1) with `B` replaced by `B(t)` at every time.  No
`dot B` term occurs in the first derivative.  This supplies an honest entropy
arrow along a curvature-driven rate family, conditional only on existence of
the edge trajectory and positivity of its rates.  It does not require the false
Münch citation in `Framework/YangMills/ContinuumLimit.lean`.

If instead one row-normalises at every time,
`P_ij(t)=B_ij(t)/d_i(t)`, then its reversible stationary probability is

\[
 \rho_i(t)=\frac{\pi_i d_i(t)}{\sum_k\pi_kd_k(t)}.
\]

It generally moves, so (2), not (1), is the applicable identity.  A graph
Perelman theorem would have to add a curvature/scale functional whose derivative
cancels or dominates `-Σ_i dotρ_i log f_i`.  No such cancellation appears in the
inspected Lean or Sage files.

### Completed formal wrapper

[`EvolvingBrandtEntropy.lean`](EvolvingBrandtEntropy.lean) now defines
`evolvingBrandtB a i j = brandtB i j * a i j` and proves the concrete
time-dependent wrapper:

```text
hasDerivAt_evolvingBrandtWeightedLogBarrier
  (a : R -> Fin 15 -> Fin 15 -> R)
  (hsymm : forall i j, a t i j = a t j i)
  (hderiv : forall i,
    HasDerivAt (f i)
      (densityVelocity (evolvingBrandtB (a t)) (fun k => f k t) i) t) :
  HasDerivAt (fun s => brandtWeightedLogBarrier (fun i => f i s))
    (-1/2 * sum_i sum_j
      (brandtPi i * evolvingBrandtB (a t) i j)
        * (f i t - f j t)^2 / (f i t * f j t)) t
```

The module also proves nonnegative rates, preservation of the fixed
`brandtPi` detailed-balance measure by symmetric multipliers, stationarity of
the constant density, zero weighted-mass velocity, mass preservation to first
order, the derivative equality, and its nonpositive specialization.  The proof
applies the existing theorem to `B(t)` pointwise and assumes no derivative of
`a`.  It connects the weight update to `GraphRelativeEntropy` without asserting
a graph Perelman formula.

Lean MCP found no diagnostics.  The selected module build passed, the manifest
covers all nine public declarations with only `propext`, `Classical.choice`,
and `Quot.sound`, and source-scanned MCP verification found no warnings.  The
raw receipts are in
[`September06EvolvingBrandtEntropy.*`](verification/September06EvolvingBrandtEntropy.mcp.md),
with hashes in
[`September06EvolvingBrandtEntropy.sha256`](verification/September06EvolvingBrandtEntropy.sha256).

## 6. UV/IR and the two clocks

Friedan proved that the nonlinear sigma-model RG acts on a space of target
metrics; the one-loop Ricci relation is a statement about that continuum model
([Friedan 1980](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.45.1057)).
Perelman explicitly described larger smooth Ricci time as a possible larger
distance/lower energy scale, but presented that passage as a speculative RG
interpretation.  Neither result identifies the notebook's fixed-distance edge
ODE with an RG scale.

The graph therefore has two uncalibrated parameters:

\[
 \dot w=a(-\kappa+\bar\kappa)w,
 \qquad
 \dot f=bQ(w)f.
\]

Rescaling `a` changes every Ricci decay rate; rescaling `b` changes every heat
rate.  A common transition matrix used in the definitions does not determine
`a/b`.  Consequently `epsilon/lambda_1` is convention-dependent until a joint
microscopic evolution or an external map `t_RG -> t_heat` fixes this ratio.
Long heat time is an equilibration/coarse-graining limit, and long edge-flow
time is a geometric endpoint; calling both "IR" is an additional scale
identification, currently open in the corpus.

## 7. What this buys toward RH, and what is still missing

`RiemannHypothesis/GroundState.lean` gives the exact all-window target

\[
 2M_0(g)^2+E_{\rm Levy}(g)+C_x(g)
 \geq \kappa(x)\int g^2,
 \qquad x>1,                                      \tag{4}
\]

for every admissible window `g`; (4) at all `x` is equivalent to the stability
hypothesis and hence RH in the current development.  Entropy monotonicity alone
only says that the graph dissipation in (1) is nonnegative.  It supplies neither
the arithmetic terms in (4) nor the quantitative floor `κ(x)`.

A testable bridge must construct, rather than merely postulate, the following
data from the Brandt/curvature flow:

1. a scale map from `(x,g)` to a graph level, a flow time, and a perturbation
   `h_{x,g}` with fixed-`π` mean zero, plus a separate photon coefficient for
   the pole moment;
2. convergence of the quadratic term of the graph entropy **dissipation**
   `1/2 Σ_ij π_i B_ij(t)(h_i-h_j)^2` to the Levy and prime-jump energies, while
   the photon square converges to `2M_0(g)^2`;
3. convergence of the entropy Hessian/norm `Σ_i π_i h_i^2` to `∫g^2`;
4. a curvature-derived, uniformly calibrated coercive bound whose limiting
   constant is at least the arithmetic `κ(x)` for every `x>1`.

Items 1--4 are absent.  The completed moving-generator theorem in section 5
isolates the geometric input cleanly: symmetric raw-rate evolution may change
the conductances while exact entropy dissipation survives.  The remaining hard
step is the arithmetic comparison/transfer and its sharp all-window lower bound.

## 8. Declarations that cannot carry the bridge

* `Framework/YangMills/ContinuumLimit.lean` declares
  `munch_entropy_monotonicity : True` and
  `perelman_surgery_monotonicity : True`.  These types assert only `True`.
  Moreover, Münch--Wojciechowski prove that lower Ollivier curvature is
  equivalent to a Lipschitz decay property for heat on a fixed graph; their
  paper does not state W-entropy monotonicity along an edge Ricci flow
  ([primary paper](https://arxiv.org/abs/1712.00875)).
* `YMClay/RicciFlow.lean` assumes merely
  `exists W : N -> R, forall n, W(n+1)<=W(n)`.  A constant sequence witnesses
  that statement, so it is not tied to any flow.
* The implication `spectral gap > 0 -> Li--Yau -> W monotonicity` is not a
  published chain.  Bauer et al. assume a curvature-dimension condition to
  derive Li--Yau estimates on a fixed graph; positivity of an arbitrary spectral
  gap does not supply that hypothesis
  ([primary paper](https://arxiv.org/abs/1306.2561)).
* `RiemannHypothesis/KappaNoncollapsing.lean` is a valid theorem about infima of
  Weil-form Rayleigh quotients.  Its use of “noncollapsing” is a name for strict
  arithmetic positivity, not Perelman's metric-volume noncollapsing theorem.

The Ricci mechanism is therefore mathematically meaningful at the level of an
evolving reversible conductance family and numerical fixed-point evidence.  Its
raw-rate entropy coupling is now formalized.  A Perelman-type graph functional,
an RG-scale orientation, a shared clock, monotone gap control along the dynamic
trajectory, and the comparison with (4) remain open.
