# Ricci thermodynamics and the arithmetic tooth lift

12 September 2026. Connection of existing source results; no new Lean build.
The entropy second variations below were already derived in
`lean_rh_final/RHClose/ENTROPY-ROUTE-2026-09-06.md`. The new connection is their
exact normalization against the degeneracy factorization and degree-zero
condition now in `RHClose/ThetaDegeneracyTooth.lean`.

## 1. One perturbation supplies both forms

Let B be a finite nonnegative matrix with constant row sum d, and suppose
positive widths satisfy B_ij w_j = B_ji w_i. Put

\[
Z=\sum_i w_i^{-1},\quad \pi_i=(Zw_i)^{-1},\quad
L=dI-B,\quad c_{ij}=\pi_iB_{ij}=c_{ji}.
\]

For a positive density f of pi-mass one, define

\[
R_\pi(f)=-\sum_i\pi_i\log f_i,\qquad
\mathcal I_B(f)=\frac12\sum_{ij}c_{ij}
  \frac{(f_i-f_j)^2}{f_if_j}.
\]

Along f'=-Lf, the existing GraphRelativeEntropy theorem gives
R'=-I_B. For a pi-centered vector v and f=1+epsilon v,

\[
\left.\frac{d^2}{d\epsilon^2}R_\pi(1+\epsilon v)\right|_0
 =\sum_i\pi_i v_i^2=\|v\|_\pi^2,
\]

\[
\lim_{\epsilon\to0}\frac{\mathcal I_B(1+\epsilon v)}{\epsilon^2}
 =\frac12\sum_{ij}c_{ij}(v_i-v_j)^2
 =\langle v,Lv\rangle_\pi.
\]

Proof: differentiate each finite logarithmic summand twice; the first
derivative at zero is -sum pi_i v_i=0. In the dissipation, cancel epsilon^2
and pass through the finite sum. Expand the squared difference, use symmetry
of c and the row sums to obtain the last equality. Positivity holds in a
neighborhood of zero for every fixed finite v. No level-uniform neighborhood
is asserted.

## 2. The exact dictionary to Sol's arithmetic maps

Write v_i=w_i x_i. Then

\[
\sum_i\pi_i v_i=Z^{-1}\sum_i x_i,
\qquad
\|v\|_\pi^2=Z^{-1}\sum_iw_ix_i^2.
\]

Thus degree-zero width coefficients are exactly probability-preserving
entropy perturbations. This is the same algebra as
`eichlerPhotonMoment_massScale` and `eichlerCuspidalSupport_massScale_iff`.

Whenever the tooth has the degeneracy data required by
`waveLaplacianQuadratic_eq_half_odd_normSq`, its identity gives

\[
\boxed{
R_\pi''(1;wx)=\frac{\|x\|_w^2}{Z},\qquad
\lim_{\epsilon\to0}\frac{\mathcal I_B(1+\epsilon wx)}{\epsilon^2}
=\frac{Q(wx)}{Z}
=\frac{\|A_0x-A_1x\|_{E,w}^2}{2Z}.}
\]

At B_2(167), Z=83/6, so the factors are 6/83 for the width norm
and 3/83 for the squared odd-degeneracy norm. The stationary measure itself
is instantiated in `RHClose/BrandtGraphEntropy.lean`.

These are the two forms of the SAME coefficient vector. However, actual
theta coefficients for every required arithmetic tooth remain input; the
degeneracy interface is not their construction. In the assembled carrier,
the trial tau weights on the norms and the von Mangoldt/scaling weights on
the energies must still be carried explicitly. They cannot be replaced by
one unweighted entropy sum.

## 3. What evolving Ricci weights preserve

For symmetric nonnegative multipliers a_ij(t), use raw rates
B_ij(t)=a_ij(t)B_ij and L(t)=diag(B(t)1)-B(t). Detailed balance retains the
same pi, L(t)1=0, and entropy dissipation remains exact. This is the existing
`RHClose/EvolvingBrandtEntropy.lean` result. Freezing the diagonal at dI after
the degrees change would lose this Ward identity. Receipt 179 independently
records that distinction; receipt 180 preserves it under its conditional
nonnegative flip-energy coupling to the Ricci vector field.

Preserving reversibility does not preserve the original Hecke/degeneracy
identities. A Ricci-deformed arithmetic factorization needs its own proof.
Row-normalizing the evolving rates also generally changes the stationary
measure and introduces an extra entropy derivative term.

The existing RicciClip spectral convergence can separate a fixed operator's
kernel from its positive spectral support. The supported component is
v-P_kernel v, not the heat-flow limit P_kernel v. This removes all zero modes;
degree zero removes only the constant mode unless kernel simplicity is known.
Projection preserves the PSD energy but may remove norm, so target covariance
and the separate pole coefficient must still be accounted for.

## 4. Quantitative target and existing obstruction

For a<=f_i<=b, with 0<a<=b, finite calculus gives

\[
\frac{\mathcal E_B(f)}{b^2}\leq\mathcal I_B(f)
\leq\frac{\mathcal E_B(f)}{a^2}.
\]

If sum pi_i f_i=1, necessarily a<=1<=b; Taylor's theorem also gives
Var_pi(f)/(2b^2)<=R_pi(f)<=Var_pi(f)/(2a^2).
These compare existing forms. They do not construct the map or bound its
norm uniformly across levels.

In fact `RICCI-ENTROPY-2026-09-06.md` already computes, for the edge shed from
vertex zero at level 167,

\[
\lambda_{\rm gap}(t)\leq\frac{83}{40}a_{01}(t)\longrightarrow0.
\]

Entropy monotonicity therefore cannot supply a positive uniform full-graph
gap through that surgery. A core construction must account for discarded
modes. Level-dependent tooth floors are still possible; the remaining task
is to control the SAME arithmetic coefficient map in both the entropy
Hessian and dissipation norms, with the prescribed weights, uniformly enough
for the dense-core extension in `GOLDEN_LIFT_LEAN_BRICKS_2026-09-12.md`.

The entropy derivative and arithmetic factorization have existing Lean
sources. Their normalized combination here is a finite mathematical
derivation, not a newly compiled theorem or an RH proof.
