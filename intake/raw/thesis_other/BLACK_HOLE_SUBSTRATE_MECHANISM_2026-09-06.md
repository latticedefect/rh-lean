# A mechanism on the black-hole substrate

**Source-priority correction (2026-09-06):** The chapters already contain the scalar candidate `H²=(3I-B₂)²` and its Ward zero mode. The scale action below is an additional speculative ansatz; it must not replace that existing construction or be presented as its derivation. See the [chapter Sage audit](CHAPTER_SAGE_MECHANISM_AUDIT_2026-09-06.md) for the reproduced calculations and the distinctions between the original Brandt operator, raw flowing weights, and row-normalized transition operator.

2026-09-06. Spacetime is the collective black-hole packing in the proposed framework. The microscopic objects are the higher-dimensional extremal cells; the fifteen curve classes label arithmetic configurations, while 8/16/24 label the packing ranks. The following separates a closed finite kinetic model from its proposed physical interpretation and from a still-unproved selection of matter states.

## One evolving object

Use the existing nonnegative weights on the support of \(B=B_2(167)\). Write

\[
W_{ij}=B_{ij}\exp(\sigma_i+\sigma_j+h_{ij}),\qquad h_{ij}=h_{ji}.
\]

Here \(\sigma\) parameterizes rescaling and \(h\) the relative coupling changes not represented by rescaling. Calling them local dilation and shape fields of the black-hole packing is **identification-grade**. The finite indices remain the fifteen arithmetic configurations; a continuum spatial assignment is not supplied by this parameterization. In particular, the scalar need not mean changing an isolated extremal hole's radius while keeping all its charges fixed.

Define

\[
d_i=\sum_j W_{ij},\qquad P_{ij}=W_{ij}/d_i,\qquad T=3P,\qquad H=3I-T.
\]

The actual normalized Ricci law closes on these variables:

\[
\dot W_{ij}=W_{ij}(\bar\kappa-\kappa_{ij}[P]),\qquad
\frac d{ds}\log\frac{W_{ij}}{W_{kl}}=-(\kappa_{ij}-\kappa_{kl}).
\]

The state of the couplings determines transition probabilities; their transport distances determine curvature; curvature changes the couplings. Thus a closed finite geometric kinetics already exists. Its interpretation as microscopic black-hole relaxation, and its relation to physical time, remain assumptions. It is not necessary to introduce an independent spacetime on which this network lives.

Hartnoll phases are another observable of this same state:

\[
\lambda_a(T)=2\sqrt2\cos\theta_a,\qquad
\mu_a^{\rm H}=i\theta_a/\beta.
\]

The formula has real \(\theta_a\) only inside the fixed \(q=2\) spectral band. Prior tests found that some flowing modes leave it. The per-step real chemical cost in the Ricci KL update and this imaginary oscillator chemical potential are different quantities connected through \(W\); they are not interchangeable forces. A Hecke eigenstate has globally correlated prime phases, while arbitrary reweighted matrices need not remain Hecke operators. [Hartnoll–Yang](https://arxiv.org/html/2502.02661v2#S6).

## Why the scalar and the Ward structure meet

Turok's construction uses a positive scale variable \(\Omega=e^{g\sigma}\). In its continuum setting,
\(\Box\Omega/\Omega=g\Box\sigma+g^2(\partial\sigma)^2\). Squaring produces the linked quadratic, cubic and quartic derivative terms of the perfect-square theory. The parent gravitational Ward identity protects that relationship. This is the relevant scalar mechanism, rather than identifying a fourth derivative of a spectral potential with a spacetime field merely because both are quartic. [Anderson–Bateman–Herzog–Turok, §5](https://arxiv.org/html/2608.12210#S5).

A finite analogue can be constructed and checked. Put \(x_i=e^{\sigma_i}>0\), \(W=XBX\), and \(L_x=I-P_x\). Define

\[
\mathcal A[x]=\frac12\sum_i\pi_i(x)
\left(\frac{(L_xx)_i}{x_i}\right)^2,
\qquad
\pi_i=\frac{d_i/D_{ii}}{\sum_jd_j/D_{jj}},
\]

where \(D\) contains the Brandt monodromy weights. **This is a proposed finite Euclidean action, not a derived Lorentzian black-hole action.** Its positivity and invariance under \(x\mapsto cx\) are exact. The latter is the finite shift \(\sigma\mapsto\sigma+\log c\).

For a fixed reference \(L=I-P\), its exponential ratio expands as

\[
e^{-\epsilon v}L(e^{\epsilon v})
=\epsilon Lv-\epsilon^2\Gamma(v)+O(\epsilon^3),
\quad
\Gamma_i(v)=\tfrac12\sum_jP_{ij}(v_j-v_i)^2.
\]

This is the discrete origin of a squared Laplacian together with linked derivative interactions. The minus sign reflects the positive graph-Laplacian convention. The finite expression has higher terms because a discrete Laplacian has no exact continuum chain rule; no continuum limit was established in this test.

Row normalization gives \(H\mathbf1=0\) for every configuration. This protects the reference mode. It does not by itself prove the continuum renormalization identity \(Z_\sigma=Z_1=Z_2\). The finite scalar symmetry and Turok's gravitational Ward identity are related structural targets, not the same theorem.

## Born probabilities and Krein structure during deformation

The positive metric \(G=\operatorname{diag}(\pi)\) satisfies \(GT=T^tG\). At fixed geometry, this supports unitary evolution and normalized Born probabilities. On the pure-scale family, the indefinite energy form obeys

\[
GT=\frac{3}{\sum_i d_i/D_{ii}}\,X D^{-1}BX.
\]

This is an invertible congruence of the original energy form, so its \((8,7)\) inertia is preserved for **every** positive scale vector. This gives a precise compatibility of scalar dilation with the Krein structure. It does not prove stability merely from \(8>7\), and it does not identify this form with Turok's interacting ghost parity.

When geometry changes, instantaneous unitarity is insufficient. A norm-compatible transport is

\[
\dot\psi=-iH\psi-\tfrac12G^{-1}\dot G\,\psi,
\]

which gives \(d(\psi^\dagger G\psi)/ds=0\). The script checks the cancellation exactly. This connection is a kinematic choice; the model has not derived its physical clock. It also does not conserve the moving energy form \(GT\) automatically. Therefore the old fixed-operator ghost-decoupling calculation cannot simply be applied unchanged to evolving weights.

The golden unit has a separate exact contact with the scalar host symmetry. In lightcone field coordinates, the transformation

\[
(\Omega,\Upsilon)\mapsto(\varphi^2\Omega,\varphi^{-2}\Upsilon)
\]

preserves the \(O(1,1)\) product \(\Omega\Upsilon\). Exchanging the fields inverts this transformation. Thus the norm-one squared golden unit supplies a discrete subgroup of the host's continuous scale symmetry. Identifying it with a physical dilation step, or identifying this field-space pairing with the Brandt energy pairing, needs an additional map.

## What the new Sage test actually decides

The finite scale-only ansatz is too small for the measured Ricci motion. Including the three nonzero loops, there are 22 independent supported weights. The scale incidence matrix
\(E_{(ij),k}=\delta_{ik}+\delta_{jk}\) has rank 15. The saved exact initial Ricci logarithmic velocity has augmented rank 16: it lies outside the scale image. An exact left-null witness evaluates to 4 rather than zero.

The orthogonal decomposition

\[
\dot\sigma=(E^tE)^{-1}E^t\dot{\log W},\qquad
\dot h=\dot{\log W}-E\dot\sigma
\]

is computed explicitly. The relative-coupling space has dimension seven, and the actual initial shape component is nonzero. This seven is a dimension of this parameterization, **not a demonstrated identification with the seven negative Krein directions**. Scale plus relative-coupling variables give a faithful finite description; a lone scalar does not.

The scalar action's zero is the uniform scale configuration. Connectivity makes that its only zero modulo overall scale. Its small-field Hessian is proportional to \(L^tD^{-1}L\), with one zero mode. The softest nonconstant excitation has \(\lambda=2.639326679\ldots\), in the wild sector, not the golden pair. The scalar perfect square by itself therefore does not select golden matter.

Nor does the local gas factor do so: for positive \(u\), \(1/(1-u\lambda+2u^2)\) increases with \(\lambda\) wherever the denominator is positive. At the tested \(u=1/10\), it favors the photon, or the largest wild eigenvalue after excluding the photon.

There is an exact **conditional sector selector**:

\[
\Pi_g=\frac{I-U}{2},\quad \operatorname{rank}\Pi_g=2,
\quad (B^2+B-I)\Pi_g=0.
\]

Imposing odd sheet parity selects the golden representation. Prior exact-map tests show Ricci evolution preserves that representation, while changing its eigenvalues. A generic scalar background does not preserve the sheet swap; a sheet-even background does. Thus parity compatibility is a real restriction, not automatic. Neither the scalar action nor the chemical factor tested here derives the odd boundary condition or preferential occupation of that sector.

## The physical synthesis and its precise status

**Identification-grade mechanism:** internal configurations of the extremal cells supply arithmetic transition channels; collective dilation and relative distortion change their couplings; the resulting operator determines propagation, probability and spectral phases; transport curvature supplies a relaxation rule for the same couplings. The Ward constraint protects the collective reference mode. The scalar sector describes dilation, while the additional relative-coupling degrees of freedom are needed for the observed relaxation and any proposed frustration-based matter selection.

Prime norms occur because the proposed internal transitions are isogenies/ideal correspondences, whose composite degrees factor into prime-degree operations. Turning that arithmetic classification into microscopic tunneling amplitudes or dynamical transition rates between black-hole configurations is still a physical derivation to perform. The previous E₈/icosian witness realizes the arithmetic operator; it does not compute such amplitudes.

There is therefore a closed finite geometric kinetic model, a newly tested scalar-scale action, and an exact parity-based sector selector. There is not yet a derivation that the microscopic cell interactions impose that selector and the particular Ricci law together. This locates the missing interaction rather than replacing it with another numerical correspondence.

## Verification

[Sage source](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/cell_scale_ward_krein_model.sage>) · [Exact results](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/cell_scale_ward_krein_model.json>) · [Run log](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/cell_scale_ward_krein_model.log>).

**31 checks passed**, using rational arithmetic and exact real-algebraic eigenvalues. The Ricci tangent is the earlier exact LP result, not a newly fitted trajectory. This test stands on the fully read Mathlib `LinearAlgebra/QuadraticForm/Real.lean` (Sylvester inertia), the previous exact Ricci receipt, the actual Chapter 11 metric definitions, and Turok's §5 field redefinition read in full. The initial corpus search covered SpherePacking, vendored Mathlib and all three required sibling namespaces. The physical identifications above remain separate from these algebraic checks.
