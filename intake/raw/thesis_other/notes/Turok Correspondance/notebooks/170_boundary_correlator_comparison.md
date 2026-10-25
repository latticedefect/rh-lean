# Boundary correlators of the squared Brandt kernel

**2026-09-08 — direct follow-up to Section 4 of the Turok letter.**

## Result

For the fixed level-167 matrix and the three-vertex cut used in notebooks 44 and 96, the **entire projected golden-sector Gaussian covariance is identical** under three different boundary constructions: cutting before squaring, pinning the shed fields in the original squared action, and integrating out those fields. Mixed covariances between the golden sector and its core complement vanish. This is stronger than preserving two eigenvalues or a trace.

The full core covariances are **not** identical. For the same local field difference, their regulator-free variances are approximately **4.568119**, **2.565321**, and **9.519437**, respectively. The last limit exists for this zero-sum observable, not for an individual field value. A controlled change to an interior edge breaks golden protection even while preserving nonnegative hopping, detailed balance, and the uniform mode.

**Status:** the specified finite Gaussian boundary comparison is resolved. Its interpretation as the dimension-zero cosmological correlator, its continuum boundary conditions, and its coupling to the thermal trace anomaly remain open. No primordial tilt or physical spin claim follows from this calculation.

## 1. Existing ingredients and conventions

This calculation builds on, rather than replaces:

- Notebook 44: the golden characteristic factor survives the raw principal-submatrix cut.
- Notebook 96: golden eigenvectors vanish at the shed vertices; that receipt also discusses a separate flow/boundary interpretation.
- Notebook 167: the weighted state space, the two different inverse pencils, and the exact zero-mode prescription.
- Chapter 15 §15.10.8: an existing Gaussian covariance and core/shed decomposition for a different kernel, `(beta I-B)^(-1)`. Its statements are not substituted for a squared-kernel calculation here.

The script reconstructs `BrandtModule(167).hecke_matrix(2)` and the level-prime involution directly in Sage, with the same monodromy weights as notebook 167. Set

$$H=3I-B,\qquad \Pi=\operatorname{diag}(\pi),\qquad \pi_i\propto1/w_i,\qquad \sum_i\pi_i=1.$$

Then ΠH = HᵀΠ. The raw H is not Euclidean symmetric; h = Π¹ᐟ²HΠ⁻¹ᐟ² is symmetric. The positive quadratic model tested is

$$S_\epsilon(\phi)=\frac12\phi^T\Pi(H^2+\epsilon I)\phi,\qquad
\Sigma_\epsilon=\langle\phi\phi^T\rangle=(H^2+\epsilon I)^{-1}\Pi^{-1},\qquad\epsilon>0.$$

The extra Π⁻¹ matters: the inverse response operator and the covariance of the raw field coordinates are different matrices. In orthonormal coordinates ψ = Π¹ᐟ²φ, the covariance is simply (h²+εI)⁻¹. This is a positive Euclidean Gaussian test, not a construction of an indefinite Krein path integral or a Lorentzian causal propagator.

Use the original zero-based Brandt labels:

$$C=\{1,2,3,4,5,6,7,8,9,10,13,14\},\qquad S=\{0,11,12\}.$$

The inherited core metric is Π_C = (6/83)I₁₂. It is **not renormalized after the cut**. Changing that normalization would change numerical covariances and obscure the comparison.

## 2. The three constructions really are different

Write Kε = H²+εI, and use C/S subscripts for its blocks.

### A. Cut first, then square

$$K_{\rm cut}=H_{CC}^2+\epsilon I_C,\qquad H_{CC}=3I_C-B_{CC}.$$

This retains the diagonal 3 of the original H, as in notebook 44. It is not the intrinsic degree Laplacian of the irregular cut graph, and not the row-normalized evolved core of letter Section 3.

### B. Pin the shed field values to zero

Restrict the original quadratic action to φ_S = 0:

$$K_{\rm pin}=(H^2)_{CC}+\epsilon I_C
=H_{CC}^2+H_{CS}H_{SC}+\epsilon I_C.$$

The difference from A is a positive rank-three boundary term. In the original core labels,

$$H_{CS}H_{SC}=2|1\rangle\langle1|+3|2\rangle\langle2|+|9\rangle\langle9|.$$

Although φ_S is set to zero, Hφ on the shed vertices need not vanish. The full action still charges that contribution to its squared norm. Cutting H first drops it. Thus “cutting a squared theory” and “squaring a cut theory” are not interchangeable boundary prescriptions.

### C. Integrate out the shed fields

Gaussian marginalization gives the Schur complement

$$K_{\rm marg}=K_{CC}-K_{CS}K_{SS}^{-1}K_{SC},\qquad
\Sigma_{\rm marg}=K_{\rm marg}^{-1}\Pi_C^{-1}=(\Sigma_\epsilon)_{CC}.$$

The script independently checks this against the Schur complement of the **symmetric action matrix** $\Pi K_\epsilon$, and checks that pinning gives the conditional covariance, whereas integrating out gives the marginal covariance. The metric Π is fixed throughout.

For each tested positive regulator, the three full covariance matrices differ. Both Σ_cut − Σ_pin and Σ_marg − Σ_pin are positive semidefinite: fixing field values suppresses fluctuations relative to these alternatives. No ordering between Σ_cut and Σ_marg is assumed.

## 3. Why the whole golden covariance survives

Let P_g = (I−U₁₆₇)/2 be the rank-two golden projector in the convention of notebook 167. The exact support checks give

$$\operatorname{im}P_g\subset C,\qquad H_{SC}P_{g,C}=0,\qquad
(H^2)_{SC}P_{g,C}=0.$$

In particular, the three boundary penalty directions also annihilate the golden sector. Its orthogonality to the uniform mode is checked separately.

The golden sector therefore reduces all three kernels, and their restrictions to it coincide. For every ε > 0, uniqueness of the inverse on that sector gives equality of the complete golden covariance, not just its trace. In the inherited core coordinates, Π_C is scalar, so P_g,C is also an ordinary orthogonal projector and the complementary mixed covariance blocks vanish.

The spectral statement can be written as an exact rational matrix identity. The two golden H eigenvalues have sum 7 and product 11; their squares have sum 27 and product 121. Consequently,

$$
(H_{CC}^2+\epsilon I_C)^{-1}P_{g,C}
=\frac{[(\epsilon+27)I_C-H_{CC}^2]P_{g,C}}
{\epsilon^2+27\epsilon+121}.
$$

The same right-hand side is obtained from the pinned and marginalized inverse response operators. In **orthonormal golden coordinates**, the covariance trace is therefore

$$\operatorname{Tr}_g C_\epsilon
=\frac{2\epsilon+27}{\epsilon^2+27\epsilon+121}
\longrightarrow\frac{27}{121}.$$

The numerator 27 in the thesis is the trace of the **kinetic square**; the zero-regulator covariance trace is **27/121**, not 27. Neither quantity yields the proposed cosmological ratio 27/28 without a separate physical mapping.

As a convention check, the script also verifies the other pencil from notebook 167:

$$\operatorname{Tr}_g(H+\mu I)^{-2}
=\frac{2\mu^2+14\mu+27}{(\mu^2+7\mu+11)^2}.$$

This is not the same regulated function as adding ε to H². Both have the same zero-shift golden limit, but their full zero-mode poles are different. The three-way numerical tables here use ε added to H² throughout.

The proof also explains finite pinning tests: adding a positive potential supported only on the shed vertices annihilates the golden subspace. Exact checks at pinning strengths 1/3, 1 and 7 preserve its full inverse response.

## 4. The zero mode cannot be silently discarded

H and H² have a uniform zero mode. With the normalized inherited metric,

$$\Sigma_\epsilon=\frac{\mathbf1\mathbf1^T}{\epsilon}+F+O(\epsilon),\qquad
F=(H^\#)^2\Pi^{-1},$$

where the group inverse in raw coordinates is the notebook-167 construction

$$H^\#=(H+P_0)^{-1}-P_0,\qquad P_0=\mathbf1\pi^T.$$

Marginalizing retains this pole on the core. At ε = 0, its Schur kernel has rank 11 and kernel spanned by the core constant vector. In contrast, the cut-square and pinned-square kernels are positive definite on the twelve core coordinates.

An individual core field variance therefore diverges in the unpinned marginal model. A zero-sum observable, such as φ₁−φ₂, has no uniform-mode contribution and has a finite limit. Subtracting the full pole before restricting gives F_CC. That finite matrix is not simply the unconstrained inverse of the zero-regulator Schur kernel. The checked relation is

$$Q_C F_{CC}Q_C=K_{\rm marg}(0)^+\Pi_C^{-1},\qquad
Q_C=I_C-\frac{\mathbf1_C\mathbf1_C^T}{12}.$$

Thus the two prescriptions agree on zero-sum core sources, while their treatment of the constant component must remain explicit. A regulator, a fixed mean, and a removed degree of freedom should not be described as the same operation.

## 5. A local observable distinguishes the boundaries

Choose O = φ₁−φ₂, using original vertex labels. This source is zero-sum and has zero projection onto the golden subspace. With the inherited metric and unit coefficient in the stated action:

| Boundary construction | Limit of ⟨O²⟩ as ε → 0 | Decimal |
|---|---:|---:|
| Cut first, then square | 1278781/279936 | 4.5681191415 |
| Pin shed field values | 1538903/599887 | 2.5653214689 |
| Integrate out shed fields | 31100/3267 | 9.5194367922 |

These are exact rational results, with decimals shown only for comparison. They are dimensionless variances in this finite normalization, not measured cosmological amplitudes. The marginal limit is well-defined because this particular source cancels the uniform pole.

The covariance comparison is therefore selective: **the golden observable sector is protected, not every local observable on the core**. A physical identification of the cosmological scalar must specify which observables it uses before inheriting the protected result.

## 6. Negative control: conservation alone does not protect it

To test the boundary of the claim, decrease the two directed weights of the interior edge (3,4) by 1/10 and add the lost weight to the corresponding diagonal entries of B. This is a holding-weight modification, not a new Ricci-flow solution. It preserves nonnegative B, row sums three, detailed balance with the same Π, and the uniform zero mode.

The golden polynomial no longer divides the perturbed characteristic polynomial. At regulator ε = 1, the covariances projected onto the **original** golden subspace also cease to agree between cut/pinned and pinned/marginal constructions. This is an exact counterexample to protection by row-sum conservation alone.

The protection proved above depends on the specific invariant sector and its vanishing coupling to this boundary. It cannot be transferred automatically to arbitrary bulk perturbations, different cuts, or the evolving weighted core.

## 7. What this closes, and what remains

**Closed within the stated finite model:** the distinction among the three boundary kernels, the exact equality of their golden-sector covariances, the absence of mixed golden/core-complement covariance, the zero-mode prescription, and an explicit local counterexample to full boundary independence.

**Still open physically:** the identification of this positive Gaussian kernel with the relevant Fradkin–Tseytlin field; the curvature terms and boundary data of a continuum fourth-order operator; the relation of the cut to the cosmological bang; the scalar's coupling to the plasma trace anomaly; and the derivation of the primordial power spectrum. In particular, Gaussian protection here does not establish that interactions preserve it.

The useful next dynamical question is whether the actual interaction couples the golden sector back to the boundary-sensitive complement. The proposed covariances provide a baseline for that test. Repeating the two-eigenvalue calculation is no longer the missing step.

## Reproducibility

Script: `170_boundary_correlator_comparison.sage`. Saved output: `_out/170_boundary_correlator_comparison.json`.

**127 named checks pass.** Matrix calculations use exact rational arithmetic, with rational-function identities for the protected response and the Schur restriction at arbitrary regulator. Full covariance/conditioning checks additionally run at ε = 1/100, 1/10, 1 and 10. Decimal display does not enter the equalities. The output records the metric, vertex convention, matrix hash, core golden projector, local variances, and negative control. No Lean formalization or continuum validation is claimed.

Run from the project root:

```sh
DOT_SAGE="$(mktemp -d /private/tmp/boundary-sage.XXXXXX)" \
  /opt/homebrew/Caskroom/miniconda/base/bin/sage -python \
  'thesis_final/notes/Turok Correspondance/notebooks/170_boundary_correlator_comparison.sage'
```

The script prints JSON without writing output files. `sage -python` avoids generating a preparsed source beside the notebook; the temporary `DOT_SAGE` keeps runtime caches within the writable temporary directory. The letter and thesis chapters were not modified in this calculation pass.
