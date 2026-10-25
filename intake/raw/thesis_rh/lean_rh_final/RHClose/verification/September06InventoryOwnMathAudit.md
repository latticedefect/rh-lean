# Inventory-first audit of five underused groups

Date: 2026-09-06

This was a read-only source/API audit. No Lean, MCP, build, or Lean-source edit
was run. The comparison target is the accepted definition

`PolyaGap : forall x > 1, forall f, IsWindow x f ->
  (1/8) * polyaVarianceCorrection f <= polyaWeightedEnergy f`.

Equivalently, each proposed route must prove the uniform coercive estimate
`polyaVarianceCorrection f <= 8 * polyaWeightedEnergy f` on every window.
Coincident uses of `1/2`, `1/4`, `eta`, “critical line,” or “positivity” below
do not identify the underlying objects.

## Inventory table

| Group | Exact current declarations and signatures | Classification and actual input | Additional bridge required for the Pólya gap |
|---|---|---|---|
| Eta norm p-series | `RiemannHypothesis/EtaNormPSeries.lean`: `eta_norm_summable_iff (sigma : R) : Summable (fun n : N => 1 / (n:R)^(2*sigma)) <-> 1/2 < sigma`; also `_not_summable_at_half`, `_not_summable_of_le_half`, `_summable_of_gt_half`. | **Concrete arithmetic specialization**, essentially Mathlib's p-series test at exponent `2*sigma`. It supplies an exact convergence abscissa for this particular scalar sequence. It does not define the actual BBM eigenfunction, an Eichler metric, the Pólya measure, or a quadratic form. | One would need an actual transform from every window `f` to sequence coefficients, Parseval identities identifying the Pólya variance and energy with two sequence norms, and a uniform spectral-weight lower bound yielding the factor `1/8`. A convergence threshold alone gives no such numerical coercivity. At `sigma=1/2` the displayed series diverges, so it cannot itself be the finite Hilbert norm used in the Pólya identity. |
| Winding face / dressing-winding | `ClassicalRH/Confluence/WindingFace.lean`: `roots_on_critical_circle (hq : 0 < q) (ha : a^2 <= 4*q)`; `root_count_dichotomy` gives an explicit two-root multiset and disk counts `0`/`2`; `root_reciprocal_swap` and `_norm`. `RiemannHypothesis/DressingWinding.lean` duplicates those algebraic results and also proves `summable_shifted`, `dressing_identity` for `1 < s.re`, `dressing_identity_hurwitzZeta`, periodicity, and `boundary_value`. | **Conditional local algebra** plus a **concrete telescoping identity**. The root-circle conclusion assumes the Ramanujan/Hasse inequality `a^2 <= 4q`; the file does not prove that input. The dressing identity is a shifted Dirichlet-series identity in the half-plane of absolute convergence. The local roots are Ihara-factor roots, not zeta zeros. | A usable bridge would have to express `polyaWeightedEnergy f - polyaVarianceCorrection f/8` for arbitrary `f` as a convergent nonnegative sum/integral of these local root-count contributions, prove every required local bound, and justify the passage from `Re(s)>1` to the window explicit-formula domain. No such map or continuation theorem is present. The telescoping identity can instead feed the separate transport construction only after its boundary/domain analysis is supplied. |
| Eichler metric | `ClassicalRH/Confluence/EichlerMetric.lean`: `exists_symm_conjugate_of_eichler`; `quasi_hermitian_real_spectrum (B) (d) (hd) (hEichler)` gives a Hermitian conjugate with the same charpoly; concrete `B167R_eichler_relation`, `eichlerWeightsR_pos`, and `B167R_real_spectrum`. | **Conditional structural theorem** with a **concrete finite level-167 instance**. Positive diagonal weights and the Eichler relation force a real spectrum. Reality is weaker than positivity or a spectral gap. The concrete result covers one 15-dimensional Brandt matrix. | One needs a representation of the Pólya gap form as a limit or direct integral of Eichler-symmetrized operators, a proved nonnegative eigenvalue floor for those operators, and convergence/density strong enough to preserve quadratic forms for every window. A real spectrum alone supplies none of these. Level 167 cannot control all scales or all windows. |
| Oscillator / transport symmetry kernel | `RiemannHypothesis/Oscillator.lean`: `creA_annA` identifies `A^dagger A f = -f'' + f/4`; `annA_adjoint`, `creA_adjoint`; `casimir_nonneg` proves `0 <= integral ((-f''+f/4)*f)` under twice differentiable, derivative-continuity, and compact-support hypotheses. `RiemannHypothesis/TransportSymmetryKernel.lean`: `symmetrized_combination_eq_total_deriv` is a pointwise `HasDerivAt` product-rule identity for `u*f*g`. | **Concrete analytic factorization** plus a **tautological pointwise product rule**. The oscillator theorem gives a manifest local square on compactly supported smooth functions. The transport lemma supplies only formal symmetry before integration; it proves neither boundary cancellation nor self-adjointness. | The precise missing theorem is an equality or comparison `polyaVarianceCorrection f <= 8*polyaWeightedEnergy f` obtained by intertwining the nonlocal Pólya jump form with the oscillator square, including all weights and boundary terms. `RHClose/PolyaCasimir.lean` only proves the pointwise kernel identity `2*Phi = -(1/2) A^dagger A thetaKernel`; the operator acts on `thetaKernel`, not on arbitrary `f`, and it does not identify the weighted jump form or its variance correction. For transport, one additionally needs the actual domain, vanishing boundary form, self-adjointness, and an exact identification of its quadratic form with the Pólya gap form. |
| Sigma-line positivity | `ClassicalRH/Confluence/SigmaLinePositivity.lean`: `F_pos`, `G_pos`; `E2_sigma_qexp`; MLDE identities `MLDE_F`, `MLDE_G`; `wronskian_curvature_positive : ResToImagAxis.Pos SerreDer_22_L10`; and `wronskian_curvature_form`, with coefficients `7200` and `640`. Here `ResToImagAxis.Pos H` means reality on `it` and strictly positive real part for every `t>0`. | **Concrete modular-form positivity** for one fixed Wronskian curvature. The final positivity theorem is a direct wrapper over the vendored SpherePacking result. It is pointwise positivity of a fixed modular function, not positivity of a quadratic form on arbitrary windows. The `sigma_1` in the q-expansion is the divisor sum, not `Re(s)`. | A bridge must construct, for every window `f`, a transform `T f` and prove an exact representation such as `polyaWeightedEnergy f - polyaVarianceCorrection f/8 = integral K(t)*|T f(t)|^2 dt` (or a discrete analogue), with `K` supplied by this positive curvature and with integrability and zero remainder. No such transform or identity exists in these modules. |

## Stale or overstated inventory descriptions

1. Calling `WindingFace.root_count_dichotomy` an “argument-principle” or
   “winding” engine is too strong. Its own header says that no contour integral,
   winding number, or argument principle is formalized. It is an algebraic
   multiset root count conditional on `a^2 <= 4q`.

2. `DressingWinding` is not a new bridge between dressing and winding. It is a
   standalone Mathlib-only collection containing the Dirichlet-series shift
   identity and a duplicate of the local quadratic-root algebra. No theorem
   connects the two sections.

3. Eichler real spectrum is no longer simply “underused.” It is consumed by
   `ClassicalRH/Confluence/TowerSystem.lean` (`BrandtSystem.forced_real_spectrum`),
   `RHClose/SpectralDoor.lean`, and the confluence transport discussion. Those
   consumers also record the actual missing input: convergence/identification
   of an operator tower, not reality of a single finite spectrum.

4. Listing `Oscillator.casimir_nonneg` and
   `TransportSymmetryKernel.symmetrized_combination_eq_total_deriv` as a
   positivity/exactness pair can suggest that they concern one quadratic form.
   They use different operators and variables, and no theorem composes them.

5. `SigmaLinePositivity.lean`'s visibility audit is stale against the current
   vendored source. `SpherePacking/ModularForms/FG/Positivity.lean` now marks
   both `negDE2_pos` and `SerreDer_22_L10_form` public. Therefore the local
   `wronskian_curvature_form` is now a duplicate of an importable upstream
   theorem, while `wronskian_curvature_positive` is already a direct alias of
   `SerreDer_22_L10_pos`.

6. The Eta inventory's “zero consumers” remains accurate at code level. The
   only hit outside its own source is prose in `DressingIdentity.lean`, which
   explicitly says the actual eigenfunction-to-p-series connection is absent.

## Strongest reuse candidates for guarded declaration checks

All seven audited module paths currently have cached `.olean` and `.ilean`
files under `.lake/build/lib/lean`; this records availability, not a fresh
artifact/source consistency check.

1. `RiemannHypothesis.Oscillator.casimir_nonneg`, source
   `RiemannHypothesis/Oscillator.lean`:

   ```lean
   lemma casimir_nonneg (f : ℝ → ℝ)
       (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
       (hfd2 : Continuous (deriv (deriv f))) (hfc : HasCompactSupport f) :
       0 ≤ ∫ w : ℝ, (-(deriv (deriv f)) w + (1 / 4) * f w) * f w
   ```

   This is the closest existing manifest-square theorem, although the missing
   comparison to the Pólya jump/variance form remains substantive.

2. `ClassicalRH.Confluence.EichlerMetric.quasi_hermitian_real_spectrum`,
   source `ClassicalRH/Confluence/EichlerMetric.lean`:

   ```lean
   theorem quasi_hermitian_real_spectrum
       (B : Matrix n n ℝ) (d : n → ℝ) (hd : ∀ i, 0 < d i)
       (hEichler : B * Matrix.diagonal d = Matrix.diagonal d * Bᵀ) :
       ∃ (C : Matrix n n ℝ) (hC : C.IsHermitian),
         B.charpoly = C.charpoly ∧
         B.charpoly.roots =
           Multiset.map (RCLike.ofReal ∘ hC.eigenvalues₀) Finset.univ.val
   ```

   This is the strongest generic finite spectral socket; it still lacks a
   nonnegative floor and a Pólya-form limit.

3. `ClassicalRH.Confluence.SigmaLinePositivity.wronskian_curvature_positive`,
   source `ClassicalRH/Confluence/SigmaLinePositivity.lean`:

   ```lean
   theorem wronskian_curvature_positive :
       ResToImagAxis.Pos SerreDer_22_L₁₀
   ```

   It is a genuine all-`t>0` strict positivity theorem, but a guarded check
   should recognize that the wrapper is an alias of the current public
   SpherePacking theorem rather than new project-side mathematics.

The Eta and winding declarations are exact and reusable in their own domains,
but they are lower-priority Pólya-gap probes because their missing bridges are
larger than the facts they supply. Compared with the separately identified
`FiniteCertificate` lifting machinery, none of these five groups currently
contains a finite-to-all-window lower-bound theorem.

## Assessment

No declaration in these five inventory groups proves or nearly instantiates
the accepted Pólya gap. The oscillator factorization is the nearest analytic
shape, while Eichler and Sigma positivity could become inputs only after a new
spectral or integral representation of the exact gap form. The winding and Eta
facts correctly mark critical thresholds, but same-number or same-name
coincidences do not provide the missing uniform inequality.
