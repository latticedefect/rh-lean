# Inventory-first SpherePacking reuse audit (2026-09-06)

## Scope and target

This is a source-only audit.  I first used `CORPUS_MAP.md`,
`../../14_number_theory/rh_proof/LIBRARY_INVENTORY.md`, and the generated
`RHClose/index/SPHEREPACKING-{INDEX,INEQUALITIES}.tsv` to select the clusters,
then read the declarations themselves.  No Lean process or MCP call was run.

The accepted target is exact:

* `RHClose/PolyaWeightedIdentity.lean:36-43` defines
  `polyaWeightedEnergy f` and `polyaVarianceCorrection f`;
* `:53-60`, `weilForm_eq_polyaWeightedEnergy_sub_correction`, proves
  `W(Phi*f) = D(f) - (1/8)V(f)`;
* `:72-77`, `weilForm_polya_mul_nonneg_iff_gap`, identifies the missing
  inequality as `(1/8)V(f) <= D(f)`;
* `:102-108`, `PolyaGap` and `polyaGap_iff_rh`, show that the all-window
  version is equivalent to RH.

Thus a reusable corpus theorem must supply a coercive lower bound with the
exact `1/8` correction.  A theorem giving only `D >= 0`, or extracting
vanishing after equality, does not fill the gap.

## 1. FG ratio, Wronskian, and anti-Serre sign propagation

### Actual reusable machinery

`SpherePacking/ModularForms/Derivative.lean:634-650` has

```lean
antiDerPos {F : ℍ → ℂ} (hFderiv : MDiff F)
  (hFepos : ResToImagAxis.EventuallyPos F)
  (hDF : ResToImagAxis.Pos (D F)) : ResToImagAxis.Pos F
```

and `:704-706` exports

```lean
antiSerreDerPos {F : ℍ → ℂ} {k : ℤ} (hFderiv : MDiff F)
  (hSDF : ResToImagAxis.Pos (serre_D k F))
  (hF : ResToImagAxis.EventuallyPos F) : ResToImagAxis.Pos F
```

These are genuine global sign-propagation principles.  They do not assume the
desired positivity of `F`, but they do require holomorphy, eventual positivity,
real values on the imaginary axis (bundled into `EventuallyPos`), and a
positive ordinary or Serre derivative.

The ratio result itself is fixed-instance machinery:

* `SpherePacking/ModularForms/FG/Inequalities.lean:104-105`,
  `FmodG_antitone : AntitoneOn FmodGReal (Set.Ioi 0)`;
* `:539-540`, `FmodG_rightLimitAt_zero`, giving the boundary value
  `18*pi^(-2)`.

The antitonicity proof uses the particular Wronskian `L₁₀`, positivity of
the fixed modular forms `F,G`, and their modular transformation/asymptotic
formulas.  It is not parameterized by a quadratic form or a test window.

### Applicability to the Pólya gap

There is no existing holomorphic or modular family whose imaginary-axis value
is `polyaWeightedEnergy f - (1/8)*polyaVarianceCorrection f` for an arbitrary
window `f`.  There is also no proved positive Serre derivative for such a
family.  Applying `antiSerreDerPos` would therefore move the missing supplier
to an equally strong, presently absent derivative identity; `FmodG_antitone`
cannot be instantiated at all because it has no arguments.  This cluster is a
valid proof template only after an independently constructed transform, which
this audit does not invent.

## 2. Cohn--Elkies LP positivity and equality extraction

### Actual general declarations

`SpherePacking/CohnElkies/LPBound.lean:586-602`, `LinearProgrammingBound`, is
dimension-generic, but its inputs are a nonzero complex Schwartz function on
`EuclideanSpace ℝ (Fin d)`, reality of it and its Fourier transform, the sign
condition `Re f(x) <= 0` beyond separation one, and Fourier nonnegativity.  Its
conclusion is an upper bound on `SpherePackingConstant d`; it is not an
inequality for an arbitrary one-dimensional window.

Two genuinely general equality atoms occur in the same cluster:

* `SpherePacking/CohnElkies/Prereqs.lean:111-112`,
  `Continuous.integral_zero_iff_zero_of_nonneg`, says a continuous integrable
  pointwise nonnegative real function has zero integral exactly when it is the
  zero function (under the file's invariant regular measure hypotheses).
* `SpherePacking/CohnElkies/EqualityCaseVanishing.lean:26-28`,
  `SpherePacking.CohnElkies.term_eq_zero_of_tsum_eq_zero_of_nonpos`, says a
  summable nonpositive series with zero sum vanishes termwise.

The packing-specific equality conclusions retain all packing hypotheses.
For example `EqualityCaseVanishing.lean:222-234`,
`tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero`, assumes the
Cohn--Elkies sign conditions, a periodic packing/fundamental domain, and exact
tightness before killing every nonzero Fourier slack.  Likewise
`tight_forces_of_sub_re_eq_zero` at `:648-661` additionally assumes nonempty
centers and concludes vanishing only on packing-center differences.

### Applicability to the Pólya gap

The accepted Pólya identity already has a sum/integral of nonnegative jump
terms, so the two general equality atoms could later characterize zero-energy
cases.  They cannot produce a positive spectral-gap constant.  The LP theorem
would require a new map from every compact even window to a finite-dimensional
Schwartz packing certificate satisfying both Fourier sign conditions.  No such
map appears in the inventories or sources, and using one here would be an
unproved transform rather than reuse.

## 3. Dimension-24 Gegenbauer PSD and the dual lower bound

### Actual certificate chain

`SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/Kernel.lean:40-43`
defines `IsPSDKernel24 K` as nonnegativity of the unweighted double sum over
every finite set of unit vectors in `ℝ²⁴`.  `:57-75` proves closure under a
two-term nonnegative linear combination.

The PSD proof is concrete and fixed to the 24-dimensional unit sphere:

* `.../Gegenbauer24/ZonalKernelPSD.lean:439-463` defines the harmonic feature
  Gram kernel and proves
  `sum_sum_harmKernel24_eq_inner_sum_Φ` followed by
  `sum_sum_harmKernel24_nonneg`;
* `.../Gegenbauer24/KernelPSD.lean:29-66`, `zonalKernel24_psd`, transfers that
  Gram positivity to each normalized Gegenbauer kernel;
* `.../Gegenbauer24/DualCertificate.lean:101-143`,
  `isDelsarteDual24_of_gegenbauerExpansion`, turns a *finite* Gegenbauer
  expansion with nonnegative coefficients into `IsDelsarteDual24 ... (a 0)`.

This last result is a genuine lower-bound principle: by
`.../LP/Delsarte.lean:46-50`, its conclusion is

```text
a0 * card(C)^2 <= sum_{u,v in C} f(<u,v>).
```

It works because the degree-zero kernel is constant and every higher harmonic
mode is PSD.

### Applicability to the Pólya gap

This is the closest structural analogy, but the existing declaration cannot
be applied to `D >= V/8`.  Its domain is an unweighted finite subset of the
unit sphere in exactly 24 dimensions; the Pólya form is a continuous weighted
Dirichlet form plus an infinite prime/archimedean jump series on `ℝ`.  Its
right side is a centered quadratic moment, not `card(C)^2`.  A usable transfer
would have to prove, independently, that the kernel of
`D - (1/8)V` has a nonnegative feature/orthogonal expansion for every window.
No such expansion or feature map is present in this cluster.

## 4. Boundary sharpness

`SpherePacking/Dim24/Uniqueness/BS81/LP/Delsarte.lean:176-184`,
`sharp_bound_forces_inner_in_rootSet`, assumes a spherical code, `a0 > 0`, a
nonpositive polynomial on `[-1,s]`, an `IsDelsarteDual24` certificate, and the
exact sharp cardinality equality.  It then forces each off-diagonal inner
product to be a root.  The fixed Leech certificate is assembled from
`f24_eval_nonpos_of_mem_Icc` (`.../LP/F24.lean:59-83`) and the nonnegative
Gegenbauer coefficients (`.../LP/Thm13Certificate.lean:57-67`).

This is an equality-after-two-sided-bounds theorem.  It supplies neither the
Pólya lower bound nor a stability estimate away from equality.  It becomes
relevant only after an actual Pólya gap certificate exists.

## Ranked reuse verdict

1. **Gegenbauer/Gram certificate pattern -- strongest structural candidate,
   no direct theorem application.**  The useful idea is to represent the
   *gap form itself* as a norm square or a nonnegative sum of PSD modes.  The
   present API proves this only for finite unit-sphere configurations in
   `ℝ²⁴`.  The missing supplier is an explicit feature or orthogonal-mode
   decomposition of `polyaWeightedEnergy - (1/8)*polyaVarianceCorrection`.
2. **`antiSerreDerPos` -- reusable sign propagation conditional on a new
   transform.**  It could turn a proved positive derivative and boundary sign
   into a global sign, but there is no existing modular family encoding the
   arbitrary-window Pólya gap.
3. **Cohn--Elkies equality atoms -- useful only for rigidity after closure.**
   They can turn a zero nonnegative integral/series into pointwise or termwise
   vanishing.  They give no quantitative `1/8` lower bound.

No audited cluster contains a Poincaré/spectral-gap theorem, a weighted
variance inequality, or a limiting certificate already typed against the
accepted Pólya energy.  The inventory therefore does not close `PolyaGap`; it
does isolate the exact missing mathematical object: a positive certificate
for the centered gap kernel, rather than another positivity proof for `D`.

## Exact cached declarations suitable for root guarded MCP

All corresponding `.olean` files are present in the standard cache.

1. `SpherePacking/ModularForms/Derivative.lean:704` --
   `antiSerreDerPos` (check the three conditional hypotheses and standard
   axiom provenance).
2. `SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/DualCertificate.lean:101`
   -- fully qualified
   `SpherePacking.Dim24.Uniqueness.BS81.LP.isDelsarteDual24_of_gegenbauerExpansion`
   (check that its lower bound is finite, unweighted, and dimension 24).
3. `SpherePacking/CohnElkies/EqualityCaseVanishing.lean:26` --
   `SpherePacking.CohnElkies.term_eq_zero_of_tsum_eq_zero_of_nonpos`
   (check the genuinely generic equality-extraction atom).

