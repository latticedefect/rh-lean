# Weighted Pólya cutoff: mixed-remainder audit

Date: 2026-09-06

Scope: source-level, read-only mathematical/API audit. No Lean, Lake, MCP, build,
or external computation was run. The current `WeightedJumpIdentity.lean` and
`WeightedWeilIdentity.lean` were read as draft source; this note does not add a
compiler-status claim.

## Verdict

For a fixed compact smooth window `h`, the proposed limit

```text
zeroBilinear (Phi * chi_R) h -> 0
```

is mathematically valid and should be formalizable without RH, without a
ground-state equation `H Phi = 0`, and without uniform derivative estimates for
the expanding cutoffs. The cleanest route is a quantitative bound

```text
|zeroBilinear (Phi * chi_R) h|
  <= E_R * sum'_rho xiDivisor(rho) * ||mellinWindow h rho||,

E_R = integral_w |Phi(w)| * |1-chi_R(w)| * exp(|w|/2),
```

where `E_R -> 0`. This is stronger and simpler than applying dominated
convergence directly to the zero `tsum`.

There are two concrete missing public suppliers:

1. an unconditional absolute-summability theorem for the single Mellin factor
   of a compact window;
2. the polarization gateway identifying `PairGram.weilFormBilinear` with
   `zeroBilinear` on two windows.

Neither theorem is present under those meanings. Both are routine consequences
of proved APIs. Once they exist, the mixed remainder in the current compact
weighted identity can be sent to zero for the explicit taper family.

## Existing proved ingredients

- `RiemannHypothesis/ZeroSideForm.lean:89-96` defines `zeroBilinear`, `zeroForm`,
  and `IsNullOnZeros`.
- `RiemannHypothesis/ZeroSideForm.lean:217-226`,
  `zeroBilinear_eq_zero_of_null`, proves exact vanishing against any second
  function when the first Mellin root vanishes at every xi zero. It needs no
  summability hypothesis because every summand is exactly zero.
- `RiemannHypothesis/PolyaTransform.lean:703-716` proves
  `polyaTransform_holds` and `polya_isNullOnZeros` unconditionally.
- `RiemannHypothesis/PolyaKernelSchwartz.lean:920-929` proves the explicit
  two-sided super-exponential bound `polya_decay_two_sided`, and lines
  `1008-1045` begin the proved `polyaMellinIntegrable_holds` domination at every
  complex parameter. The helper `integrable_polya_majorant` at lines 982-1006
  is private.
- `RiemannHypothesis/GuinandWeil.lean:376-381`,
  `mellinWindow_decay_uniform`, gives for a fixed `IsWindow x h` one constant
  `C_h` valid for every real part in `[0,1]` and decay
  `||Mh(sigma+i*t)|| <= C_h/(1+t^2)`.
- `RiemannHypothesis/Hadamard.lean:392-397`,
  `xiZeros_summable_divisor_inv_sq`, proves
  `Summable (fun rho => xiDivisor rho / ||rho||^2)` with multiplicities.
- `RiemannHypothesis/Assembly.lean:1623-1668`,
  `zeroSum_summable_complex`, contains almost the exact comparison needed. Its
  lines 1631-1659 combine uniform Mellin decay on `[0,1]` with
  `||rho||^2 <= 1 + rho.im^2`; lines 1660-1668 compare to
  `xiZeros_summable_divisor_inv_sq`. That proof is written for
  `zeroTransform g = mellinWindow (autocorr g)`, but the same proof with an
  arbitrary window `h` establishes the single-Mellin statement below.
- `RiemannHypothesis/KnifeConstruction.lean:1025-1034` exports
  `xiZero_shift_sq_lt_quarter`, which gives the strip bound. The more directly
  reusable `xiZero_re_mem_Icc` and
  `xiZero_inv_one_add_im_sq_le_inv_norm_sq` in
  `RiemannHypothesis/KnifeT7Tail.lean:104-140` are private. Repeating their
  elementary comparison locally is possible, but exporting one common strip
  comparison would remove repeated proof code.
- `RiemannHypothesis/TaperWindow.lean:57-72,88-135` gives the explicit
  fixed-transition-width family `taper L`: smooth, even, equal to one on
  `|w| <= L/2-taperδ`, zero beyond `L/2`, and valued in `[0,1]`.
  Taking `L_N = 2*N + 2*taperδ` makes the flat core exactly `|w| <= N`.
  No theorem currently packages its pointwise convergence to one, but it is an
  immediate use of `taper_eq_one`.
- If a direct interchange of limit and zero sum is preferred, vendored Mathlib
  provides `tendsto_tsum_of_dominated_convergence` in
  `.lake/packages/mathlib/Mathlib/Analysis/Normed/Group/Tannery.lean:40-45`.
  For the per-zero Mellin integral, DCT is
  `MeasureTheory.tendsto_integral_of_dominated_convergence` in
  `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean:58-62`.
  The quantitative route below does not need the first theorem and needs DCT
  only once for a scalar weighted tail (or an equivalent integrable-tail
  argument).

The requested corpus search was performed under the mathematical terms
`compactly supported approximation`, `Schwartz cutoff`, `approximate identity`,
`Mellin continuity`, `Mellin convergence`, `dominated Mellin`, `zero sum
continuity`, `ground-state transform`, `Doob transform`, `Dirichlet form`, and
`weighted jump`, across `SpherePacking/`, vendored Mathlib, `ClassicalRH/`,
`PrimeNumberTheoremAnd/`, `RiemannHypothesis/`, and `RHClose/`. The closest
Sphere Packing reductions are
`SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean` and
`SpherePacking/ForMathlib/RadialSchwartz/OneSided.lean`; they construct a fixed
one-sided smooth cutoff/Schwartz bridge, not an expanding two-sided Mellin
cutoff or a zero-sum continuity theorem. The project-local `TaperWindow.lean`
is the better carrier here.

## Quantitative proof

Let `chi_N(w) = taper (2*N + 2*taperδ) w` and
`phi_N(w) = Phi(w) chi_N(w)`. Then `0 <= chi_N <= 1`, `chi_N` is smooth and
even, and for each fixed `w`, `chi_N(w)=1` for every natural `N >= |w|`.

For a xi zero `rho`, its real part lies in `(0,1)`. Hence

```text
||mellinWindow (Phi*(1-chi_N)) rho||
 <= integral |Phi(w)| |1-chi_N(w)| exp((rho.re-1/2)w) dw
 <= E_N.
```

The second inequality uses
`exp((rho.re-1/2)w) <= exp(|w|/2)`. The envelope
`|Phi(w)| exp(|w|/2)` is integrable. This follows directly from
`polya_decay_two_sided`, or from `polyaMellinIntegrable_holds` at the two real
parameters `0` and `1` after splitting at zero. Since `|1-chi_N| <= 1` and it
converges pointwise to zero, scalar DCT gives `E_N -> 0`.

For fixed `h : IsWindow x h`, adapt `Assembly.zeroSum_summable_complex` to prove

```text
Summable (fun rho : XiZeros =>
  (xiDivisor rho.val : Real) * ||mellinWindow h rho.val||).
```

Indeed, `mellinWindow_decay_uniform` gives the `1/(1+rho.im^2)` bound, and the
critical-strip comparison turns it into a constant times
`xiDivisor rho/||rho||^2`, which is summable by Hadamard.

Mellin additivity, `polya_isNullOnZeros`, and integrability give

```text
mellinWindow phi_N rho = -mellinWindow (Phi*(1-chi_N)) rho.
```

Thus, termwise,

```text
|xiDivisor rho * Re(M(phi_N,rho) M(h,rho))|
 <= E_N * xiDivisor rho * ||M(h,rho)||.
```

Summing absolute values yields the displayed quantitative bound and hence the
limit. This also proves actual summability of each mixed series, so the result
does not rely on Lean's default value for a nonsummable `tsum`.

This argument is unconditional. It uses only the classical critical strip for
nontrivial zeros and the proved divisor-weighted zero-count estimate. It does
not use Weil positivity, Pair-Gram Cauchy--Schwarz, or RH.

## Gateway to the draft weighted identity

The source-level signs and factors in the current drafts are consistent.

- `RHClose/WeightedJumpIdentity.lean:56-60` has the correct scalar identity.
  Lines 78-124 correctly give
  `2*(crossCorr phi (phi*f^2)-autocorr(phi*f)) = weightedJump`, so subtracting
  the bilinear term leaves one half of the weighted jump before the outer
  factor two.
- `RHClose/WeightedWeilIdentity.lean:30-42` therefore has coefficient one in
  both `weightedLevyTerm` and `weightedPrimeEnergy`.
- In `RHClose/WeightedWeilIdentity.lean:117-141`, subtracting the compact
  bilinear identity from the quadratic one cancels the common diagonal mass
  and gives, with the correct signs,

  ```text
  W(phi*f) = weightedLevyEnergy + weightedPrimeEnergy
             + 2 M(phi*f)^2 - 2 M(phi) M(phi*f^2)
             + PairGram.weilFormBilinear phi (phi*f^2).
  ```

No `H Phi=0` assertion enters this algebra, and the prime diagonal mass is
never separated before cancellation.

The remaining formal mismatch is that the draft remainder is
`PairGram.weilFormBilinear`, while the cutoff estimate concerns
`zeroBilinear`. There is no existing theorem equating these two bilinear forms.
The missing gateway should be:

```text
theorem weilFormBilinear_eq_zeroBilinear
    {x : Real} (hx : 1 < x) {g1 g2 : Real -> Real}
    (hg1 : IsWindow x g1) (hg2 : IsWindow x g2) :
    PairGram.weilFormBilinear x g1 g2 = zeroBilinear g1 g2
```

It follows by polarizing `zeroForm_eq_weilForm` at `g1`, `g2`, and `g1+g2`.
The only nontrivial side condition is absolute summability of the cross terms;
it can be obtained from `Assembly.zeroSum_summable` for those three windows,
using `zeroTransform_sq`, or from the new single-Mellin summability lemma.

For the intended specialization, take a fixed compact smooth even `f`. For all
large `N`, the taper is exactly one on the support of `f`, so

```text
phi_N * f = Phi * f,
phi_N * f^2 = Phi * f^2 =: h.
```

The second slot is therefore genuinely fixed, not merely convergent. After the
gateway theorem, the mixed remainder tends to zero by the quantitative estimate
above. Rearranging the exact compact identity then proves convergence of the
already-cancelled sum

```text
weightedLevyEnergy phi_N f + weightedPrimeEnergy x_N phi_N f.
```

This is a useful way to define the renormalized total weighted energy. It avoids
ever taking a limit of the divergent raw prime diagonal mass. Identifying that
limit with two separately written infinite positive jump integrals still needs
additional monotone/dominated-convergence work; the mixed-remainder theorem
alone does not prove that identification or the later `1/8` Poincare bound.

## Recommended next theorem

First add the small polarization gateway above. Then the best bounded analytic
target is a single theorem specialized to the explicit taper:

```text
theorem zeroBilinear_polya_taper_tendsto_zero
    {x : Real} (hx : 1 < x) {h : Real -> Real} (hh : IsWindow x h) :
    Tendsto (fun N : Nat =>
      zeroBilinear
        (fun w => Phi w * taper (2*(N:Real) + 2*taperδ) w) h)
      atTop (nhds 0)
```

Its reusable internal lemmas should expose (a) single-Mellin absolute
summability for a window, and (b) the quantitative bound by `E_N`. This is the
most concrete next bridge from the proved Pólya nullity to the compact weighted
identity. It closes one genuine analytic remainder while making no positivity,
operator, or RH assumption.
