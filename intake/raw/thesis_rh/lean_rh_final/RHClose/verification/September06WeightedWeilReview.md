# Independent review of `WeightedWeilIdentity.lean`

Date: 2026-09-06

Reviewed draft SHA-256:
`37c7c9ce2237fcdcb8bec5119d11966cbf0e8ed3f6ffad4c5ba79aceda4f15ab`.
This was a read-only mathematical and API audit. No Lean, MCP, or build was run,
and the Lean source was not edited by this review.

## Result

No coefficient error or hidden positivity/RH assumption was found in the exact
finite-cutoff identity.

For `g = phi*f` and `h = phi*f^2`, the fixed-shift theorem from
`WeightedJumpIdentity` says

```text
(||g||^2-A_g(u)) - (integral phi*h-crossCorr(phi,h,u))
  = (1/2) weightedJump(phi,f,u).
```

This gives the factors used downstream:

- A Lévy quadratic or bilinear term has outer coefficient `2 exp(-b u)`, so
  its difference is `exp(-b u) weightedJump`. Thus `weightedLevyTerm` has the
  correct coefficient and `weightedLevyTerm_eq_sub` has the correct sign.
- A finite prime quadratic or bilinear term has coefficient
  `2 Lambda(n)/sqrt(n)`, so its difference is
  `Lambda(n)/sqrt(n) weightedJump`. Thus `weightedPrimeEnergy` and
  `combEnergy_mul_sub_bilinear_eq_weightedJump` have the correct coefficient.
- The diagonal mass terms cancel because
  `(phi*f)^2 = phi*(phi*f^2)` pointwise.
- Subtracting the polarized ground-state identity from the quadratic one gives

  ```text
  W_x(phi*f)
    = weightedLevyEnergy + weightedPrimeEnergy
      + 2 M(phi*f)^2 - 2 M(phi) M(phi*f^2)
      + B_x(phi,phi*f^2),
  ```

  exactly as stated in `weilForm_mul_eq_weighted_with_remainder`.

## Integrability and summability

`integrableOn_bilinear_levyIntegrand` correctly polarizes three already
integrable autocorrelation expressions. With `A_{g1+g2}=A_{g1}+2 crossCorr+A_{g2}`,

```text
(1/2) [2e(2C-A_{g1+g2}) - 2e(0-A_{g1}) - 2e(0-A_{g2})]
  = 2e(C-crossCorr).
```

The hypotheses `1 < x` and `IsWindow x` are precisely those required by the
existing `integrableOn_levyIntegrand`; no convergence is assumed in the new
lemma.

The products `phi*f` and `phi*f^2` are proved to be windows from the compact
support of `phi` and the stated smoothness/evenness of `f`. Existing
`summable_levyTerm` and `summable_levyTermBilinear` then imply summability of
their difference. `weightedLevyEnergy_eq_sub` uses `tsum_sub` only after both
series have been shown summable. There is no illicit subtraction of divergent
series.

The nonnegativity lemmas are separate from the exact identities. The exact
identity assumes no sign for `phi`, no spectral gap, no null-vector equation,
and no statement about zeros. Pointwise `phi >= 0` appears only in the three
nonnegativity results. `weightedLevyEnergy_nonneg` remains a formally valid
statement even without an attached summability hypothesis; the preceding
summability theorem supplies the meaningful finite value in compact-window
applications.

## Scope and value for the cutoff route

The theorem is genuinely stronger than scalar normalization algebra: it
extracts both positive weighted jump pieces from the actual project Weil form,
at every finite cutoff, while retaining the exact mixed remainder
`PairGram.weilFormBilinear x phi (phi*f^2)`. It therefore identifies the one
quantity that a Pólya cutoff argument must drive to zero instead of assuming
`H Phi=0`.

It does not itself pass to the Pólya kernel. The following remain open and are
not hidden in its hypotheses:

- `phi` is a compact `IsWindow x` at the same level as the finite prime cutoff;
  the noncompact `Phi` is not an instance.
- A cutoff family must control the mixed remainder, the weighted prime tail,
  and the limit of the weighted Lévy form jointly.
- If one writes `f=g/phi` near a cutoff boundary, global smooth extension of
  `f` is an additional requirement; it is not supplied here.
- Even after a limiting identity, the all-function weighted Poincaré estimate
  is a separate theorem.

The finite result is therefore a meaningful cutoff-route reduction, not an
all-scale closing estimate by itself.

## Public-symbol manifest at the reviewed hash

Twelve public declarations were present:

1. `weightedLevyTerm`
2. `weightedLevyEnergy`
3. `weightedPrimeEnergy`
4. `combEnergy_mul_sub_bilinear_eq_weightedJump`
5. `integrableOn_bilinear_levyIntegrand`
6. `weightedLevyTerm_eq_sub`
7. `summable_weightedLevyTerm`
8. `weightedLevyEnergy_eq_sub`
9. `weilForm_mul_eq_weighted_with_remainder`
10. `weightedJump_nonneg`
11. `weightedLevyEnergy_nonneg`
12. `weightedPrimeEnergy_nonneg`

All are in namespace `RHClose.WeightedWeilIdentity`. A compiler/axiom audit
must cover these twelve names against the final source hash; this review does
not substitute for that check.

