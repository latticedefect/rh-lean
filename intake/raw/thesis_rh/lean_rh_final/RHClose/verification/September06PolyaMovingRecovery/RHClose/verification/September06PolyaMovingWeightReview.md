# Independent review: moving Pólya prime weights

## Verdict

The compact moving-weight argument is mathematically sound with the stated
order of quantifiers: choose one compact cutoff first, and only then let the
base point `w` tend to infinity.  It gives finite prime-rate lower
approximations approaching `1/8`; it does **not** give an energy lower bound or
justify a full-rate `tsum`.

For

```text
H_w(x) = x^(-1/2) F(w-log x),
S_w(F) = exp(-w/2) sum Lambda(n)/sqrt(n) F(w-log n),
```

the derivative and sign are correct:

```text
H'_w(x) = -x^(-3/2) (F(w-log x)/2 + F'(w-log x)).
```

With zero endpoint values, Abel summation gives

```text
sum Lambda(n)H_w(n) - integral H_w
  = - integral H'_w(x) (psi(x)-x) dx.
```

After multiplying by `exp(-w/2)` and substituting `v=w-log x`, this becomes

```text
integral exp(-v/2) (F(v)/2+F'(v))
  * (psi(exp(w-v))-exp(w-v))/exp(w-v) dv.
```

Thus the displayed sign and scaling in the driver note are correct.  On
`v ∈ [-R,R]`, `w ≥ R+log A` implies `exp(w-v) ≥ A`, and
`log(exp(w-v)) = w-v ≥ w-R`; the stated `C/(w-R)^2` bound follows when
`w>R`.  The absolute-value integral is finite for compact `C¹` data.

## Module audit

`PolyaPrimeEscape.lean` correctly proves only fixed-index and fixed-finset
escape.  Its rates are nonnegative, including the harmless `n=0,1` terms
where von Mangoldt is zero.  These theorems cannot be applied to a finset
whose upper endpoint grows with `w`; doing so would reverse the necessary
quantifier order.

`PolyaPrimeBlocks.lean` has the correct normalization and limit
`(psi(b exp w)-psi(a exp w))/exp w → b-a` for fixed `0<a<b`.  Its eventual
lower bound is a prime-mass statement only.  It supplies neither the Pólya
weight nor uniform control inside a growing block.  The exact psi-difference
lemma uses `(floor(a exp w), floor(b exp w)]`, matching Mathlib's `Ioc`
convention.  For downstream use, retain the positive endpoint hypotheses;
they ensure the scaled arguments tend to infinity.

`PolyaPrimeAbel.lean` has the correct discrepancy sign and `(a,b]` endpoint
convention.  Its hypotheses `f a=f b=0` are essential.  A cutoff merely
supported in the closed interval is enough only after proving those endpoint
values explicitly (or choosing a slightly larger interval); “supported
strictly inside” is a sufficient paper shorthand.  When instantiated with
`a=exp(w-R)`, `b=exp(w+R)`, one must prove `0<a≤b`, differentiability on the
whole interval, the logarithmic chain-rule formula, and the endpoint
vanishing before invoking this lemma.

## Exact remaining Lean suppliers

1. A compact-data structure or hypotheses packaging `R>0`, `ContDiff ℝ 1 F`,
   support in `[-R,R]`, and explicit `F (-R)=F R=0`.
2. The definition of `H_w` on positive reals and proofs of its derivative,
   endpoint values, and interval integrability on
   `[exp(w-R), exp(w+R)]`.
3. An instantiation of `primeAbelDiscrepancy_eq` identifying its finite sum
   exactly with `S_w(F)` after multiplication by `exp(-w/2)`.
4. The substitution `v=w-log x` for both the continuum main term and the
   discrepancy integral, including orientation and the `Ioc`/endpoint-null
   conversion.
5. Extraction from `psi_sub_id_isBigO` of constants `C≥0` and `A>1` with the
   pointwise absolute estimate for every `x≥A`.
6. The uniform integral inequality yielding
   `C/(w-R)^2 * ∫ exp(-v/2)|F/2+F'|`, followed by its convergence to zero.
7. A theorem `S_w(F) → poleMoment F`, and then the two-sided normalized rate
   limit `poleMoment F / 2`; the forward translate must be proved identically
   zero eventually from `w>R` and `n≥1`.
8. For `F=cutoffPhi k`, explicit smoothness, nonnegativity, endpoint/support
   radius, and `cutoffPhi k ≤ Phi`.  Existing suppliers include
   `cutoffPhi_isWindow`, `cutoffPhi_nonneg`, `taper_le_one`, and
   `poleMoment_cutoffPhi_tendsto`.
9. Epsilon bookkeeping with the order
   `∀ ε>0, ∃ k, ∃ W, ∀ w≥W, ∃ N(w), ... ≥ 1/8-ε`.
   Here `N(w)` must cover all indices allowed by the compact support, e.g. a
   floor/ceiling near `exp(w+R)`; it cannot be fixed before `w`.
10. A comparison from the cutoff-weighted **finite rate** to the corresponding
    finite actual-Phi rate using von Mangoldt nonnegativity and
    `0≤cutoffPhi≤Phi`.

No full-rate summability is needed for that finite conclusion.  If a later
theorem introduces a full `tsum`, summability must be proved separately.
Finally, none of these rate statements bounds
`(f(w)-f(w+log n))²` below: destination values, the central region, and the
archimedean term still require an operator/path comparison before any global
Poincaré inequality can follow.

## Later verification in this swing

`PolyaPrimeAbelBound.exists_uniform_primeAbelDiscrepancy_bound` now passes
selected checking and the combined standard-axiom audit. It discharges the
PNT hypothesis, covering supplier 5 above and the generic weighted derivative
bound underlying supplier 6. The specific moving-weight substitution, its
change of variables, and convergence still need formal proofs. The verdict
above concerns the written mathematical argument, not an accepted Lean proof
of the moving-weight conclusion. Consult the prime-tail acceptance manifest
for the final MCP status.
