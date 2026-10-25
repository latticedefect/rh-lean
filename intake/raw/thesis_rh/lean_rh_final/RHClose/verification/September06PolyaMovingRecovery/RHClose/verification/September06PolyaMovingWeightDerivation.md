# Moving weighted prime sums: driver derivation

This is a paper derivation and a formalization target, not an accepted Lean
theorem. The current explicit PNT wrapper has passed selected checking and
guarded MCP: both the weak PNT and the quantitative estimate
`psi(x)-x = O(x/log(x)^2)` use only the standard three axioms. The earlier
uncertainty about imported `sorry` reachability has therefore been resolved
for these exact statements. This does not require porting the older StrongPNT
repository.

## The compact moving-weight estimate

Let F be a real C1 function supported strictly inside [-R,R], with R>0. Put

```
S_w(F) = exp(-w/2) sum_{n>=1} Lambda(n)/sqrt(n) F(w-log n)
M(F)   = integral exp(-v/2) F(v) dv.
```

For each w, the displayed sum is finite. Define
`H_w(x)=x^(-1/2) F(w-log x)` for x>0. Its support lies inside
`[exp(w-R),exp(w+R)]`, and

```
H'_w(x) = -x^(-3/2) [F(w-log x)/2 + F'(w-log x)].
```

Abel summation with the vanishing boundary terms, followed by `v=w-log x`,
formally gives the exact discrepancy

```
S_w(F)-M(F)
  = integral_{-R}^R exp(-v/2) [F(v)/2+F'(v)]
      * [psi(exp(w-v))-exp(w-v)]/exp(w-v) dv.
```

If the quantitative PNT supplies `|psi(x)-x| <= C*x/(log x)^2` for x>=A>1,
then for w>=R+log A the resulting bound is

```
|S_w(F)-M(F)|
  <= C/(w-R)^2 * integral_{-R}^R exp(-v/2) |F(v)/2+F'(v)| dv.
```

The constant depends on F and R, but not w. Thus a compact moving-weight
limit should follow from the already verified quantitative PNT. The finite Abel identity and its uniform weighted derivative bound are now
accepted in Lean. The moving-weight extension, endpoint handling, derivative,
change of variables, and resulting limit still need formal proofs; the
displayed derivation is not a substitute for them.

The current finite Abel interface asks for global `ContDiff ℝ 1` of its test
function. The displayed formula for H_w is initially defined only for x>0.
Before applying that interface, construct and prove a C1 extension (it may be
zero near and below zero because the support stays away from zero), or prove
a version of the Abel interface with only the required local differentiability
and integrability hypotheses. This domain step must not be assumed silently.

For w>R the forward term F(w+log n) vanishes for all n>=1. Consequently the
corresponding two-sided normalized rate has the candidate limit `M(F)/2`,
since `4*cosh(w/2)=2*exp(w/2)*(1+exp(-w))`.

## Why compact lower approximations may suffice first

The accepted Pólya cutoffs are nonnegative, lie below Phi, and have pole
moments tending to 1/4. After a suitable support-radius choice, they supply
the smooth compact functions F above. Proving the compact moving-weight
estimate would therefore give lower approximations with limiting normalized
rates as close to 1/8 as desired.

One can first formulate the conclusion entirely with finite sums:
for every epsilon>0, eventually in w there is a cutoff N(w) such that the
finite normalized prime rate is at least `1/8-epsilon`. This avoids assuming
pointwise summability of the full rate or exchanging the cutoff and w limits.
The finite cutoff must move with w; it cannot be fixed beforehand. This
statement itself remains a target, not a theorem of the present note.

If the full rate is subsequently used as a real tsum, its summability must be
proved explicitly; otherwise Lean's default value of a divergent tsum would
invalidate a naive domination argument.

## The remaining spectral issue

Even that moving-tail lower estimate is weaker than the desired global
Poincare inequality. It controls an exit rate, whereas the energy contains
`(f(w)-f(w+log n))^2`. Values at the destination cannot simply be discarded.
A path or operator comparison must also control destination values, the
central region, the archimedean contribution, and the exact constant.

The numerical prime and continuum rates approach 1/8 from below on the
sampled range. This is consistent with a limiting threshold and gives no
pointwise lower bound of 1/8 at finite w. The continuum benchmark is only one
part of the weighted energy, so this observation does not refute the global
gap either.

## Existing formal tools located

- `Mathlib/NumberTheory/AbelSummation.lean:129`:
  `sum_mul_eq_sub_sub_integral_mul` supplies the finite Abel identity on
  floor-indexed Ioc intervals.
- `Mathlib/NumberTheory/Chebyshev.lean:260`:
  `psi_le_const_mul_self` gives a global linear upper bound for nonnegative x.
- `RHClose/PolyaPrimeNumberTheorem.lean`: the exact audited weak and
  quantitative PNT inputs.
- `RHClose/PolyaCutoffMoments.lean`: the actual cutoff pole moments tend to
  the proved value 1/4.

The prime-block, Abel identity, and uniform Abel-bound modules are accepted.
The six-module, 26-declaration audit and all 18 guarded MCP requests passed.
See `September06PolyaPrimeTail.accepted-manifest.json` for exact source and
receipt hashes. This does not change the paper-only status of the specific
moving-weight derivation in this note.
