# A uniform total-output bound cannot supply both full window limits

12 September 2026. Independent paper proof checking the proposed use of the
current canonical-source/FLT output theorem. No Lean files were changed or
built. This is an obstruction to a conjunction of supplier hypotheses, not a
fault in the finite conditional Lean theorem and not a conclusion about RH.

## The exact proposed conjunction

Let X be the real vector space of smooth even compact windows and write

\[
 \|f\|_*^2=Q(f)=V(f)+D(f).
\]

Here V is the Pólya variance and D is the full prime-plus-archimedean positive
energy. This is a positive-definite quadratic form on X: V(f)=0 forces f to
be constant almost everywhere for the everywhere-positive probability
density; continuity and compact support then force f=0. The space has
arbitrarily large finite-dimensional subspaces, even with a fixed support
interval, by choosing independent smooth even bumps. Polarization therefore
provides finite Q-orthonormal families of every size. No RH is used here.

At each cutoff P suppose there are:

1. A complex Hilbert space H_P and a real-linear window map h_P:X -> H_P with
   ||h_P(f)||^2 <= C_0 Q(f), where C_0 is finite and independent of P.
2. A finite family a_(P,r) in H_P, fixed before f is chosen, satisfying
   sum_r ||a_(P,r)||^2 <= A, with A finite and independent of P.
3. Real canonical source coordinates y_(P,r)(f) satisfying the exact current
   coefficient identity
   <h_P(f),a_(P,r)>_C = y_(P,r)(f), and
   E_P(f)=sum_r |y_(P,r)(f)|^2.
4. The finite trial-weight inequality 0 <= N_P(f) <= 8 E_P(f).
5. The same-map limits E_P(f) -> D(f) and N_P(f) -> V(f) for every f in X.

The spaces, families, and linear embeddings may all vary with P. No nestedness
or cross-level orthogonality is assumed. These are the unit-scale quantities
in the current preferred output-bound construction. The same argument applies
on any infinite-dimensional linear dense core carrying all these hypotheses.

## Finite-dimensional proof of incompatibility

Choose Q-orthonormal windows f_1,...,f_m. Fix P and an output vector a=a_(P,r),
and put b_j=y_(P,r)(f_j), which is real by the pointwise coefficient identity.
Linearity, Cauchy--Schwarz, and the embedding bound give

\[
 \sum_{j=1}^m b_j^2
 =\operatorname{Re}\left\langle h_P\left(\sum_jb_jf_j\right),a\right\rangle
 \le\sqrt{C_0}\left(\sum_jb_j^2\right)^{1/2}\|a\|.
\]

If the sum is zero the next inequality is immediate; otherwise divide by
its square root and square. Thus

\[
 \sum_j|y_{P,r}(f_j)|^2\le C_0\|a_{P,r}\|^2.
 \tag{1}
\]

Summing (1) over the finite output family and using N_P <= 8 E_P proves

\[
 \sum_{j=1}^m\bigl[N_P(f_j)+E_P(f_j)\bigr]
 \le9\sum_{j=1}^m E_P(f_j)
 \le9C_0\sum_r\|a_{P,r}\|^2
 \le9C_0A.
 \tag{2}
\]

Hold m and its windows fixed, then let P tend to infinity. The two target
limits make the left side tend to sum_j Q(f_j)=m. Hence

\[
 \boxed{m\le9C_0A\quad\text{for every positive integer }m,}
 \tag{3}
\]

an impossibility. This proof does not exchange an infinite sum with a limit,
assume RH, or assume the literal prime-by-prime matching excluded by the
separate Casimir-mode test.

If arbitrary complex source coordinates replace the current real canonical
ones, applying the same real-linear argument to real and imaginary parts
gives 18 C_0 A in place of 9 C_0 A. The contradiction is unchanged.

## Where the actual sources impose these hypotheses

- `GOLDEN_LIFT_LEAN_BRICKS_2026-09-12.md`, dense-core section, defines
  Q=V+D and proposes the two limits with a uniform form bound.
- `FLT_PHYSICS_BESSEL_SUPPLIERS_2026-09-12.md`, section 1, proposes a fixed
  convolution kernel, its family-independent total-output bound A_g, and
  ||h(f)||^2 <= C_0 ||f||_*^2 to supply that bound.
- `RHClose/HeckeEnergyGram.lean`,
  `sum_sq_canonicalToothSource_eq_weighted_energy`, proves the exact finite
  energy/source identity once the arithmetic tower and metric are supplied.
- `RHClose/PressureBesselSupplier.lean`,
  `toothResolved_form_le_of_cutoffComplexOutputBoundCanonicalSource`, accepts
  the pointwise real-coordinate match and finite total-output bound. Its
  restricted-L2 integral versions have the same mathematical content.

Those finite Lean implications remain correct. They do not assert existence
of the all-window linear embeddings or both limiting identities. The
contradiction concerns attempting to satisfy all the proposed supplier
requirements at once. Merely replacing the generic square root by the
canonical Hecke square root does not remove it.

## A viable direction for the estimate, not a completed construction

The dense-core extension needs an operator-norm bound

\[
 \sum_r|y_{P,r}(f)|^2\le C\|f\|_*^2,
\]

not a uniformly bounded sum of squared norms of all analysis vectors. The
first condition permits arbitrarily many orthogonal modes. For example,
orthogonal projections onto the first P vectors of an infinite orthonormal
basis have operator norm 1 and converge strongly to the identity, while
their total squared output norm is P. They satisfy precisely the distinction
that (2) detects.

A varying approximate-identity convolution kernel with uniformly bounded L1
norm is therefore a possible analytic framework: the retained FLT operator
estimate can bound ||R_(g_P)||, while the total-output constants A_(g_P) are
allowed to grow. This statement is conditional on constructing eligible
kernels and proving their approximation properties in the actual automorphic
space; it is not an arithmetic realization of the window map.

The necessary change is to avoid imposing a fixed total-output bound on a
bounded linear representation intended to recover every window norm. Options
include an independently proved uniform frame/operator bound, growing
resolution with controlled cutoff errors, or another global pairing. A
fixed compact smoothing operator also needs a demonstrated mechanism for
recovering the lost modes; changing coefficient orientation alone is not such
a mechanism.

Keep the canonical finite source identity and exact integral normalization.
Reassess the global estimate before extending the fixed-kernel output route.
