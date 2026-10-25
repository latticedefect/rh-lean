# Testing the positive golden profile

12 September 2026. Tom Blackburn's thesis construction; derivation and
computational verification prepared with AI assistance.

**Result.** The existing positive-profile transform has an exact variance
decomposition. Its degree-and-photon contribution is a scalar variance in
the profile-induced graph measure. A separate, explicitly identified
cuspidal term carries the remaining energy structure. For the trial
profiles \(1+t v_P\), where \(v_P\) is a normalized joint golden eigenmode
and \(|t|<1\) is fixed, that correction vanishes relative to the variance
term as the level grows. These profiles therefore do not solve the
two-limit matching problem in that natural measure.

**Status.** The finite covariance identity, ground-state/profile identity,
linearity in the carrier, and exact variance-plus-remainder decomposition are
now formalized in production Lean in
[`RHClose/ProfileEdgeVariance.lean`](lean_rh_final/RHClose/ProfileEdgeVariance.lean).
The same module proves the abstract asymptotic implication
\(L_P=o(\sqrt P)\), \(\varepsilon_P=O(P^{-1/2})\Rightarrow
(1+2L_P)\varepsilon_P\to0\). The Hecke/PNT proof that the actual carrier has
\(\varepsilon_P=O(P^{-1/2})\), the norm estimate (4), and the coefficient
growth of any thesis-selected geometric profile remain hand proofs or open
inputs. The finite tests are exact algebra plus interval certificates. The
chosen profiles are explicit mathematical trials, not a claim that the thesis
selects this profile or identifies its measure with the Pólya measure.

## 1. The variance term appears exactly

Let \(\mu_i>0\), \(G=\operatorname{diag}(\mu_i)\), \(W=\sum_i\mu_i\), and
\[
P_0u=\mathbf1\,\frac{\sum_i\mu_i u_i}{W}.
\]
This is the orthogonal photon projector in the reciprocal Eichler metric.
Write the actual carrier as
\[
A_P=c_P(I-P_0)+R_P,\qquad R_P^*=R_P,\quad R_P\mathbf1=0,
\quad \|R_P\|_G\le r_P.
\tag{1}
\]
The previous scout gives \(r_P/c_P\to0\) for the through-level carrier.

For a positive vertex profile \(\phi\), define the already-derived form
\[
\mathcal D_{\phi,A}(F)
=\langle\phi F,A(\phi F)\rangle_G
-\langle\phi,A(\phi F^2)\rangle_G.
\tag{2}
\]
Products and squares inside the vectors are componentwise. For the actual
Hecke Laplacian this is the nonnegative edge form from
[Fricke–Pólya window match, section 4](FRICKE_POLYA_WINDOW_MATCH_2026-09-12.md).

Put
\[
Z=\sum_i\mu_i\phi_i,\qquad \nu_i=\frac{\mu_i\phi_i}{Z}.
\]
Notice the single power of \(\phi\) in this induced probability measure.
It is not the \(\phi^2\) norm obtained merely by multiplying a vector by
\(\phi\).

Substitute \(c_P(I-P_0)\) into (2). The identity-operator terms cancel:
\[
\begin{aligned}
\mathcal D_{\phi,c_P(I-P_0)}(F)
&=\frac{c_P}{W}
\left[Z\sum_i\mu_i\phi_iF_i^2
-\left(\sum_i\mu_i\phi_iF_i\right)^2\right]\\
&=\frac{c_PZ^2}{W}\operatorname{Var}_{\nu}(F).
\end{aligned}
\]
Linearity of (2) in its operator now gives the exact decomposition
\[
\boxed{
\mathcal D_{\phi,A_P}(F)
=\frac{c_PZ^2}{W}\operatorname{Var}_{\nu}(F)
+\mathcal D_{\phi,R_P}(F).}
\tag{3}
\]
This is a variance identity in a specified graph measure. Neither its
coefficient nor that measure has been identified with the analytic
one-eighth Pólya correction. Receipt 343's distinction between raw photon
adjacency and the Weil pole remains intact.

The corresponding Lean matrix is `profileEdgeGram`. Its quadratic identity is
proved at `RHClose/ProfileEdgeVariance.lean:158-181`; the scalar-carrier
covariance identity and exact addition of an arbitrary remainder are at
`:193-216`. The weighted covariance quadratic form itself is proved at
`:100-123`. These theorems are finite algebra and do not assume positivity,
commutation, or a spectral bound.

## 2. A quantitative test for whether the profile changes the limit

Both terms in (3) are invariant under adding a constant to \(F\). We may
therefore assume \(\sum_i\nu_i F_i=0\). Operator norm and self-adjointness
give
\[
\begin{aligned}
|\langle\phi F,R_P(\phi F)\rangle_G|
&\le r_P\sum_i\mu_i\phi_i^2F_i^2
\le r_P\|\phi\|_\infty Z\operatorname{Var}_{\nu}(F),\\
|\langle\phi,R_P(\phi F^2)\rangle_G|
&=|\langle R_P\phi,\phi F^2\rangle_G|
\le \|R_P\phi\|_\infty Z\operatorname{Var}_{\nu}(F).
\end{aligned}
\]
Consequently
\[
\boxed{
\left|\frac{\mathcal D_{\phi,A_P}(F)}{c_PZ^2/W}
-\operatorname{Var}_{\nu}(F)\right|
\le \eta_{P,\phi}\operatorname{Var}_{\nu}(F),}
\tag{4}
\]
where the concrete diagnostic is
\[
\boxed{
\eta_{P,\phi}=
\frac{W}{Z}\,
\frac{r_P\|\phi\|_\infty+\|R_P\phi\|_\infty}{c_P}.}
\tag{5}
\]
If this bound tends to zero, normalization again leaves only scalar
variance. A bound that does not tend to zero is inconclusive: (5) is a
sufficient criterion for collapse, not a necessary one.

There is no conclusion here that every bounded profile satisfies this
criterion. Small weighted operator norm does not by itself imply a
dimension-independent bound on \(\|R_P\phi\|_\infty\). That term must be
controlled for the actual profile.

## 3. The explicit golden-mode trial

Choose a real joint cuspidal Hecke eigenvector \(v_P\) with
\[
T_2v_P=\frac{\sqrt5-1}{2}v_P,\quad
\sum_i\mu_i(v_P)_i=0,\quad \|v_P\|_\infty=1.
\]
Being a joint eigenvector ensures
\(R_Pv_P=\rho_Pv_P\), with \(|\rho_P|\le r_P\).
Set \(\phi_P=\mathbf1+t v_P\), \(|t|<1\). This profile is positive and
fixed independently of all windows. We have
\[
Z=W,\quad \|\phi_P\|_\infty\le1+|t|,\quad
\|R_P\phi_P\|_\infty\le |t|r_P.
\]
Thus
\[
\boxed{\eta_{P,\phi_P}\le(1+2|t|)\frac{r_P}{c_P}\longrightarrow0.}
\tag{6}
\]
These profiles do not preserve a nonconstant limiting energy relative to
their natural variance, even though they are nonconstant and golden.
Indeed, if lifted variances tend to the Pólya variance and a scalar-scaled
version of (2) tends to the Pólya energy, (4) forces the latter to be a
constant multiple of variance. Section 4 of the previous scout disproves
that identity on the smooth even compact-window domain.

This conclusion is about the specified profiles, measure, and scalar
normalization. It is not a rejection of every profile transform.

The estimate also holds for varying amplitudes \(|t_P|<1\), because its
right side is at most \(3r_P/c_P\). Tuning that amplitude toward one does
not remove this obstruction.

More generally, suppose a positive mean-one profile has an expansion
\[
\phi_P=\mathbf1+\sum_j t_{P,j}v_{P,j},
\qquad \|v_{P,j}\|_\infty=1,
\qquad L_P=\sum_j|t_{P,j}|,
\]
in joint cuspidal eigenmodes. Triangle inequalities give
\(\|\phi_P\|_\infty\le1+L_P\) and
\(\|R_P\phi_P\|_\infty\le r_PL_P\), hence
\[
\eta_{P,\phi_P}\le(1+2L_P)r_P/c_P.
\]
Since \(r_P/c_P=O(P^{-1/2})\), every such profile with
\(L_P=o(\sqrt P)\) still collapses. A candidate retaining nonconstant
energy in this measure cannot have such an expansion with sub-square-root
coefficient growth. Failure of this sufficient collapse condition is not
a proof that a larger expansion works.

The final implication from the two asymptotic hypotheses to collapse is now
Lean-checked by `profile_coefficient_growth_collapse` at
`RHClose/ProfileEdgeVariance.lean:227-256`. Supplying those hypotheses for the
actual Hecke carrier and the actual geometric profile is deliberately outside
that theorem.

## 4. Finite verification

The [Sage source](sage/golden_profile_variance_2026_09_12.sage) constructs
the actual Brandt matrices at levels 23, 167, and 383, with every prime
power through the level and the coefficients \(\log q/\sqrt{q^e}\).
It uses the documented Brandt-series algorithm.

It selects the positive \(T_2\) golden eigenvalue and normalizes its
eigenvector to maximum absolute entry one, with its first nonzero entry
positive. Both \(t=1/2\) and \(t=9/10\) are fixed in advance. Exact checks
verify the centered mode, invariant golden space, commutation,
reversibility, photon degrees, profile mass, variance identity, remainder
decomposition, and constant kernels.

For the spectral test, a basis \(J\) of the \(\nu\)-centered subspace gives
\[
C=J^\top\operatorname{diag}(\nu)J,\qquad
E=\frac{J^\top\mathcal L_{\phi,A_P}J}{c_PZ^2/W}.
\]
Bounds \(\ell,h\) are certified by interval LDL factorizations of
\(E-\ell C\) and \(hC-E\), whose pivots must all be strictly positive.
Double-precision eigenvalues only propose rational bounds; 128-bit
interval arithmetic certifies the inequalities for all vectors.

The [receipt](sage/_out/golden_profile_variance_2026_09_12.json) records
the bounds, checks, source hash, and normalization. Rational control
coefficients are used only for an additional exact matrix-decomposition
check; the spectral calculations use the actual logarithmic coefficients.

**874 checks passed.** The following are certified rational enclosures,
shown as exact terminating decimals, for all nonconstant modes of the
profile-transformed full graph after division by \(c_PZ^2/W\):

| Level | Profile amplitude | Enclosure for every variance-relative eigenvalue |
|---|---:|---:|
| 23 | 0.5 | [0.97248, 0.99637] |
| 23 | 0.9 | [0.97717, 0.99637] |
| 167 | 0.5 | [0.97764, 1.01801] |
| 167 | 0.9 | [0.97825, 1.01608] |
| 383 | 0.5 | [0.98559, 1.00949] |
| 383 | 0.9 | [0.98565, 1.00944] |

These computations concern the full centered vertex space, not just its
two-dimensional golden sector. The asymptotic conclusion follows from
the estimate above, not from the apparent trend in this finite table.

## 5. What this tells us to derive next

Equation (3) isolates the term that must carry the continuum energy's
variation: \(\mathcal D_{\phi,R_P}\). A proposed profile and vertex map
must preserve the needed correction in a justified normalization while
matching the desired probability measure. Positivity of the total edge
form alone does not establish the sign of this remainder or the
one-eighth inequality.

The next construction should therefore specify the actual geometric
profile and evaluate (5), its covariance, and the polarized remainder
matrix before attempting another all-window lift. A useful candidate
must either avoid this collapse or justify a different measure/carrier
and comparison. Making a profile nonconstant, choosing the golden
eigenmode, or fitting one energy ratio is insufficient.

The finite square-root adapter and its Lean certificates remain unchanged.
This test evaluates possible inputs to that construction; it does not
replace a missing analytic input with another assumed field.
