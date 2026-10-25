# Golden cross-prime interference and the FLT pairing identities

12 September 2026. A continuation of Tom Blackburn's proposed whole-wave
interference mechanism. The identities below are finite mathematical
derivations from the recorded arithmetic data. They do not identify the
Pólya variance or prove RH. No Lean build or new Brandt computation was run.

## 1. The cross term is an exact negative norm in the actual metric

Receipt 336 records the level-167 golden orbit with

\[
a_2=y-1,\qquad a_3=-y,\qquad a_5=-1,
\qquad y^2-y-1=0.
\]

The polynomial for y follows from the recorded polynomial
\(a_2^2+a_2-1=0\) and \(a_2=y-1\). Consequently, in both embeddings,

\[
a_2+a_3=a_5=-1,\qquad a_2a_3=-1.
\tag{1}
\]

Let E be the span of the two conjugate simultaneous Hecke eigenforms at
level 167. Equation (1), applied on each eigenline, gives

\[
T_2+T_3=T_5=-I,\qquad T_2T_3=-I
\quad\text{on }E.
\tag{2}
\]

The good-prime Hecke operators are Petersson self-adjoint. Thus for every
f,g in E,

\[
\boxed{\langle T_2f,T_3g\rangle_{\rm Pet}
=\langle f,T_2T_3g\rangle_{\rm Pet}
=-\langle f,g\rangle_{\rm Pet}.}
\tag{3}
\]

This is independent of the norms of the two eigenforms. In particular,

\[
\|T_2f\|^2+\|T_3f\|^2=3\|f\|^2,
\qquad
2\operatorname{Re}\langle T_2f,T_3f\rangle=-2\|f\|^2,
\]

and therefore

\[
\boxed{\|(T_2+T_3)f\|^2=\|f\|^2.}
\tag{4}
\]

For the first identity, square \(T_2+T_3=-I\), use commutation and
\(T_2T_3=-I\), obtaining \(T_2^2+T_3^2=3I\). Self-adjointness converts
the latter to the norm identity. The argument works in the weighted Brandt
metric as well whenever those operators realize the same eigenvalue data
and satisfy the recorded detailed balance.

This makes the interference claim concrete: summing the separate prime
energies gives three times the original norm; the coherent square gives
one times that norm. The cross term pays the exact difference.

For real Brandt vectors with positive diagonal metric G, define the
unnormalized photon load \(L(h)=\sum_iG_{ii}h_i\). Then (3) says

\[
L((T_2f)\odot(T_3g))=-\langle f,g\rangle_G.
\tag{5}
\]

For complex vectors use \(\overline{T_2f}\odot T_3g\) with the matching
inner-product convention. The coefficient of the orthogonal projection
onto the constant vector is this load divided by \(\|\mathbf1\|_G^2\).
This normalization must be kept when comparing to any continuum variance.

Equations (2)--(5) are consequences of the level-167 input; they do not assert
the same prime-2/prime-3 relations at every golden level.

## 2. The full finite prime wave, including unequal weights

Let \(a_n=r_n+s_n\sqrt5\) and let v_n be vectors in a real or complex
Hilbert space. All prime-power/window weights can be included in v_n,
provided v_n is the same in both embeddings. Define

\[
X=\sum_n r_nv_n,\quad Y=\sum_n s_nv_n,\quad
A_\pm=X\pm\sqrt5Y.
\]

For any finite sum, direct expansion gives

\[
\frac{\|A_+\|^2+\|A_-\|^2}{2}=\|X\|^2+5\|Y\|^2.
\tag{6}
\]

In particular the complete Gram kernel is
\(K_{mn}=r_mr_n+5s_ms_n\). Its off-diagonal terms remain present in
\(\|X\|^2+5\|Y\|^2\); this formula does not replace them by individual
prime energies.

Now take positive weights w_+,w_-, set W=w_++w_- and
\(\delta=(w_+-w_-)/W\). Expanding and completing the square proves

\[
\boxed{\frac{w_+\|A_+\|^2+w_-\|A_-\|^2}{W}
=\|X+\delta\sqrt5Y\|^2+5(1-\delta^2)\|Y\|^2.}
\tag{7}
\]

Indeed both sides expand to
\(\|X\|^2+5\|Y\|^2+2\delta\sqrt5\operatorname{Re}\langle X,Y\rangle\).
Since \(|\delta|<1\), the displayed remainder is nonnegative. Unequal
weights change the first square and the remainder's coefficient; they
do not destroy the exact decomposition.

For primes 2 and 3 alone, put S=u+v and D=u-v. Then
\(X=-S/2\), \(Y=D/2\), so

\[
\frac{w_+\|a_2^+u+a_3^+v\|^2+w_-\|a_2^-u+a_3^-v\|^2}{W}
=\frac14\|S-\delta\sqrt5D\|^2
+\frac54(1-\delta^2)\|D\|^2.
\tag{8}
\]

The coefficient of \(2\operatorname{Re}\langle u,v\rangle\) in the
expanded left side is -1 for every choice of these normalized weights,
because \(a_2^\sigma a_3^\sigma=-1\) separately in each embedding.
For u=v the result is \(\|u\|^2\), independent of the weights.

The two Petersson norms recorded by receipt 338 are approximately
0.6478992307674587 and 0.41947785548449384. Using these as weights, or their
reciprocals as harmonic weights, gives \(|\delta|\simeq0.2140025097\).
The coefficient of \(\|D\|^2\) in (8) is approximately 1.1927536573.
These are numerical values inherited from that receipt, not newly certified
analytic constants. The sign of delta requires matching the embedding order.

The new standard-library checker reads the twelve recorded prime coefficients
at 167, through prime 37. It checks all 144 rational Gram entries and all 144
coefficients of the unequal-weight correction exactly using rational
arithmetic. It also checks the relation \(a_2+a_3-a_5=0\), and a
vector-valued specialization in a nontrivial positive rational metric.
The Gram matrix has rank two, as expected for the two coefficient embeddings.
This is the rank in prime-index space, not a claim that the window Hilbert
space has dimension two.

## 3. What the involution contributes

Receipt 339 records both level-167 golden modes as odd under the Brandt
involution W_167. Since the Hecke operators preserve this space, the
complete finite wave is odd and its pointwise squared modulus is even.
Products between any two odd prime contributions are also even: taking the
even part does not erase their interference. Its constant component is
computed by (5), including its sign.

The golden polynomial supplies a second, explicitly different operator:

\[
J=(2T_2+I)/\sqrt5,\qquad J^2=I,
\]

because \(T_2^2+T_2-I=0\) on E. J has one +1 and one -1 eigenline;
W_167 is -I on both. Galois conjugation exchanges the two eigenvalue
embeddings. These three operations must not be identified with each other.
The division of labor is precise: Fricke parity puts the products in the
even sector; the Hecke relations fix the negative norm contribution; the
golden embeddings give (6)--(8).

## 4. What FLT supplies for this calculation

Sources were read at commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`. Four additional source files,
22,239 bytes total, are retained with hashes and attribution in
`external/anthropic_flt_interference_2026_09_12/`. This is a reading bundle,
not a locally compiled package or a full dependency audit.

**Direct match: self-adjointness.** The already retained
[`CuspForm.petersson_heckeTLin`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_CuspForm_petersson_heckeTLin.lean)
states \(P(T_pf,g)=P(f,T_pg)\) for prime p not dividing N, for cusp forms
of the same weight and level. At N=167 it supplies the precise transport
step in (3) for p=2. The arithmetic equation \(T_2T_3=-I\) on our selected
E comes from our coefficient data, not from the FLT theorem.

**Full pairing before unfolding.** The newly read
[`peterssonIntegral_mul_bruhatEisenstein_eq_integral_whittakerCoefficient_mul_conj_rationalCentreUnipotentQuotient_of_integrable`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_AutomorphicForm_peterssonIntegral_mul_bruhatEisenstein_eq_integral_whittakerCoefficient_mul_conj_rationalCentreUnipotentQuotient_of_integrable.lean)
has the structural identity

\[
\mathcal P_w(x E_\varphi,y)
=\int \mathbf1_{\rm slab}\,W_x(1,g)\overline{W_y(1,g)}
\varphi(g)|\det g|^{-w}\,dg.
\tag{9}
\]

Here E_phi is the displayed Bruhat Eisenstein sum in the source, and the
integral is on its specified rational centre/unipotent quotient. The
theorem requires global invariance and continuity of x,y, vanishing of
x's constant Fourier coefficient, summability of its Fourier coefficients,
a global additive character, unitary idele-class characters and an induced
section, a positive determinant slab/fundamental domain, and explicit
folded and unfolded integrability hypotheses.

With x=y equal to an eligible complete arithmetic amplitude, the right
side contains the full \(|W_x|^2\). By linearity, inserting a finite
superposition retains every cross term before unfolding. This is a useful
route for transferring the interference calculation into an actual
automorphic pairing. The section phi can be complex: positivity is not
automatic from (9). No window realization or variance identity is supplied
by this theorem alone.

**A related identity, with a limitation that matters here.**
[`peterssonIntegral_lambdaT_sub_eq_integral_constantTerm_mul_conj_constantTerm`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_AutomorphicForm_peterssonIntegral_lambdaT_sub_eq_integral_constantTerm_mul_conj_constantTerm.lean)
identifies the difference of two truncated pairings with an integral of
\(C(E)\overline{C(E')}\) over a height interval. For E=E' that contribution
is nonnegative, under its stated domain, invariance, continuity and
integrability hypotheses. However, for a cusp amplitude C(E)=0 and the
retained definition proves truncation leaves it unchanged. Applying the
identity instead to \(|E|^2\) changes the pairing to fourth order in E.
It therefore does not directly provide our quadratic variance term. This
is a checked analogy, not a new cutoff mechanism or a closure claim.

Finally, the small new `CuspForm.peterssonOn_add_smul_conj` theorem supplies
sesquilinear expansion and conjugate symmetry. Its `peterssonOn` convention
is linear in the second slot; the adelic `peterssonIntegral` in (9) is
linear in the first. Their names do not justify dropping this distinction.

## 5. The remaining identification, stated for this mechanism

The finite result is now an explicit negative-norm interference term and
an exact positive-square decomposition for the entire finite golden wave,
including unequal embedding weights. The continuum claim still to derive
is an arithmetic realization for which these identified components yield
\(\mathcal D_\Phi(f)-\mathcal V_\nu(f)/8\), with the correct normalization
and a nonnegative remaining form for all required windows.

Equation (3) gives a concrete norm that can be compared against that
variance; equation (9) is a source-level identity for carrying the whole
wave into an automorphic pairing. Neither permits us to name the finite
norm 'variance' without computing the map and its measure. No new lift or
cutoff prescription is assumed in this note.

Files: `sage/golden_cross_prime_interference_2026_09_12.py` and
`sage/_out/golden_cross_prime_interference_2026_09_12.json`.

## 6. Lean closure of the complete-wave involution identity

The missing finite composition is now formalized in
`lean_rh_final/RHClose/InvolutedBornWave.lean`.  For an
`InvolutedHeckeTower H P`, a finite support `s`, coefficients `c_n`, and a
Fricke-odd seed `psi`, define the coherent amplitude before squaring:

\[
\Psi_{P,s}=\sum_{n\in s}c_nT_n\psi.
\]

The new theorem `completeHeckeWave_odd` uses the already-typed all-index
commutation `T_PT_n=T_nT_P` to prove

\[
T_P\Psi_{P,s}=-\Psi_{P,s}.
\]

Consequently `completeWave_endpoint_interference` proves, in every diagonal
real weight,

\[
\langle\Psi_{P,s},T_P\Psi_{P,s}\rangle_G
=-\|\Psi_{P,s}\|_G^2.
\tag{10}
\]

Every cross-prime term remains inside the norm on the right because the sum
is formed before pairing.  `completeWave_bornSquare_even` proves that the
pointwise square is Fricke-even when the endpoint is represented by its cell
permutation, and `completeWave_photonLoad_eq_normSquare` proves that its
photon load is exactly the same full norm square.  The literal all-index
specialization `completeThroughLevelWave_endpoint_interference` uses
`{1,...,P}`; with the von-Mangoldt coefficient this retains precisely every
prime-power tooth `Q^e <= P`.

Finally,
`goldenOrbitPhase_photonLoad_eq_neg_eighth_endpointInterference` combines
(10) with the already-proved golden-root identity

\[
\operatorname{orbitTraceCosSq}(a+b,2)=\frac18
\quad(a^2+a-1=b^2+b-1=0,\ a\ne b)
\]

to obtain the exact finite normalization

\[
\operatorname{orbitTraceCosSq}(a+b,2)\,
L(\Psi_{P,s}\odot\Psi_{P,s})
=-\frac18\langle\Psi_{P,s},T_P\Psi_{P,s}\rangle_G.
\tag{11}
\]

The same module formalizes the unequal-embedding decomposition (7) in
pointwise form and proves its residual coefficient
`4*w_plus*w_minus/(w_plus+w_minus)^2` nonnegative for positive weights.
It also removes the scalar-flatness loophole by defining the actual
cell-by-window amplitude

\[
\boldsymbol\Psi_{P,s}(i,t)
=\sum_{n\in s}(T_n\psi_P)(i)\,v_n(t).
\tag{12}
\]

Here every prime-power tooth keeps its own window vector (v_n).  The theorem
`fiberedCompleteHeckeWave_odd` proves that (12) is endpoint-odd without any
relation among the (v_n).  `fiberedWave_endpoint_interference` proves that
its endpoint pairing is the negative product-weight norm; expanding that norm
retains every \(\langle v_m,v_n\rangle\) cross term.  Finally,
`goldenOrbitPhase_fiberedPhotonLoad_eq_neg_eighth_interference` gives the
golden-normalized version of (11) for this vector-valued wave.  This is the
form relevant to the Pólya translation vectors; the earlier scalar statement
is only its one-dimensional specialization.

The follow-up midpoint calculation is now in the same module.  It proves that
all midpoint-aligned Pólya jump teeth are odd under one analytic reflection,
so the full wave is `(-,-)` under the separate window and Fricke involutions
and fixed under their diagonal product.  It also combines the endpoint
interference, golden phase and unequal-embedding square into the exact form

\[
\text{two-embedding square}
=-\tfrac18\langle Z,W_PZ\rangle
+\tfrac78\|Z\|^2
+\frac{4w_+w_-}{(w_++w_-)^2}\|rY\|^2,
\]

whose last two terms are proved nonnegative.  All twenty-three displayed
declarations compiled serially with Lean 4.28 at the documented 6 GiB
continuation cap; every `#print axioms` result is a subset of `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.

Receipt `sage/344_golden_tower_born_frame.sage` also records two useful
falsifiers.  First, replacing the actual window image by the whole independent
coefficient space is too strong: the equal-counting strict-golden tower Gram
on prime powers through 13 has shifted inertia `(7,0,2)`, so
`G >= (1/8)diag(G)` fails in two directions.  Second, the special
`T_2T_3=-I` coincidence at level 167 is not the global law: among the six
strict trace-one packets through level 383, only levels 67, 167 and 383 have a
negative unit pair among primes through 47.  The universal negative norm is
instead (10), produced by applying the endpoint involution to the complete
wave.  The receipt uses exact rational trace Grams and certified
algebraic-real sign counts; its slower optional all-level Petersson-weighted
pass was not completed and is not used in these conclusions.

The remaining boundary is now narrower but still decisive.  The Lean theorem
applies to any supplied involuted tower and odd seed; the repository still
does not contain the concrete all-index Brandt `HeckeTower` inhabitant or a
cofinal family of strict golden levels with the required odd component.
Moreover, (11) identifies a finite regenerated photon load, not yet the Pólya
variance.  The remaining RH-strength statement is the fixed linear window
realization and norm limit carrying that load to
`variance f polyaMeasure`, together with the matching energy limit and control
of the even non-photon/archimedean remainder.  Equation (11) is therefore a
new exact bridge into that statement, not an RH proof.
