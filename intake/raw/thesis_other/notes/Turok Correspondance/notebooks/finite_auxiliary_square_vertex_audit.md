# Finite auxiliary square: actual level-167 vertices and the remaining protection gap

## Scope and source discipline

This report investigates item 1 of the open questions in the current letter,
using the current canonical checkout at `/Users/tbids/Projects/New Physics` as
the source and originally writing this report and its Sage calculation in a separate worktree.
This canonical copy accompanies the subsequent integration into the letter and
Chapter 10. The worktree originals are unchanged; `thesis_final/AGENTS.md`
applies to this copy.

The passages read in full for this bounded question were:

- current letter §§2--3 and §11, especially the distinction between the free
  square, the interaction, and the gravitational parent symmetry;
- Chapter 10 §§10.1.1--10.1.3, 10.3.1--10.3.2, and 10.4--10.4.2;
- the paper digest and the paper text at equations (2.3)--(2.7) and
  (5.1)--(5.8);
- correspondence receipt 168 and the Section-3 source/alignment reviews;
- the latest relevant report from the active Navier--Stokes task.  Its
  operator correction is respected here: its local `Q_1,Q_2` drives are not
  the thesis's gravity Hecke operator `B_7(167)`.  None of its driven
  determinant calculation is reused as an interacting-square derivation.

The determinant action, Wilson hopping identity, and nontrivial
ghost-preserving observables already exist.  They are inputs, not results of
this audit.

## Candidate

Use exactly the current level-167 column-function convention

\[
B=B_2(167),\qquad H=3I-B,\qquad
G=\operatorname{diag}(1/w_i),\qquad GH=H^{\mathsf T}G,
\]

where `w_i` are the Sage monodromy weights.  For pointwise multiplication set

\[
\Gamma_H(f,g)
=\frac12\{f\,Hg+g\,Hf-H(fg)\},
\qquad
(\Gamma_H(f,g))_i
=\frac12\sum_jB_{ij}(f_i-f_j)(g_i-g_j).
\]

The sharply specified nonlinear response is

\[
E_g(\sigma)=H\sigma-g\Gamma_H(\sigma,\sigma).
\]

Introduce one real auxiliary field `F` on the same vertices:

\[
S_1[\sigma,F]
=\langle F,E_g(\sigma)\rangle_G
-\frac12\langle F,F\rangle_G.
\]

The algebraic field equation is `F=E_g(σ)`.  Eliminating `F` gives the exact
finite positive Euclidean square

\[
S_B[\sigma]
=\frac12\lVert E_g(\sigma)\rVert_G^2
=\frac12\langle H\sigma,H\sigma\rangle_G
-g\langle H\sigma,\Gamma_H(\sigma,\sigma)\rangle_G
+\frac{g^2}{2}
 \langle\Gamma_H(\sigma,\sigma),\Gamma_H(\sigma,\sigma)\rangle_G.
\]

Thus it has exactly quadratic, cubic, and quartic bosonic terms at finite
size.  They were not obtained by deleting terms from the exponential
construction: they follow by eliminating a specified auxiliary field from a
polynomial first-order action.  This is a Euclidean finite candidate. A four-dimensional Lorentzian completion,
its causal prescription and the matching of coupling conventions are not
established by an overall sign change.

**Integration correction: stationary elimination is not real Gaussian integration.**
Completing the square gives
`S_1 = ||E_g||_G^2/2 - ||F-E_g||_G^2/2`. Consequently the real-`F`
integral of `exp(-S_1)` diverges. The classical equation `F=E_g` is valid,
but calling it a convergent real Gaussian elimination is not. A separately
specified imaginary-contour representation is available: for real `eta`,
`F=i eta` gives the convergent Fourier-Gaussian integral
`integral d eta exp(-||eta||_G^2/2-i<eta,E_g>_G)` proportional to
`exp(-||E_g||_G^2/2)`. This fixes the bosonic auxiliary representation only;
compatibility of the contour, shift fixing and ghost measure with the proposed
cohomological symmetry requires its own justification.

There is also a precise finite cohomological completion.  Introduce ghosts
`c, cbar` and define

\[
Q\sigma=c,\quad Qc=0,\quad Q\bar c=F,\quad QF=0,
\]

so `Q^2=0`, and take

\[
S_{\rm coh}
=Q\left\langle\bar c,E_g(\sigma)-\frac12F\right\rangle_G.
\]

Its ghost operator is the actual Frechet derivative

\[
J_E[\sigma]\eta
=H\eta-2g\Gamma_H(\sigma,\eta).
\]

This determinant is the Jacobian of the nonlinear response; it is not the
already existing Chapter-10 hopping determinant `det(I-uB)` and should not be
identified with it without a new argument.  Because
`J_E[σ]1=0`, the global shift mode must be quotiented or gauge-fixed before
forming this ghost determinant.

## Exact finite checks

The companion script
`finite_auxiliary_square_vertex_audit.sage` reconstructs the current Sage
Brandt matrix and checks:

1. `B*1=3*1`, `GH=H^T G`, and the product rule on all 225 pairs of coordinate
   basis vectors, exactly over `QQ`;
2. auxiliary elimination and constant-shift invariance over a polynomial
   ring;
3. the Frechet derivative above exactly, including its permanent constant
   zero mode;
4. the action coefficients for the same vertex-indicator counterexample used
   in receipt 168.

For `sigma=e_0`, the auxiliary square has

\[
S_B(e_0)=\frac32-\frac12g+\frac38g^2.
\]

By contrast, squaring the literal exponential response

\[
\frac{e^{-g\sigma}He^{g\sigma}}g
\]

gives

\[
\frac32-\frac12g+\frac78g^2-\frac18g^3
+\frac{31}{240}g^4-\frac1{80}g^5
+\frac{127}{13440}g^6+\cdots.
\]

This strengthens the existing negative result in the relevant way: the
nonzero cubic-difference response changes the **quartic action coefficient
already**, `7/8` instead of `3/8`, and also produces a nonzero quintic.  The
exponential route cannot be repaired by saying that only interactions above
quartic are extra.

## Actual vertices

Let `psi_a` be a `G`-orthonormal eigenbasis of `H`, with
`H psi_a=mu_a psi_a`, and define

\[
C_{abc}=\langle\psi_a,\psi_b\psi_c\rangle_G,
\qquad
T_{abc}=\langle\psi_a,\Gamma_H(\psi_b,\psi_c)\rangle_G.
\]

Self-adjointness gives the exact structural identity

\[
T_{abc}
=\frac12(\mu_b+\mu_c-\mu_a)C_{abc}.
\]

The fully differentiated cubic vertex of the finite auxiliary square is

\[
V^{(3)}_{abc}
=-2g\,A(\mu_a,\mu_b,\mu_c)C_{abc},
\]

where

\[
A(x,y,z)=xy+xz+yz-\frac12(x^2+y^2+z^2).
\]

The script verifies this on all `15^3` triples; the maximum numerical
residual is `2.0e-14`.  Every cubic vertex with one constant leg vanishes to
`2.2e-15`.  This is the exact finite constant-shift selection rule.

The quartic vertex is also explicit.  With

\[
W_{ab,cd}
=\langle\Gamma_H(\psi_a,\psi_b),
          \Gamma_H(\psi_c,\psi_d)\rangle_G,
\]

one has

\[
V^{(4)}_{abcd}
=4g^2\bigl(W_{ab,cd}+W_{ac,bd}+W_{ad,bc}\bigr).
\]

For the lowest nonconstant mode the numerical self-coupling is
`V4(1,1,1,1)=0.213220539370` at `g=1`; every quartic vertex with a constant
leg vanishes to `5.5e-15`.  The ghost sector adds the specified
`cbar-c-sigma` interaction `2g<cbar,Gamma_H(sigma,c)>_G`; this is an actual
extra interaction of the cohomological parent, not a bosonic fifth-order
term.

## Gram test: what succeeds and what fails

On a translation-invariant lattice, product modes obey momentum conservation.
Then the overlap `C_abc` becomes a momentum delta and `A` becomes the lattice
kinematic factor.  In the continuum limit, with `x=p^2`, `y=q^2`, and
`z=(p+q)^2`,

\[
A=2\{p^2q^2-(p\!\cdot q)^2\}.
\]

Consequently the differentiated cubic term has the paper's Gram numerator,
with coefficient `-4g` multiplying `p^2 q^2-(p.q)^2` in this action's
conventions. Matching this to the paper's Feynman-rule normalization and
Lorentzian prescription is a separate step.

The fifteen-state Brandt graph itself is not translation invariant and does
not supply that momentum-selection rule.  Two concrete failures are recorded:

- `psi_1^2` has 13 spectral components above `1e-8`, rather than one product
  mode.  The quartic vertex therefore sums over many intermediate spectral
  channels.
- An actual coupled triple `(2,2,10)` has
  `(mu_2,mu_2,mu_10)=(0.588400666219,0.588400666219,4.18928746449)`,
  `A=-3.84510565989`, `C=0.0353463495671`, and
  `V3=0.271820897554` at `g=1`.  For three conserved Euclidean momenta with
  squared lengths `mu`, the corresponding Gram factor `A` is nonnegative.
  This triple therefore cannot be read as that Euclidean momentum Gram
  determinant.

So the candidate passes an algebraic finite-square test and the exact
constant-mode decoupling test, but the bare Brandt spectral cubic does **not**
pass the pure-cubic momentum/soft-structure test.  There is also no nontrivial
soft sequence on a fixed 15-state graph: apart from the constant mode, the
Laplacian is gapped.

## Controlled FCC limit

Chapter 10's displayed spatial FCC hopping symbol satisfies
`E(k)=12-4|k|^2+...`.  For its twelve face-diagonal vectors
`d=(+-1,+-1,0)` and permutations, define the normalized periodic-lattice
symbol

\[
h_a(p)=\frac1{4a^2}\sum_d[1-\cos(a p\!\cdot d)].
\]

The script checks exactly

\[
\sum_d dd^{\mathsf T}=8I,
\]

and

\[
\sum_d(p\!\cdot d)^4
=8\sum_i p_i^4+24\sum_{i<j}p_i^2p_j^2.
\]

Hence

\[
h_a(p)
=p^2-\frac{a^2}{96}\sum_d(p\!\cdot d)^4+O(a^4).
\]

The same lattice product rule gives

\[
\gamma_a(p,q)
=\frac12\{h_a(p)+h_a(q)-h_a(p+q)\}.
\]

For fixed smooth fields and fixed physical momenta, inversion symmetry cancels
the leading odd neighbor moment.  The unwanted terms in the literal
exponential response are therefore `O(a^2)`, not zero at finite `a`, while
the auxiliary response is polynomial exactly.  This is a specified
controlled route to the continuum Gram vertex; no term is discarded at fixed
lattice spacing.

The limitation is important.  This calculation uses the actual **three
spatial-dimensional** FCC symbol displayed in Chapter 10.  It does not supply
the paper's four-dimensional Lorentzian operator, causal prescription, or a
time-like lattice direction.  Chapter 10 separately invokes a four-dimensional
Wilson--Dirac construction, but the current sources also disagree on its
Wilson parameter (`r=3` in the chapter and `r=1` in
`WilsonDiracSkeleton.lean`).  The scalar audit is independent of `r`, but a
claimed four-dimensional match must resolve that convention and specify the
time direction.

## Protection verdict

The candidate establishes a real, bounded result:

- a finite first-order action exists whose bosonic elimination gives the
  desired quadratic/cubic/quartic square exactly;
- its actual level-167 vertices and its ghost interaction are explicit;
- a nilpotent finite cohomological symmetry can make the full first-order
  action `Q`-exact;
- its FCC translation-invariant limit recovers the cubic Gram numerator with
  `O(a^2)` lattice artifacts.

It does **not** close item 1.  `Q`-exactness protects the relation between a
response map and its bosonic square/Jacobian, but it allows
`E_g` itself to be deformed by other constant-shift-invariant edge functions,
including the higher difference moments seen in the exponential audit.
Nothing in the current thesis selects
`E_g=H sigma-g Gamma_H(sigma,sigma)` from that larger class or proves that its
form is stable under the finite effective measure.  The Brandt graph also
lacks the translation symmetry needed for the paper's nontrivial soft theorem,
and the FCC construction presently supplies only the spatial part of the
required four-dimensional theory.

Therefore the result is a **finite realization candidate plus a precise
obstruction**, not a finite gravitational Ward identity and not evidence that
a positive finite square implies the continuum Ward identities.

## Reproduction

From the worktree root:

```sh
DOT_SAGE=/private/tmp/codex-finite-square-sage \
  /opt/homebrew/Caskroom/miniconda/base/bin/sage \
  'thesis_final/notes/Turok Correspondance/notebooks/finite_auxiliary_square_vertex_audit.sage'
```

A successful run ends with `ALL ASSERTIONS PASSED` and prints the exact
indicator coefficients, the complete product-channel list, the spectral
counterexample, and the FCC moments.

## Proposed letter insertion

The calculation justifies only a cautious insertion after the negative
exponential test:

> A finite auxiliary-field square can nevertheless be written without
> suppressing the higher exponential terms.  With
> `E(sigma)=H sigma-lambda Gamma_H(sigma,sigma)`, stationary elimination of one
> auxiliary field gives exactly `1/2 <E,E>`, and a finite nilpotent
> cohomological completion pairs this square with the Jacobian
> `H-2 lambda Gamma_H(sigma,.)`.  Its level-167 cubic and quartic vertices are
> explicit and the constant mode decouples.  On a periodic FCC lattice the
> cubic vertex tends to the required Gram determinant with `O(a^2)` artifacts.
> This is a candidate realization, not yet protection: on the fifteen-state
> Brandt graph products spread over many spectral modes, and the nilpotent
> symmetry permits other shift-invariant deformations of `E`.  A
> four-dimensional parent symmetry is still needed to select this response
> and keep its relative coefficients fixed.

The letter and Chapter 10 now include a scoped version of this result, with the
stationary-versus-Gaussian distinction above. The exact finite integer/rational
identities in this receipt remain Sage checks; a Lean port is still pending.

## Canonical verification record

The original Sage calculation was rerun before integration and ended with
`ALL ASSERTIONS PASSED`. Its output is saved in
[`_out/finite_auxiliary_square_vertex_audit.out.txt`](_out/finite_auxiliary_square_vertex_audit.out.txt).
The supplementary `square_floor_integration_controls.py` checks the contour
completion and the natural-unit conventions used in the inserted prose.

