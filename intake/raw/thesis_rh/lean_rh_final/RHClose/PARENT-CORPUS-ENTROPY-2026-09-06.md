# Parent-corpus entropy transfer audit (2026-09-06)

## Verdict

The parent corpus contains a rigorous finite reversible Markov object and a
separately audited arithmetic interpretation of its conductances.  At level
167 these fit together exactly:

\[
 P=\frac13B_2(167),\qquad
 \pi_i=\frac{6}{83w_i},\qquad
 c_{ij}:=\pi_iP_{ij}
       =\frac{r_{ij}(2)}{83w_iw_j}=c_{ji}.
\]

Here (w_i=|\operatorname{Aut}(E_i)|/2), and (r_{ij}(2)) is the norm-two
shell count in the rank-four Hom-lattice
(L_{ij}=I_i\overline{I_j}).  Thus the quadratic Dirichlet form underlying the
concrete Brandt chain's entropy dissipation has exact theta-shell weights.
This is the strongest exact parent-corpus transfer found.

It does **not** yet connect to the de Bruijn--Newman zero gaps.  The remaining
input is an observable or limiting map carrying the Hom-lattice heat/theta
data to the actual Riemann kernel \(\Phi\), with local weights that retain the
mirror, tail, and cutoff boundary terms.  The corpus explicitly records that
the heat-deformed (H_t) has no Euler product for (t>0).  Therefore a
same-symbol or same-shape identification cannot supply this map.

Physics gives useful candidate structures, particularly a three-dimensional
FCC quadratic symbol and a four-derivative perfect square, but neither may be
inserted as an axiom.  In fact the most tempting four-derivative graph operator
fails the Markov sign test exactly.

## Search scope and grading

The search covered chapters 00--15, `lean/Framework`, `experiments`, `Refs`,
and the current Turok correspondence notes, excluding `.lake` build trees.
The term groups and numbers of matching files were:

| search group | matching files |
|---|---:|
| entropy, relative entropy, log Sobolev, Dirichlet form | 284 |
| Hessian, second variation, vacuum stability, noncollapsing | 57 |
| Kerr, Myers--Perry, extremality | 447 |
| photon, Ward | 1394 |
| Poisson, Mellin, trace formula, Weil, Phi, Xi | 2580 |
| Einstein/heat/gradient/Ricci flow | 188 |

These counts only document coverage; they are not evidence.  The items below
come from reading the declarations or computations themselves.  “Proved”
means a declaration with a substantive type and proof.  “Finite audit” means
an exact Sage computation or literal-matrix check, not a kernel-checked
cardinality theorem.  “Identification”
means a proposed physical or arithmetic interpretation.  `axiom ... : True`
and `theorem ... : True := trivial` are treated as placeholders.

## 1. Physical cell perturbation: an exact three-dimensional Hessian candidate

The independent Chapter 11 audit constructs the twelve FCC nearest-neighbour
vectors (v\in\mathbb Q^3), with \(|v|^2=2\), and checks

\[
 \sum_v\frac{vv^{\mathsf T}}2=4I_3,
 \qquad
 \sum_v\left(I_3-\frac{vv^{\mathsf T}}2\right)=8I_3.
\]

For (A_v=I_3-vv^{\mathsf T}/2), it then keeps the full matrix-valued
quadratic symbol

\[
 Q_2(k)=\frac1{24}\sum_v A_v\frac{(v\cdot k)^2}{2}.
\]

Along the (x)-axis it checks

\[
 Q_2(1,0,0)=\operatorname{diag}(1/12,1/8,1/8),
\]

and explicitly checks that the longitudinal component is not killed.  The
scalar nearest-neighbour symbol has coefficient \(|k|^2/6\) at second order.

Status: **exact finite audit**, not Lean.  It is a genuine cell-level
second variation in three spatial dimensions.  It does not define the
15-state Brandt graph, its Eichler weights, or a function of Riemann-zero
ordinates.  Source:
`11_qm_brandt_arithmetic/sage/independent_chapter11_audit.sage:181-207`.

The nearby Lean declaration called `structure_factor_isotropy` proves only
the natural-number identity (240/8=30); it does not prove the E8 root moment
or a continuum Hessian (`lean/Framework/Substrate/CellAmplitudeAnchors.lean:61-68`).
An exact E8 computation does find the moments
\(\sum_\alpha\alpha_\mu^2=60\),
\(\sum_\alpha\alpha_\mu^4=36\), and
\(\sum_\alpha\alpha_\mu^6=30\), while recording that the first possible
anisotropy is degree eight
(`experiments/sage/ch08_gauge/05_e8_structure_factor_and_design_strength.sage:32-93,121-157,214-241`).
This supports low-order isotropy, not exact all-order rotational invariance.

## 2. The exact reversible Brandt chain

The concrete matrix satisfies

\[
 B\mathbf1=3\mathbf1
\]

by `native_decide`
(`lean/Framework/Brandt/BrandtMatrix167.lean:128-133`).  Its entries and its
two enhanced-automorphism asymmetries are literal data
(`BrandtMatrix167.lean:89-107,168-176`).  The weights are

\[
 w_0=2,\qquad w_{11}=3,\qquad w_i=1\quad(i\ne0,11),
\]

and Lean proves the concrete detailed-balance matrix equation

\[
 BD=DB^{\mathsf T},\qquad D=\operatorname{diag}(w)
\]

by `native_decide`
(`lean/Framework/Bedrock/BrandtOperator.lean:55-75`).  The Eichler mass is

\[
 Z:=\sum_i\frac1{w_i}=13+\frac12+\frac13=\frac{83}{6},
\]

whose integer form is proved in
`lean/Framework/Brandt/EichlerDeuringFormula.lean:140-161`.

There is a convention trap in the prose.  From (BD=DB^{\mathsf T}),

\[
 B_{ij}w_j=w_iB_{ji}.
\]

For the row-stochastic (P=B/3), detailed balance therefore uses

\[
 \pi_i=\frac{1/w_i}{\sum_k1/w_k}=\frac6{83w_i},
\]

not weights proportional to (w_i) and not the uniform law.  Equivalently,
the column operator (B) is self-adjoint for the (D^{-1}) metric:
(D^{-1}B=B^{\mathsf T}D^{-1}).  The theorem `BD=DB^T` is reliable; the
docstring phrase “inner product ... D” at `BrandtOperator.lean:67-70` uses the
opposite action convention.

The row-sum Ward identity has exactly the useful mathematical content
(P\mathbf1=\mathbf1\), hence mass conservation for the Markov chain.  Lean
also proves (L\mathbf1=0) for (L=3I-B)
(`lean/Framework/Bedrock/PhotonGoldstone.lean:56-81`).  “Photon = Goldstone”
and survival in a continuum theory remain identifications, as that file itself
states at lines 35--44.

## 3. Exact entropy and Dirichlet forms forced by the proved matrix facts

Let (f_i>0) be a density relative to \(\pi\), evolving by

\[
 \dot f_i=\sum_jP_{ij}(f_j-f_i).
\]

Put (c_{ij}=\pi_iP_{ij}=c_{ji}\).  Two exact dissipations follow by pairwise
symmetrization:

\[
 \frac d{dt}\sum_i\pi_i(f_i\log f_i-f_i+1)
 =-\frac12\sum_{i,j}c_{ij}(f_i-f_j)(\log f_i-\log f_j),
\]

and the reverse-log barrier used by the collision route obeys

\[
 \frac d{dt}\left(-\sum_i\pi_i\log f_i\right)
 =-\frac12\sum_{i,j}c_{ij}
       \frac{(f_i-f_j)^2}{f_if_j}.
\]

These are algebraic consequences of the already proved row sum, positivity of
the literal entries, and (BD=DB^{\mathsf T}).  No curvature, Ricci flow,
Perron--Frobenius, or spectral theorem is needed.  Connectivity is separately
certified by fourteen positive spanning-tree entries
(`lean/Framework/YangMills/RicciFlowMassGap.lean:40-83`), so equality in either
dissipation forces a constant density once the elementary propagation lemma
is supplied.

This first-order generator is the safe entropy carrier.  A spectral or log
Sobolev rate would be additional information; it is not established by these
identities alone.  In particular, `PerronFrobenius.lean` still contains both a
cited PF axiom and a `sorry` in the all-pairs routing
(`lean/Framework/YangMills/PerronFrobenius.lean:53-76,80-104`).

## 4. The conductances have an independent theta-shell audit

The arithmetic audit defines rank-four lattices

\[
 L_{ij}=I_i\overline{I_j},\qquad
 r_{ij}(n)=\#\{x\in L_{ij}:\operatorname{Nrd}(x)
                 =nN(I_i)N(I_j)\}.
\]

It constructs all 225 reduced-norm Gram forms, checks positive definiteness by
exact leading minors, enumerates their theta coefficients, and verifies

\[
 B_n(167)_{ij}=\frac{r_{ij}(n)}{2w_j}
\]

in every one of the 225 entries for
(n\in\{2,3,5,7,11,13\}).  It also checks
(r_{ij}(n)=r_{ji}(n)), the unit shell
(r_{ii}(1)=2w_i), and (r_{ij}(1)=0) for (i\ne j).
The construction and checks are at
`16_riemann_hypothesis/sage/68_brandt_theta_degree_form.sage:34-109`;
the saved JSON reports `all_pass: true` and 225/225 for each tested (n).

The older parent script now warns that its original
`conj(I_i)*I_j`/index-two reconstruction was wrong and records the corrected
orientation and normalization
(`05_brandt_hamiltonian/sage/21_brandt_entries_from_gram_theta.sage:1-12`).
Its block (b), lines 35--54, must not be reused as evidence.

Combining the independently enumerated (n=2) identity with the proved
stationary law gives the exact arithmetic Dirichlet form

\[
 c_{ij}=\pi_iP_{ij}
 =\frac{r_{ij}(2)}{83w_iw_j},
\]

and hence

\[
 \mathcal E_{167}(f,f)
 :=\frac12\sum_{i,j}c_{ij}(f_i-f_j)^2
 =\frac1{166}\sum_{i,j}
      \frac{r_{ij}(2)}{w_iw_j}(f_i-f_j)^2.
\]

The two entropy derivatives in the previous section have the same
(r_{ij}(2)/(166w_iw_j)) prefactor, with respectively the logarithmic mean
factor or (1/(f_if_j)).  This is a real graph--theta connection, rather than
renaming (2w_jB_{ij}) as a shell count.

Status: the graph identities are **proved Lean declarations plus elementary
derivation**; “these integers count the indicated Hom-lattice shells” is an
**exact finite Sage audit**.  It is not yet a Lean definition of quaternion
ideals or a kernel-checked theorem about their norm-shell cardinalities.

## 5. Finite coercivity: what is proved and what is not

Lean proves the real identity and positivity

\[
 (q+1)-2\sqrt q=(\sqrt q-1)^2>0\quad(q>1)
\]

in `lean/Framework/YangMills/MassGapDeligne.lean:54-78`.  It also proves that
every root of the explicit cuspidal factor
((X^2+X-1)Q_{12}(X)) lies in ([-2\sqrt2,2\sqrt2]), using exact polynomial
positivity certificates
(`lean/Framework/NumberTheory/ConcreteRamanujan167.lean:50-139`).

This supplies a finite spectral-margin candidate.  Its present theorem type
does not prove inside Lean that the polynomial is the characteristic factor of
the literal (B), and a spectral gap or a Poincare/log-Sobolev inequality for
the weighted Markov operator is not exported.  Entropy monotonicity itself
does not require that stronger step.

## 6. Formal theta--Poisson and Mellin rails

The vendored Sphere-Packing-Lean source proves in rank 24, by lattice Poisson
summation and the Gaussian Fourier transform,

\[
 \theta_L(-1/\tau)
 =\frac1{\operatorname{covol}(L)}
   \left(\frac\tau i\right)^{12}\theta_{L^*}(\tau),
 \qquad \Im\tau>0.
\]

This is the substantive theorem `thetaSeries_transform_S` at
`14_number_theory/rh_proof/refs/Sphere-Packing-Lean/SpherePacking/Dim24/
Uniqueness/Rigidity/Classify/EvenUnimodular/ThetaTransform.lean:188-208`.
For an even unimodular lattice, the same source proves the self-dual form

\[
 \theta_L(-1/\tau)=(-\tau i)^{12}\theta_L(\tau)
\]

at `.../Niemeier/ThetaUpperHalfPlane.lean:33-45`.

Separately, `RHProof/LogDictionary.lean` proves, with explicit positivity and
summability hypotheses, that if

\[
 F(t)=\sum_i a_i e^{-p_it},
\]

then

\[
 \operatorname{Mellin}(F)(s)
 =\sum_i\Gamma(s)\frac{a_i}{p_i^s}.
\]

See `14_number_theory/rh_proof/lean/RHProof/LogDictionary.lean:36-45`.
These are real formal rails from lattice heat sums to modular/Dirichlet data.
They do not identify the rank-four Hom-lattice matrix theta series with the
rank-24 lattice, nor either one with Riemann's \(\Phi\).

The same `LogDictionary.lean` labels the explicit formula as Poisson, but its
actual declaration is only
`theorem explicit_formula_is_poisson : True := trivial` (lines 47--51).

## 7. Exact arithmetic positivity currently available

Mathlib-backed declarations prove

\[
 \Lambda(n)\ge0,qquad
 \Lambda(p)=\log p\ (p\text{ prime}),
 \qquad
 \sum_{d\mid n}\Lambda(d)=\log n,
\]

and, for \(\Re s>1\),

\[
 \sum_{n\ge1}\frac{\Lambda(n)}{n^s}
 =-\frac{\zeta'(s)}{\zeta(s)}.
\]

The substantive Lean declarations are in
`14_number_theory/rh_proof/lean/RHProof/OS3.lean:36-61,80-97`.
The zero-free region \(\zeta(s)\ne0\) for \(\Re s\ge1\) is also re-exported
from Mathlib at `RHProof/ZeroFreeRegion.lean:44-64`.

This suggests an alternative arithmetic jump generator with nonnegative
von-Mangoldt rates, rather than imposing FCC geometry on the Brandt chain.
However, one must still specify a finite invariant measure/reversible cutoff,
the mirror rates, and boundary flux before an entropy theorem applies.  The
nonnegative coefficients alone do not prove Weil positivity in the critical
strip.

## 8. Functional equation, de Bruijn flow, and the exact obstruction

The completed-zeta functional equation is genuinely re-exported from Mathlib:

\[
 \Lambda(1-s)=\Lambda(s)
\]

in `14_number_theory/rh_proof/lean/RHProof/FunctionalEquation.lean:32-41`.
The parent proof notes give the actual Pólya kernel and deformation

\[
 \Phi(u)=\sum_{n\ge1}
 (2\pi^2n^4e^{9u/2}-3\pi n^2e^{5u/2})e^{-\pi n^2e^{2u}},
 \qquad
 H_t(z)=\int_0^\infty e^{tu^2}\Phi(u)\cos(zu)\,du
\]

at `14_number_theory/proof_classical_rh.md:2213-2225`, and records the correct
normalization conversion to Rodgers--Tao,
(H_{095}(t,z)=2H_{RT}(4t,2z)), at lines 2311--2333.

The same document contains a decisive registered failure:
for (t>0), (H_t) has no Euler product or explicit prime formula, because
the heat dressing is linear on \(\Xi\) but not on \(\log\Xi\).  The guess
(\Lambda_t(n)=\Lambda(n)e^{t\log^2n}) is false
(`proof_classical_rh.md:2562-2581`).  Thus the formal theta--Poisson and Mellin
rails cannot simply be applied coefficientwise to the de Bruijn family.

This obstruction agrees with the collision audit: graph entropy must control
a local gap barrier through an explicit comparison map.  Similar flow shapes
or common functional equations do not provide that comparison.

## 9. Local Ihara reflection is an alternative, not a global Xi bridge

For

\[
 P_{q,\lambda}(u)=1-\lambda u+qu^2,
\]

there is the exact reciprocity

\[
 P_{q,\lambda}(1/(qu))=(qu^2)^{-1}P_{q,\lambda}(u).
\]

The parent audit derives this at
`14_number_theory/sage/83_reflection_and_positivity.sage:235-256`.  Combined
with the finite Ramanujan bound, it puts the nontrivial roots of each local
Ihara factor on \(|u|=q^{-1/2}\).  The same audit then corrects its own attempted
global inference: local Satake parameters on their circles do not imply GRH
for the global L-function, and the Eisenstein/zeta sector is distinct
(`83_reflection_and_positivity.sage:331-376`).

This gives a second honest arithmetic route: local reversible factors and
their walk counts.  It does not identify their zero ordinates with the zeros
of \(\Xi\).

## 10. Turok/Ward/Krein/four-derivative candidates: precise compatibility

The current primary read note records the four-derivative scalar perfect
square

\[
 \mathcal L_{PS}=-\frac12
   \bigl(\Box\sigma+\lambda\,\partial_\mu\sigma\partial^\mu\sigma\bigr)^2
\]

and its relation to negative-coupling \(O(2)\) \(\phi^4\) via
(\lambda^2=-g/3)
(`Refs/_inbox/2608.12210_READ.md:35-43`).  This scalar \(\phi\) is unrelated by
any proved declaration to Riemann's kernel \(\Phi(u)\).

The gravitational Ward identity in that work protects the perfect-square
form through renormalization and imposes

\[
 Z_3Z_\sigma^{1/2}=Z_4Z_\sigma=1,
 \qquad Z_\sigma=Z_1=Z_2.
\]

See `2608.12210_READ.md:47-74`.  The note honestly scores the framework's row
sum, Eichler symmetry, Atkin--Lehner commutation, and entropy claims as static
arithmetic identities rather than this gravitational renormalization identity
(lines 78--114).  They are candidate analogies, not substitutes for its
hypotheses.

There is an exact mathematical failure for the tempting graph double copy.
Let (H=3I-B).  Weighted self-adjointness makes (H^2) positive semidefinite
in the reciprocal Eichler metric, and the Turok note proposes it as a discrete
four-derivative square (`2608.12210_READ.md:250-269`).  But

\[
 H^2=9I-6B+B^2.
\]

From the literal first three rows of (B),

\[
 B_{02}=0,\qquad (B^2)_{02}=B_{01}B_{12}=2,
\]

so

\[
 (-H^2)_{02}=-2<0.
\]

Therefore (-H^2) is not a Markov generator: it has a negative off-diagonal
rate at a distance-two transition.  Positivity of a quadratic operator and
positivity preservation of a heat generator are different properties.  The
first-order (P-I) remains the valid entropy flow.

Likewise, a Krein form has negative directions (the note reports inertia
((8,7)) as a computation).  It may organize parity sectors, but it cannot be
used as the positive stationary weight \(\pi\) in a relative entropy without
an additional positive-sector reduction.  The simple Lean “double copy”
anchor only proves (2\cdot107=214)
(`lean/Framework/Substrate/CellAmplitudeAnchors.lean:70-73`); it supplies no
operator or entropy identity.

There is, however, a valid amplitude-level square that must be kept distinct
from the matrix product (H^2).  The corpus constructs the real symmetric

\[
 S=D^{-1/2}BD^{1/2}
\]

and numerically checks the unitary (U(t)=e^{-itS}) and Born normalization
(`11_qm_brandt_arithmetic/sage/21_probability_spine_ward.sage:50-82`; the
independent audit and its limitations are at
`11_qm_brandt_arithmetic/CHAPTER_11_AUDIT.md:55-84`).  For (i\ne j), Taylor
expansion gives

\[
 |U(t)_{ij}|^2=t^2S_{ij}^2+O(t^4),
 \qquad S_{ij}^2=B_{ij}B_{ji}.
\]

Consequently the off-diagonal rates

\[
 A_{ij}:=B_{ij}B_{ji}\quad(i\ne j),
 \qquad A_{ii}:=-\sum_{j\ne i}A_{ij}
\]

also have the independently audited shell expression

\[
 A_{ij}=\frac{r_{ij}(2)^2}{4w_iw_j}\qquad(i\ne j).
\]

They form a symmetric Markov generator and therefore satisfy the same entropy
dissipation theorem with uniform stationary weights.  This is a concrete
Born/round-trip candidate, and unlike (-H^2) its off-diagonal signs are
correct.  The corpus does **not** derive a continuous-time semigroup with
generator (A) from the family of unistochastic matrices
((|U(t)_{ij}|^2)): Born probabilities do not compose as a semigroup.  A
measurement, Lindblad, repeated-interaction, or coarse-graining limit and its
physical scale would still have to be proved.  The Chapter 11 text itself
labels “Born rule = round trip” as an identification
(`11_qm_brandt_arithmetic/chapter.md:156-174`) and the audit warns that a
round-trip identity does not derive the probability interpretation
(`CHAPTER_11_AUDIT.md:71-73`).

## Failed or placeholder global bridges

The following names do not close a transfer:

- `lean/Framework/NumberTheory/CohnElkiesWeilBridge.lean:65-74` states the
  LP-to-Weil map as an axiom on `True`; its derived “RH” theorem also concludes
  `True` (lines 93--103).
- `lean/Framework/NumberTheory/LPWeilBridge.lean:41-65` represents the LP
  theorem, equality case, curve RH, log dictionary, and a nonexistent d=32
  CKMRV extension as `axiom ... : True`.
- `lean/Framework/NumberTheory/WeilPositivityCriterion.lean:19-29` represents
  local positivity as `True -> True -> True -> True`.
- The newer `14_number_theory/rh_proof/lean/RHProof/WeilReduction.lean:41-76`
  is logically honest: `WeilPositivity`, `LemmaL`, the Weil equivalence, and
  the CCM implication are typed axioms, and `LemmaL` is explicitly the open
  input.
- `lean/Framework/YangMills/ContinuumLimit.lean:55-94` carries the claimed
  Münch, Perelman, and Serre continuum statements as `axiom ... : True`.  Its
  final proved theorem at lines 112--121 is only the elementary square-root
  gap inequality; it does not use those axioms or prove entropy survives a
  continuum limit.

There is also an exact convention failure in the old numerical entropy
diagnostic.  It evolves the column
(u=e^{-t(I-B/3)}e_{v_0}) and computes unweighted entropy while asserting a
uniform equilibrium
(`experiments/sage/ch04_substrate/236g_munch_W_entropy.sage:25-78,167-198`).
But (B) is only row-regular.  Its zeroth column sums to (2), so for
(v_0=0)

\[
 \left.\frac d{dt}\sum_i u_i(t)\right|_{t=0}
 =-\left(1-\frac23\right)=-\frac13.
\]

The displayed column is not even a probability distribution.  The repaired
version evolves a density with (P-I), uses (f(0)=e_{v_0}/\pi_{v_0}), and
weights entropy by \(\pi_i=6/(83w_i)\).  The old sampled monotonicity is only a
diagnostic and should not be imported into Lean.

## Dimensions that must remain separate

| object | dimension | role |
|---|---:|---|
| FCC nearest-neighbour symbol | 3 spatial | physical cell perturbations |
| four-derivative scalar/QG | 4 spacetime | Ward-protected continuum action |
| E8 root system | rank 8 | configuration/internal lattice moments |
| Hom-lattices (L_{ij}) | rank 4 each | Brandt theta-shell counts |
| (B_2(167)) state space | 15 vertices | reversible finite Markov chain |
| even-unimodular theta theorem | rank 24 | formal Poisson/modular rail |
| Riemann (H_t(z)) | one real zero coordinate plus flow time | target zero dynamics |

No proved declaration identifies any two of these dimensions.  Cut-and-project,
double-copy, Kerr-cell, and horizon/Krein readings may motivate a map, but the
map and the measure/Jacobian it induces must be stated and proved.

## Recommended next concrete lemma after the B167 entropy instance

Do not merely define (r_2(i,j):=2w_jB_{ij}); that is bookkeeping.  Promote
the independently generated norm-shell data to a kernel-checked finite
certificate and prove
the following substantive bridge:

> **`brandtDirichlet_eq_homShellEnergy_167`.**  Regenerate the 225 normalized
> Gram forms (H_{ij}) from script 68's actual right ideals and export them,
> together with enough bounded shell data to define (S_{ij}(2)) as a finite
> enumeration of all (v\in\mathbb Z^4) with the normalized quadratic form
> equal to 2, and let (r_{ij}(2)=|S_{ij}(2)|).  Prove completeness of the
> enumeration, then prove
> \[
> r_{ij}(2)=r_{ji}(2),\qquad
> r_{ij}(2)=2w_jB_{ij},
> \]
> and the corollary
> \[
> \mathcal E_{167}(f,f)=
> \frac1{166}\sum_{i,j}
> \frac{r_{ij}(2)}{w_iw_j}(f_i-f_j)^2.
> \]

Script 68 constructs the positive-definite Gram forms in memory and performs
the external all-225 exact check, but its saved JSON contains only
`r2_matrix`, `ideal_norms`, the aggregate minimum minor, and check results; it
does not serialize the 225 forms or their shell vectors.  The new work must
therefore regenerate and export those data, prove a completeness bound for
the enumeration, and connect the resulting cardinalities to the literal
matrix.  This would turn the strongest computational arithmetic link into a
kernel-checked theorem and expose exactly which theta observable a future
Poisson/Mellin limit must transport.

After that lemma, the one genuinely zeta-specific input remains:

\[
 \boxed{\text{a cutoff-compatible map from these Hom-shell conductances (or a
 von-Mangoldt jump generator) to a local Bregman barrier for the actual
 }H_t\text{ zero gaps}}}
\]

with a uniform **upper** bound on every fixed positive-time core, positive
local weights, mirror zeros, tail convergence, and boundary flux included.
Nothing in the parent corpus proves this input, and no conclusion about RH or
the infinite zero dynamics follows before it is supplied.
