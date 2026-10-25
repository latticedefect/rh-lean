# Section 2 — Calculation results and remaining questions

This check addresses the finite operator, its two involutions, probability and the proposed kinetic square in section 2 of the letter. It does not extend the gravitational-flow calculations in section 3. The letter itself has not been changed during this calculation pass.

## Results at a glance

| Question | Result | Receipt |
|:--|:--|:--|
| Signature and joint parity table | Certified by exact rational congruence | [165](165_section2_exact_signature.md) |
| Zero mode, golden kinetic trace and gap | Exact certificates and rational root enclosures | [165](165_section2_exact_signature.md) |
| Observable commuting with ghost parity but not the generator | Explicit construction on the actual Brandt space | [166](166_section2_ghost_observable.md) |
| Positive, normalized transition probabilities | Explicit finite example and negative control | [166](166_section2_ghost_observable.md) |
| Nonzero null remainder for weak ghost symmetry | Exact algebraic example | [166](166_section2_ghost_observable.md) |
| Distinction between adjacency, Hamiltonian and kinetic square | Operator identities checked | [167](167_section2_generators_cpt_kinetic.md) |
| Antiunitary extension of sheet parity | Algebraic candidate checked; physical CPT remains an identification | [167](167_section2_generators_cpt_kinetic.md) |
| Four-derivative interpretation | Finite inverse identities established; spacetime interpretation remains open | [167](167_section2_generators_cpt_kinetic.md) |

## 1. The finite signature question is resolved

**[Computation, exact]** The signature is $(8,7,0)$: the indefinite form is nondegenerate, although nonzero null vectors exist. The joint dimensions are exactly

| Metric sign | $U$-even | $U$-odd |
|:--|--:|--:|
| Positive | 7 | 1 |
| Negative | 6 | 1 |

This no longer rests on a floating-point sign threshold. Receipt 165 prints rational congruence matrices and checks the matrix identities exactly. It also verifies the inverse-automorphism-weight metric, the commuting Hecke involution and the equality of the odd space with the golden quadratic sector.

Both $H$ and $H^2$ have a single zero mode, with kernel spanned by the constant vector. The golden restriction is represented by

$$
H_{\mathrm{golden}}=
\begin{pmatrix}3&1\\1&4\end{pmatrix},
\qquad
(H^2)_{\mathrm{golden}}=
\begin{pmatrix}10&7\\7&17\end{pmatrix},
$$

so its trace is exactly 27. Rational Sturm isolation gives

$$
\frac{11817}{32768}<\operatorname{gap}(H)<\frac{2955}{8192}.
$$

The displayed numerical value is approximately $0.360673320509$; the corresponding squared gap is approximately $0.130085244127$. These are dimensionless finite gaps, not a derived physical mass scale.

The Galois-group result from notebook 09 and root-number identification from the earlier arithmetic checks were not independently recomputed in this pass.

## 2. A nontrivial probability example now exists

**[Computation, exact algebraic]** Receipt 166 uses the constant mode and the two golden eigenvectors of the actual fifteen-dimensional operator. They are normalized in the indefinite metric, giving a supported three-dimensional form $\operatorname{diag}(1,1,-1)$. The formulas specify the embedding back into the full Brandt space.

Within the positive two-dimensional subspace, a self-adjoint exchange observable commutes with $J$ but not with the generator. Its trace-square is 2, explicitly a weight rather than a normalized probability.

A separate pseudo-unitary rotation supplies a genuine finite projected transition with a rank-one input. Its complete outgoing weights are

$$
\left(\frac{16}{25},\frac{9}{25},0,0\right),
\qquad
\sum_{\mathrm{out}}p_{\mathrm{out}}=1.
$$

The off-diagonal transition has probability $9/25$, commutes with ghost parity and does not commute with the generator. All probabilities use the indefinite adjoint, not the Euclidean conjugate transpose.

There is also an example using the existing free evolution, rather than the chosen rotation. Preparing and measuring the positive superpositions of the constant and positive golden modes gives complementary probabilities $\sin^2((3-1/\varphi)t/2)$ and $\cos^2((3-1/\varphi)t/2)$. An exact relative-phase check gives probability $1/2$. The open issue is the physical selection of these preparations and measurements, not the existence of a nontrivial finite probability calculation.

The negative control matters: a pseudo-unitary boost mixing opposite metric signs gives outgoing weights $(25/16,0,-9/16,0)$. They still sum to one but are not positive. Conservation alone therefore does not establish positivity.

The receipt also constructs a nonzero null, orthogonal remainder. Adding it to the positive transition preserves trace weight $9/25$ while breaking strong ghost symmetry. This verifies the weak-symmetry algebraic condition; that added operator has not been identified with a physical scattering process.

**What changes in section 2:** existence of a nontrivial finite ghost-symmetric observable is no longer the open question. The remaining question is whether an interaction and a physical measurement prescription select the admissible class. The chosen rotation and projections are constructions, not a derived interaction.

## 3. The generator convention can be stated consistently

Use $H=3I-B$ in Brandt coordinates and $h=3I-S$ in orthonormal coordinates. Then $h$ is nonnegative, with one zero mode, whereas $S$ has eight positive and seven negative eigenvalues. For the corresponding unitary groups,

$$
V_h(t)=e^{-3it}V_S(-t).
$$

Thus moving from $S$ to $h$ changes the energy origin and time orientation; it does not destroy the preserved forms or the parity commutators. In contrast, $h^2$ is not affine in $h$ on the full state space, and using it as a time generator would change the dynamics. A kinetic square and a Hamiltonian must not be silently identified.

**Recommended convention for the letter:** reserve $H$/$h$ for the proposed nonnegative Hamiltonian and describe $h^2$ as the proposed kinetic square. Treat the earlier $e^{-itS}$ calculation as a unitary spectral construction, rather than independently identifying it as physical time evolution.

## 4. CPT and the four-derivative field remain physical questions

**[Theorem, checked finite realization]** With real sheet involution $U$ and coordinate conjugation $\mathcal K$, the antiunitary candidate $\Theta=U\mathcal K$ obeys $\Theta^2=I$, preserves the generators and reverses their unitary evolution. This is more structure than the linear involution $U$ alone, but it does not specify the action of physical CPT on spacetime, spin and local fields.

The kinetic distinction is equally explicit:

$$
(zI-h^2)^{-1}
\quad\text{and}\quad
(h+\mu I)^{-2}
$$

are different families. The first has simple spectral poles in $z$; the second has double poles in $\mu$. The constant mode contributes $P_0/z$ and $P_0/\mu^2$, respectively. Receipt 167 checks their actual-matrix identities and the zero-mode-projected inverses. In raw coordinates these are weighted-metric/group inverses, not ordinary Euclidean Moore–Penrose inverses.

Neither identity by itself identifies the parameter with Lorentzian momentum or supplies the scalar field's causal prescription, local degrees of freedom or continuum limit. The finite calculation supports a precise candidate; the spacetime map remains to be constructed.

## Reproduction and validation

From this notebook directory:

~~~sh
bash run_section2_checks.sh
~~~

The runner uses Sage from PATH (or SAGE_BIN), provides a writable temporary DOT_SAGE unless one is supplied, and stops if any receipt fails. It writes fresh verification outputs under _out/section2_verified/, preserving the agents' original execution histories in _out/. The individual companion notes distinguish exact rational/algebraic assertions from numerical checks of matrix exponentials.

These are Sage certificates and explicit constructions, not Lean-certified results. The new exact table and observable artifacts are candidates for later formal attestation; no new Lean proof or field-theory derivation is claimed.
