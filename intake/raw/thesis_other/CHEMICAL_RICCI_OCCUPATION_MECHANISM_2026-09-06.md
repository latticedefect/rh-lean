# Chemical potentials, Ricci motion, and occupation dynamics

2026-09-06. This follows the chapter Sage audit and tests the missing occupation step. The physical premise remains that the black-hole packing constitutes spacetime. The finite matrix labels configurations of that substrate; its fifteen rows are not fifteen spacetime dimensions.

## 1. What Hartnoll's chemical potential measures

Hartnoll–Yang §6.1, equations (78)–(80), gives a charged oscillator pair for each prime and each fixed automorphic state:

\[
Z(x,\theta)=\mathrm{Tr}\,x^{N_++N_-}e^{i\theta(N_+-N_-)}
=\frac1{1-2x\cos\theta+x^2},\qquad x=p^{-\beta},\quad\mu=i\theta/\beta.
\]

Its normalized twisted moments are

\[
n_\pm=\frac{xe^{\pm i\theta}}{1-xe^{\pm i\theta}},\quad
N=\frac{2x(\cos\theta-x)}{1-2x\cos\theta+x^2},\quad
Q=\frac{2ix\sin\theta}{1-2x\cos\theta+x^2}.
\]

They are generally complex or signed, not ordinary positive number expectations. This follows directly from the unitary insertion in the trace. The underlying charge sectors have positive untwisted partition functions
\(Z_Q=x^{|Q|}/(1-x^2)\), and

\[
\frac{Z(x,\theta)}{Z(x,0)}=\sum_{Q\in\mathbb Z}
\underbrace{\frac{1-x}{1+x}x^{|Q|}}_{\Pr(Q)}e^{i\theta Q}.
\]

Thus the imaginary chemical potential probes a charge characteristic function. Changing its argument is not, by itself, a law evolving the probabilities \(\Pr(Q)\). The fixed free Hamiltonian and charge commute with both number operators. Hartnoll's §7.3 separately discusses combining automorphic states and their interactions; it does not supply transition rates between the framework's cell configurations.

Source: [Hartnoll–Yang, §§6.1 and 7.3](https://arxiv.org/html/2502.02661v2#S6.SS1). This is a source-based distinction, not a rejection of the imaginary-potential formalism: twisted traces are meaningful interference observables.

## 2. The exact response when Ricci moves the eigenvalues

For the declared weight-two continuation, let \(x=\sqrt2 u\) and \(\lambda=2\sqrt2\cos\theta\). Then

\[
N(\lambda,u)=\frac{u\lambda-4u^2}{1-u\lambda+2u^2},\qquad
\dot N=\frac{u(1-2u^2)}{(1-u\lambda+2u^2)^2}\dot\lambda
\]

at fixed \(u\). The previous exact Ricci tangent gives
\(\dot\lambda_\pm=2(\lambda_\pm+3)/[9(2\lambda_\pm+1)]\).
At the illustrative \(u=1/10\), with \(\beta=-\log(\sqrt2/10)/\log2\), the new Sage test obtains:

| initial eigenvalue | twisted total number | Ricci derivative |
|---|---:|---:|
| \(-\varphi\) | −0.170758858087 | −0.009636857837 |
| \(1/\varphi\) | 0.022754619302 | 0.038378849375 |

These are computation-grade responses, not population-transfer probabilities. The script checks rational-function identities, exact golden-field values, direct truncated Fock sums, and finite differences of the phase response at 200-bit precision. All 33 checks pass.

For completeness, the single local free energy has
\(\partial_\theta F=2x\sin\theta/[\beta(1-2x\cos\theta+x^2)]>0\)
for \(0<\theta<\pi\), \(0<x<1\). Neither golden phase is an unconstrained stationary point of this one-factor free energy. Automorphic phases are globally constrained, so this is not a theorem excluding constrained multi-prime equilibria.

## 3. Actual Born transfer requires the eigenvectors too

In the normalized Ricci model \(T=3P\), put \(G=\mathrm{diag}(\pi)\) and
\(S=G^{1/2}TG^{-1/2}\). The derivative is

\[
\dot S=G^{1/2}\left(\dot T+\tfrac12[\mathrm{diag}(\dot\pi/\pi),T]\right)G^{-1/2}.
\]

The exact commutator \([S,\dot S]\) has rank 14. Ricci motion rotates eigenvectors as well as changing eigenvalues. For the golden block the correctly symmetrized tangent is

\[
S_g=\begin{pmatrix}0&1\\1&-1\end{pmatrix},\qquad
\dot S_g=\begin{pmatrix}0&1/3\\1/3&2/9\end{pmatrix}.
\]

Exact projectors give
\(|\langle -|\dot S|+\rangle|^2=5/81\), hence the instantaneous eigenbasis connection satisfies
\(|\langle -|\dot +\rangle|=1/9\).

**Conditional dynamical statement:** adopting the norm-compatible unitary transport already used in the finite framework, write \(c_a\) in the instantaneous orthonormal eigenbasis. For \(H=3I-S\),

\[
\dot c_a=-i(3-\lambda_a)c_a-\sum_b\mathcal A_{ab}c_b,
\quad \mathcal A_{ab}=\langle a|\dot b\rangle,
\quad\dot p_a=-2\operatorname{Re}\sum_b c_a^*\mathcal A_{ab}c_b.
\]

A diagonal initial density has zero first-order occupation change. A chosen equal coherent golden superposition has \(|\dot p_-|=1/9\), with the opposite rate in its partner. Independent finite differences of the full initial Ricci weight tangent reproduce that rate and the pure-state leakage coefficient \(1/81\). Sixteen checks pass.

The golden projector remains fixed and commutes with this evolution. Consequently, this **one-particle** evolution conserves total golden-sector probability. That does not prohibit creation of pairs of golden quanta in a Fock-space scalar realization: two odd quanta have even total parity.

## 4. The scalar route to pair production

Chapter 4 receipt 46 already reads the two-derivative eigenvalue as \(\omega_a^2=3-\lambda_a\). A concrete occupation model follows if this is realized by a canonical scalar oscillator, with the Ricci parameter adopted as its evolution clock:

\[
\widehat H_a=\tfrac12(\widehat p_a^2+\omega_a(\rho)^2\widehat q_a^2),\qquad
\widehat a_a=\frac{\sqrt{\omega_a}\widehat q_a+i\widehat p_a/\sqrt{\omega_a}}{\sqrt2}.
\]

Differentiation using Hamilton's operator equations gives

\[
\dot{\widehat a}_a=-i\omega_a\widehat a_a+\gamma_a\widehat a_a^\dagger,
\qquad
\boxed{\gamma_a=\frac{\dot\omega_a}{2\omega_a}
=-\frac{\dot\lambda_a}{4(3-\lambda_a)}
=\frac{\sqrt2\sin\theta_a\,\dot\theta_a}{2(3-2\sqrt2\cos\theta_a)}}.
\]

The creation-operator term is the mechanism: a changing substrate stiffness squeezes the instantaneous oscillator vacuum. In a single isolated channel, with \(n=\langle a^\dagger a\rangle\), \(m=\langle aa\rangle\),

\[
\dot n=2\gamma\operatorname{Re}m,\qquad
\dot m=-2i\omega m+\gamma(2n+1).
\]

An initial vacuum has \(\dot n(0)=0\), but \(\ddot n(0)=2\gamma(0)^2\). Occupation is produced at second order, without inserting a thermal bath or an initial coherent amplitude. At the golden starting values,
\(\gamma_-=0.007435030076\) and \(\gamma_+=-0.037738060379\).

The actual golden block also rotates, so a complete two-mode calculation includes cross-mode pair production. In its instantaneous stiffness eigenbasis, \(K=3I-S_g\),

\[
C_{ab}=\frac{\langle a|\dot K|b\rangle}
{2\sqrt{\omega_a\omega_b}(\omega_a+\omega_b)},\quad
C_{aa}=\gamma_a,\quad
n_a(\rho)=\left(\sum_b|C_{ab}|^2\right)\rho^2+O(\rho^3).
\]

Here
\(|C_{-+}|^2=5/[324\sqrt{11}(7+2\sqrt{11})]\).

The numerical two-mode test evolves the canonical covariance matrix using the local stiffness tangent \(K(\rho)=K(0)+\rho\dot K(0)\). The predicted initial-vacuum occupations are

\[
n_+(\rho)=0.001765455683\,\rho^2+O(\rho^3),\qquad
n_-(\rho)=0.000396574154\,\rho^2+O(\rho^3).
\]

For endpoints \(0.01,0.005,0.0025\), the numerically evolved ratios \(n_a/\rho^2\) converge toward these values. At \(0.0025\) they are 0.001766543973 and 0.000396320951. The test also checks symplecticity and the vacuum covariance determinant. This is a 160-bit numerical integration of the **linearized stiffness model**, not an interval-validated trajectory or a new integration of the full graph Ricci flow.

A finite Fock-space check confirms that the quadratic pair generator commutes with number parity but not with number, and has a nonzero vacuum-to-two-quanta matrix element. Thus symmetry-preserving pair production supplies an occupation mechanism that one-particle sector transport would miss.

**Selection control:** the same diagonal coefficient is nonzero for the other changing non-photon modes. The largest positive wild eigenvalue, 2.63932667949, gives \(\gamma^2=0.008529396492\), compared with 0.001424161201 for the positive golden mode's diagonal channel. This mechanism does not uniquely favor golden excitations. The comparison is of diagonal production channels only; the moving photon zero mode and a full fourteen-mode canonical reduction are not solved here.

This is a **conditional finite scalar model**, not a derivation from Hartnoll alone. Hartnoll's prime oscillators have fixed frequencies \(\log p\); the changing frequencies here come from the chapter's Brandt scalar identification. It also does not quantize the full four-derivative Turok action. Changing-frequency vacuum squeezing is standard; see [Martínez-Tibaduiza, Pires and Farina](https://arxiv.org/abs/2010.08081) and [Bernardo, equations (1)–(11)](https://link.springer.com/article/10.1140/epjc/s10052-021-09781-7).

The geometry is prescribed in these tests. Its response to the produced excitations, the physical relation between Ricci parameter and time, and a derivation of the canonical oscillator action from interacting higher-dimensional black-hole cells have not been obtained. Positive production in golden modes is also not proof of preferential golden selection; other changing modes must be checked.

## Receipts

- [Twisted occupations and Ricci response](experiments/sage/hartnoll_occupation_ricci_test.sage), [JSON](experiments/sage/_out/hartnoll_occupation_ricci_test.json).
- [Eigenbasis/Born transfer](experiments/sage/ricci_eigenbasis_population_test.sage), [JSON](experiments/sage/_out/ricci_eigenbasis_population_test.json).

- [Scalar pair production and selection control](experiments/sage/ricci_scalar_pair_production_test.sage), [JSON](experiments/sage/_out/ricci_scalar_pair_production_test.json), [log](experiments/sage/_out/ricci_scalar_pair_production_test.log).

Verification total: 33 twisted-response checks, 16 eigenbasis-transfer checks, and 52 scalar-production checks passed. The scalar receipt includes the SHA-256 of its upstream Ricci data and exactly verifies the golden restriction of the full 15-state tangent. These counts include algebraic and numerical checks; they are not a count of independent physical predictions.
