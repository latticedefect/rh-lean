# Spectral-triple assembly — 2026-09-12

## Correction

The earlier version of this note made the wrong diagnosis. It treated two
deliberate separations as failed identifications and then called the
analytic--arithmetic bridge missing. The corpus already contains that bridge at
the quadratic-form level:

- the log-scale dilation/translation representation;
- the exact von Mangoldt--photon convolution law;
- the exact prime-plus-archimedean weighted jump energy;
- the exact Pólya probability measure and variance correction;
- the finite real Brandt spectral triple and its commuting golden/Fricke
  involution.

What is not proved is the sharp global spectral-gap estimate for that assembled
form, nor a norm-controlled theorem identifying a Brandt tower with the whole
log-scale form. Those are estimates on an existing assembly, not a missing
dictionary.

## 1. The exact form-level Dirac assembly

For a positive ground state \(\phi\), define the shift differential

\[
(d_u f)(w)=\sqrt{\phi(w)\phi(w+u)}\,[f(w+u)-f(w)].
\]

Then

\[
\|d_u f\|_{L^2(dw)}^2
=\int_{\mathbb R}\phi(w)\phi(w+u)(f(w+u)-f(w))^2\,dw
=\operatorname{weightedJump}(\phi,f,u).
\]

This is precisely the translated square defined in
`lean_rh_final/RHClose/WeightedJumpIdentity.lean:41-43`. The accepted weighted
Weil module forms the two orthogonal edge sectors

\[
\begin{aligned}
\|d_{\infty}f\|^2
  &=\sum_{m\ge0}\int_0^\infty e^{-(2m+1/2)u}\|d_uf\|^2\,du,\\
\|d_{\mathbb P,x}f\|^2
  &=\sum_{n\le x}\frac{\Lambda(n)}{\sqrt n}
       \|d_{\log n}f\|^2.
\end{aligned}
\]

These are not new definitions: they are `weightedLevyEnergy` and
`weightedPrimeEnergy` at
`lean_rh_final/RHClose/WeightedWeilIdentity.lean:30-42`. Their summability and
the exact compact-window identity are proved at `:95-141`, and their
nonnegativity is proved at `:143-167`.

Consequently, on the window core one can assemble the incidence operator

\[
d_{\mathrm W}=d_\infty\oplus d_{\mathbb P},\qquad
\mathscr D_{\mathrm W}=
\begin{pmatrix}0&d_{\mathrm W}^{*}\\d_{\mathrm W}&0\end{pmatrix},
\]

with

\[
\|d_{\mathrm W}f\|^2
=D_\phi(f)
=\operatorname{weightedLevyEnergy}(\phi,f)
 +\operatorname{weightedPrimeEnergy}(\phi,f).
\]

The displayed block operator is the canonical Dirac operator associated to the
proved quadratic form. The scalar identity and form-domain summability are
theorem-grade in Lean. Closability, the completed operator domain, compact
resolvent, and bounded-commutator axioms have not been packaged in Lean, so this
last operator sentence is an operator-theoretic assembly of the proved form,
not yet a formalized infinite spectral triple.

## 2. Pólya supplies the exact pole term

Specialize to the actual Pólya kernel \(\Phi\). The density

\[
d\nu(w)=4\cosh(w/2)\Phi(w)\,dw
\]

is proved to have total mass one in
`lean_rh_final/RHClose/PolyaProbability.lean:23-30,90-122`. For every smooth
even compact window, the pole correction is exactly its variance:

\[
\operatorname{Var}_{\nu}(f)
=\operatorname{polyaVarianceCorrection}(f),
\]

proved at `PolyaProbability.lean:181-215`.

The full cutoff limits have already been taken. The exact identity is

\[
W_x(\Phi f)
=D_\Phi(f)-\frac18\operatorname{Var}_{\nu}(f),
\]

proved in
`lean_rh_final/RHClose/PolyaWeightedIdentity.lean:34-60`. Thus the pole is a
separate centered variance leg. It was a category error to demand that it equal
the photon eigenvalue of a Brandt adjacency.

This is also where the RH boundary becomes exact:

\[
D_\Phi(f)\ge\frac18\operatorname{Var}_{\nu}(f)
\quad\text{for every window }f
\quad\Longleftrightarrow\quad \mathrm{RH}.
\]

The proposition `PolyaGap` and the equivalence `polyaGap_iff_rh` are at
`PolyaWeightedIdentity.lean:100-119`. `PolyaGap` is defined there, not proved.

The theta/oscillator component is present too. The exact Casimir identity

\[
2\Phi=-\frac12\left(-\partial_w^2+\frac14\right)K
      =-\frac12A^\dagger A K
\]

is proved in `lean_rh_final/RHClose/PolyaCasimir.lean:104-128`. This supplies
the ground state used by the weighted Dirac form; it does not by itself prove
the \(1/8\) Poincaré estimate.

## 3. The arithmetic representation is already wired

Riemann's E-map is defined by

\[
E(f)(u)=\sqrt u\sum_{n\ge1}f(nu)
\]

and exactly intertwines every positive dilation:

\[
E(f(\lambda\,\cdot))(u)=\lambda^{-1/2}E(f)(\lambda u).
\]

See `lean_rh_final/RiemannHypothesis/EMap.lean:52-84`. After
\(w=\log u\), dilation by \(n\) is translation by \(\log n\), exactly the
shifts appearing in \(d_{\mathbb P}\). The function-level packaging is already
in `RiemannHypothesis/InvarianceProposition.lean:69-81`, and the
multiplicative-to-additive logarithmic dictionary is at `:122-138`.

On the arithmetic side, the photon row sums and the prime weights obey

\[
\Lambda*\sigma_1=\log*\operatorname{id},
\]

proved in `lean_rh_final/RiemannHypothesis/CombBridge.lean:20-30`. This says the
von Mangoldt comb is determined by the same \(\sigma_1\) carried by the Brandt
photon line. It is an exact convolution identity, not a positivity-preserving
identification of two Hilbert spaces.

These statements put the same Hecke/dilation index \(n\), the same logarithmic
step \(\log n\), and the same coefficient \(\Lambda(n)/\sqrt n\) into the
weighted prime Dirac sector. That is the analytic--arithmetic bridge I had
overlooked.

## 4. The repaired Brandt triple and the golden involution

Chapter 5 already constructs the finite real graph triple

\[
(\mathcal A_B,\mathcal K,\mathscr D_B,\gamma_B,J_B),\qquad
\mathscr D_B^2|_{\mathcal H_V}=3I-B_2(167).
\]

The incidence differential and Dirac square are given in
`../05_brandt_hamiltonian/chapter.md:3280-3308`; the represented algebra and
spectral-triple axioms are at `:3310-3353`. Receipt
`../05_brandt_hamiltonian/sage/34_brandt_oriented_real_triple.sage:29-175`
checks the finite construction exactly.

The golden involution has its own correct role:

\[
[U_W,\mathscr D_B]=[U_W,\gamma_B]=[U_W,J_B]=0,
\qquad
\ker(W_{167}+1)=\ker(B_2^2+B_2-I).
\]

This is proved computationally exactly in Chapter 5 at `:3372-3390` and in
`sage/36_atkin_lehner_symmetry_of_real_triple.sage:59-104`. Therefore
\(W_{167}\) is a commuting arithmetic symmetry selecting the two-dimensional
golden sector. It is neither \(J_B\) nor the grading.

Receipt `sage/343_spectral_triple_reentry.sage` now extends the finite incidence
construction from \(B_2\) to the supported prime-power Hecke sum

\[
K_{g,13}=\sum_{n<13}\frac{\Lambda(n)}{\sqrt n}A_g(\log n)
          (\sigma_1(n)I-B_n(167))=d_{g,13}^{*}d_{g,13}.
\]

For \(n=2,3,4,5,7,8,9,11\), every \(B_n\) has photon eigenvalue
\(\sigma_1(n)\), is reversible, and commutes with \(W_{167}\). The aggregate
has a one-dimensional photon kernel, first positive eigenvalue
\(16.21120918\), and an invariant two-dimensional golden sector. This is a
finite Brandt representation of the same prime-power ledger. It is not claimed
to be isometric to the log-scale Pólya jump representation. The per-term checks
are recorded at `sage/_out/343_spectral_triple_reentry.log:6-21`; the aggregate
factorization, spectrum, and golden-sector residual are at `:23-34`.

## 5. Why the two former “failures” are consistency checks

At the receipt-343 cutoff,

\[
2M_0^2=14.92026146,
\qquad
2\sum_n c_n\sigma_1(n)=40.57913106.
\]

Their inequality is expected: the first belongs to the centered variance/pole
leg, while the second is the eigenvalue of an arithmetic adjacency before its
photon is killed by \(\sigma_1I-B_n\). The numerical comparison is recorded at
`sage/_out/343_spectral_triple_reentry.log:36-46`.

Likewise, the CCM reversal signature \((8,7)\) and Brandt signature \((13,2)\)
need not agree. The product/direct-sum architecture retains separate gradings
and lifts \(W_{167}\) as a commuting symmetry. Chapter 5 already uses this
standard product logic at
`../05_brandt_hamiltonian/spectral_triple_propagation_2026-09-12.md:55-78`.

## 6. What the older comparison receipts really add

The older inverse-compression receipt
`../experiments/sage/ch14_number_theory/070b_positivity_transport.sage:74-143`
constructs the archimedean operator as a \(q\to1\) limit of discrete shift
ledgers. Its saved output reaches relative operator error
\(1.51\times10^{-3}\) at \(q=1.01\). This is useful numerical support for the
continuous edge sector, but the receipt itself leaves the jointly coupled
Brandt-level/real-\(q\) family open.

The older graph-square sampler
`../experiments/sage/ch14_number_theory/094_form_dictionary.sage:1-28,118-149`
must not be used as if it proved that coupling. Its raw output has correlation
\(0.7168\), relative Frobenius discrepancy \(0.6973\), and nonmonotone
soft/generic ratios. The audit at
`lean_rh_final/RHClose/verification/September06ExistingComparisonReuse.md:29-68`
records the correction. The harness is reusable; its advertised convergence is
not established.

## 7. The combined conclusion

The pieces now line up as

\[
\boxed{
\begin{array}{c}
\text{E-map dilation }\leftrightarrow\text{ log translation}\\
\Lambda*\sigma_1=\log*\mathrm{id}\\
\Downarrow\\
D_\Phi(f)=\|d_\infty f\|^2+\|d_{\mathbb P}f\|^2\\
W_x(\Phi f)=D_\Phi(f)-\tfrac18\operatorname{Var}_\nu(f)\\
\Downarrow\\
\text{Brandt Hecke representations with commuting }W_{167}
\end{array}}
\]

So the spectral-triple work does contribute directly to the RH program: it
organizes the exact Weil form as a Dirac/Dirichlet energy with a single sharp
variance subtraction, while the Brandt triple supplies finite arithmetic
representations and the golden symmetry sector.

It does **not** prove RH. The exact remaining statement on this route is the
sharp global estimate

\[
\boxed{D_\Phi(f)\ge\frac18\operatorname{Var}_{\nu}(f)}
\]

for every required even window. A Brandt-tower route would need a
norm-controlled representation theorem strong enough to transfer its finite
spectral gaps to this exact form. A Connes--Hurwitz route would instead need the
actual minimizer's simple-even property and locally uniform convergence; the
source itself states those missing steps at
`../Refs/_inbox/ccm2025_zeta_spectral_triples.md:1120-1140`, while the local
interior-residual decomposition and its present measured rate are recorded in
`notes/W4_minimizer_xi_rate_2026-09-02.md:71-111,190-248`.

The corrected target is therefore an estimate on the assembled operator—not
another bridge construction and not an identification of the two involutions.
