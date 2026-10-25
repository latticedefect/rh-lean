# A signed Fricke square completion: derivation and failed prime-only test

12 September 2026. This was a specific new trial of the whole-wave
interference mechanism. The candidate was tested before adding any Lean
interface. The finite parity identities are valid; the proposed universal
prime-only identification is impossible, as proved in section 3. This does
not refute RH or a completion acting on the full archimedean/arithmetic
carrier. No Lean build was run.

## 1. The precise swing

For a prime level P, take the entire weight-two cusp eigenbasis, including
both parities. Use a_1-normalized forms and

\[
\lambda_\psi(n)=a_\psi(n)/\sqrt n,\qquad
\omega_\psi=\frac{1}{4\pi\langle\psi,\psi\rangle_{\rm Pet}},
\qquad\epsilon_\psi=a_\psi(P)\in\{+1,-1\}.
\]

Epsilon is the Brandt sign; in these weight-two conventions it is the
negative of the modular Fricke eigenvalue. The harmonic normalization
agrees with equations (1.4)--(1.5) of
[Barrett et al., One-level density for holomorphic cusp forms of arbitrary level](https://arxiv.org/pdf/1604.03224).

For the centered literal Pólya jump vectors D_a from the previous note, put

\[
A_\psi(f)=\sum_{n\in S}\lambda_\psi(n)
\sqrt{\Lambda(n)/\sqrt n}\,D_{\log n}f,
\]

\[
Q_P(f)=\sum_\psi\omega_\psi\|A_\psi(f)\|^2,\qquad
T_P(f)=\sum_\psi\omega_\psi\epsilon_\psi\|A_\psi(f)\|^2.
\]

These are the ordinary and signed full-wave pairings. With
\(Q_P^\pm=\sum_{\epsilon_\psi=\pm1}\omega_\psi\|A_\psi\|^2\),

\[
Q_P=Q_P^++Q_P^-,\quad T_P=Q_P^+-Q_P^-,\quad
Q_P+T_P=2Q_P^+\ge0,\quad |T_P|\le Q_P.
\tag{1}
\]

The proposed identification was

\[
Q_P(f)\longrightarrow\mathcal D_{\rm prime}(f),\qquad
T_P(f)\longrightarrow
\mathcal D_{\rm arch}(f)-\tfrac18\operatorname{Var}_\nu(f).
\tag{2}
\]

If both held, (1) would give
\(\mathcal D_\Phi(f)-\operatorname{Var}_\nu(f)/8
=\lim_P2Q_P^+(f)\ge0\). Thus this trial had an explicit arithmetic
quantity to calculate; it was not an assumed lower frame bound.

However, (1) would also impose the additional upper bound

\[
\left|\mathcal D_{\rm arch}(f)-\tfrac18\operatorname{Var}_\nu(f)\right|
\le\mathcal D_{\rm prime}(f).
\tag{3}
\]

That extra implication is fatal to (2).

## 2. The signed kernel really is arithmetic

Write \(G_P(m,n)=\sum_\psi\omega_\psi\lambda_\psi(m)\lambda_\psi(n)\).
For P not dividing n, the ramified coefficient relation gives
\(\lambda_\psi(Pn)=\epsilon_\psi\lambda_\psi(n)/\sqrt P\). Hence

\[
\boxed{F_P(m,n):=\sum_\psi\omega_\psi\epsilon_\psi
\lambda_\psi(m)\lambda_\psi(n)=\sqrt P\,G_P(m,Pn).}
\tag{4}
\]

The signed window form is its contraction against the actual cross-window
Gram matrix. This keeps all cross terms.

[Le Fourn, Proposition 3](https://arxiv.org/pdf/1506.08723) gives a
Petersson formula restricted to an Atkin--Lehner eigenspace. At prime level,
converting its modular sign to the Brandt sign yields

\[
F_P(m,n)=2\pi\sum_{\substack{c\ge1\\(c,P)=1}}
\frac{S(m,n\overline P;c)}{c\sqrt P}
J_1\!\left(\frac{4\pi\sqrt{mn}}{c\sqrt P}\right).
\tag{5}
\]

Here the inverse of P is taken modulo c. Formula (5) is a published
restricted trace identity, not new mathematics established by this note.
Its sign conversion agrees with (4).

## 3. A rigorous high-frequency test rules out (2)

Choose a nonzero real smooth even bump b of compact support with b=1 on
[-2r,2r], where r>0. Let \(f_k(w)=b(w)\cos(kw)\). All f_k belong to the
same compact even-window class.

First, variance is uniformly bounded:

\[
0\le\operatorname{Var}_\nu(f_k)\le\int b^2d\nu\le\|b\|_\infty^2.
\]

Second, prime energy is uniformly bounded. With
\(C(a)=\int\Phi(w)\Phi(w+a)dw\),

\[
\mathcal D_{\rm prime}(f_k)
\le4\|b\|_\infty^2\sum_n\frac{\Lambda(n)}{\sqrt n}C(\log n)<\infty,
\tag{6}
\]

independently of k. To justify the sum, the Pólya kernel has integrable
super-exponential tails and is bounded. Split the convolution integral
according to |w|>=a/2 or |w+a|>=a/2. For every A>0, the bound
\(\Phi(v)\le C_Ae^{-2A|v|}\) gives \(C(a)\le C'_Ae^{-Aa}\).
Using A=2 and \(\Lambda(n)\le\log n\) proves convergence of (6).

Third, archimedean energy grows at least logarithmically. Set
\(m=\min_{[-2r,2r]}\Phi>0\). For 0<u<r and w in [-r,r], the bump is
one at w and w+u, so

\[
[f_k(w+u)-f_k(w)]^2
=4\sin^2(ku/2)\sin^2(k(w+u/2)).
\]

The integral of the last sine square over [-r,r] is at least
\(r-1/(2k)\ge r/2\) for k>=1/r. Therefore

\[
\|D_uf_k\|^2=\|d_uf_k\|^2
\ge2rm^2\sin^2(ku/2).
\]

Also \(e^{-u/2}/(1-e^{-2u})\ge e^{-r/2}/(2u)\). It follows that

\[
\mathcal D_{\rm arch}(f_k)
\ge rm^2e^{-r/2}\int_0^r\frac{\sin^2(ku/2)}u\,du
=\frac{rm^2e^{-r/2}}2\log k+O(1)\longrightarrow\infty.
\tag{7}
\]

For completeness, after v=ku the integral is
\(\int_0^{kr}(1-\cos v)/(2v)dv\). Split at v=1; integration by parts
bounds \(\int_1^R\cos(v)/v\,dv\) uniformly, proving the stated asymptotic.

Thus the left side of (3) is unbounded in k while its right side is bounded.
This contradicts (3). Consequently no family of contractions/involutions
whose carrier norm converges to prime energy alone can satisfy (2) on all
the required windows. This argument is independent of any numerical
receipt, level selection, golden restriction, or choice of overall Fricke
sign. It does not show that the combined full-energy form is negative.

## 4. Small full-cusp computation

The new Sage script computes every weight-two cusp eigenform at levels 23
and 67, including both Brandt parities, not just the golden subspace. Their
dimensions are checked as 2 and 5. It uses prime-power support
S={2,3,4,5,7,8,9,11,13,16}. The relations a_(Pn)=a_P a_n are checked
exactly in PARI for all ten teeth in each of four Galois orbits. Petersson
norms are numerical at 40-digit working precision, with PARI's factor
1/(P+1) removed before constructing the harmonic weights.

The window test contracts the resulting ordinary and signed kernels with
the centered Pólya jump vectors. Both parity decompositions in (1) and
|T_P|<=Q_P are checked numerically. Two window meshes differ by less than
1.70e-15 in Q_P and T_P. No rigorous numerical error certificate is claimed.

For two representative windows at P=67, all numbers divided by V/8:

| Window (R,k) | Q_67 | T_67 | Required arch minus variance |
|---|---:|---:|---:|
| (0.7,0) | 0.224785360 | 0.078577540 | -0.227117289 |
| (1.4,12) | 0.059167560 | 0.023157644 | 0.352860638 |

These finite discrepancies alone would not disprove a limiting identity.
Section 3 is what rules out the universal candidate. A larger level-167
Petersson computation was stopped after this mathematical conclusion made
it unnecessary; only the two completed full-cusp levels are in the receipt.

Files: `sage/fricke_full_cusp_pairing_2026_09_12.sage`,
`sage/fricke_signed_window_test_2026_09_12.py`, and their matching `_out`
JSON files. No active Sol file was edited.

## 5. What a genuine full-wave completion would have to do

There is a canonical carrier for the entire existing energy:

\[
\mathcal A f=
\left(\sqrt{k(u)}D_uf(t),\
\{\sqrt{\beta_n}D_{\log n}f(t)\}_n\right)
\in L^2(du\,dt)\oplus\bigoplus_nL^2(dt),
\]

where k and beta are the fixed coefficients in the preceding note. Its
norm square is exactly \(\mathcal D_\Phi(f)\), with no fitted weights.
An arithmetic, self-adjoint isometric involution J on this full carrier
would give

\[
\mathcal D_\Phi(f)-\tfrac18\operatorname{Var}_\nu(f)
=2\|P_+\mathcal A f\|^2
\quad\text{if}\quad
\langle\mathcal A f,J\mathcal A f\rangle
=-\tfrac18\operatorname{Var}_\nu(f),
\quad P_+=(I+J)/2.
\tag{8}
\]

The implication is elementary: 2||P_+v||²=||v||²+<v,Jv>. But the last
pairing identity, together with the arithmetic construction of J, is
unproved. Giving that identity a name or constructing a dilation after
assuming the desired gap would not advance RH.

The common midpoint reflection is not already this J: it acts as -I on
every D_u f for even f, hence its pairing is -D_Phi(f), not -V/8 in
general. Nor is replacing J by a sign choice on the prime block sufficient,
by section 3. A viable version must involve the full carrier, including
the archimedean component, with its action derived from the arithmetic
realization. This does not by itself prove that J must mix the two blocks;
an operator internal to the continuous block could also be nontrivial.

No new formalization branch was started for (8). It is the accurately
stated full-wave research target left by this failed prime-only swing.
