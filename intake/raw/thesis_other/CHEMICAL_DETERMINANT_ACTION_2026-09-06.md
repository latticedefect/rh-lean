# Determinant action for the Banach feedback

6 September 2026. This note tests whether the proposed scalar potential

\[
V(n)=\frac12(n-b-\delta)^2-\frac{c}{\log\varphi}
\log\det(I-\varphi^{-n}T)
\]

is induced by the conformal primon-gas path integral of Hartnoll--Yang. The algebra below is theorem-grade; the finite symbolic checks are computation-grade; a black-hole-cell or lepton interpretation is identification-grade unless an independent source map is supplied.

## 1. The feedback is exactly the derivative of the proposed determinant

Put (x=\varphi^n), (H=\dim T), and

\[
S(x)=\operatorname{Tr}\!\left[x(xI-T)^{-1}\right]-H.
\]

The resolvent identity gives

\[
S(x)=\operatorname{Tr}\!\left[T(xI-T)^{-1}\right]
=\frac{d}{d\log x}\log\det(I-x^{-1}T).
\]

Consequently

\[
V'(n)=n-b-\delta-cS(\varphi^n),
\]

and the saddle equation (V'(n)=0) is precisely

\[
n=b+\delta+cS(\varphi^n).
\]

Thus the action is an exact primitive of the declared Banach map. This establishes the variational rewriting, but it does not derive the map or its coefficients from a microscopic theory.

## 2. The Joukowski change of variable is exact

For (x=t^{-1}+2t=(1+2t^2)/t),

\[
\det(I-x^{-1}T)
=\frac{\det(I-tT+2t^2I)}{(1+2t^2)^H}.
\]

There is no missing determinant power or sign. The denominator is the scalar Jacobian-like normalization produced by extracting ((1+2t^2)^{-1}) from each of the (H) matrix directions. It is an algebraic normalization, not the differential Jacobian (dx/dt=-t^{-2}+2).

## 3. Hartnoll--Yang gives the opposite effective-action sign

Hartnoll--Yang equations (78)--(87) use ordinary charged bosonic oscillators. Their Euclidean integral has the standard form

\[
\int_{\mathbb C^H}\frac{d^{2H}z}{\pi^H}
e^{-z^\dagger A z}=\det(A)^{-1},
\qquad A>0.
\]

Therefore (Z_{\rm bos}=\det A^{-1}) and the induced Euclidean effective action is

\[
\Gamma_{\rm bos}=-\log Z_{\rm bos}=+\log\det A.
\]

The proposed term is instead (-\frac{c}{\log\varphi}\log\det A). For positive (c), its Boltzmann weight contains (\det(A)^{c/\log\varphi}). It is not produced by the Hartnoll--Yang bosons. Their path integral also has prime Matsubara operators and (omega_p=\log p); it does not contain the lepton coordinate (n), the quadratic pinning term, (b), (\delta), or (c).

Grassmann integration does have the required sign:

\[
\int d\bar\psi\,d\psi\;e^{-\bar\psi A\psi}=\det A,
\qquad \Gamma_{\rm F}=-\log\det A.
\]

Hartnoll--Yang equations (99)--(100) realize this as a *fermionic Witten index*, (W_k=1/L_k), rather than as their original bosonic partition function. Fermions or Faddeev--Popov ghosts can therefore construct the sign formally.

There is no necessary fractional-species obstruction. Multiplying the full action by the positive constant (\log\varphi/c) does not change its stationary points. Define

\[
\widetilde V(n)=\frac{\log\varphi}{c}V(n)
=\frac{\log\varphi}{2c}(n-b-\delta)^2
-\log\det(I-\varphi^{-n}T).
\]

One complex Grassmann multiplet with (H) graph components now supplies the determinant exactly. The coefficient (c) resides in the bare scalar stiffness (\log\varphi/c), equivalently its susceptibility (c/\log\varphi), rather than in a number of fermion species. That stiffness remains an input not derived by Hartnoll--Yang.

A Krein-space contour can reverse some mode contributions, but a signature alone does not yield a uniform fractional power (c/\log\varphi). It also requires a contour prescription for convergence. Calling the term a Krein determinant therefore does not complete the derivation.

## 4. A concrete conditional cell-field action

Let (G>0) be the diagonal Brandt metric and suppose (T) is self-adjoint for that metric. Its symmetric representative is

\[
\mathsf S=G^{1/2}TG^{-1/2}=\mathsf S^{\mathsf T}.
\]

With (u(n)=\varphi^{-n}), take one complex Grassmann graph field (\chi\) and the zero-dimensional cell action

\[
\boxed{\quad
\mathcal A_{\rm cell}(n,\bar\chi,\chi)
=\frac{\log\varphi}{2c}(n-b-\delta)^2
+\bar\chi[I-u(n)\mathsf S]\chi .\quad}
\]

Finite Berezin integration gives

\[
\int d\bar\chi\,d\chi\;e^{-\mathcal A_{\rm cell}}
=e^{-\frac{\log\varphi}{2c}(n-b-\delta)^2}
\det(I-u\mathsf S),
\]

so the induced action is exactly (\widetilde V=(\log\varphi/c)V). Similarity preserves the determinant and traces, so using (\mathsf S) instead of (T) changes neither the Banach feedback nor the normalized determinant

\[
\det(I-x^{-1}\mathsf S)=\frac{\det(xI-\mathsf S)}{x^H}.
\]

This normalization is relative to zero hopping, (u=0), where the determinant equals one.

Writing the existing graph Hamiltonian as (\mathsf H=3I-\mathsf S), the fermion kernel is

\[
K(u)=I-u\mathsf S=(1-3u)I+u\mathsf H.
\]

Its logarithm has the closed-loop expansion

\[
-\log\det(I-u\mathsf S)=\sum_{k\ge1}\frac{u^k}{k}\operatorname{Tr}(\mathsf S^k)
\]

inside the spectral convergence disk. Thus virtual Grassmann loops give the desired local trace feedback. This is a concrete finite cell-field model conditional on choosing (n) as a collective scalar, (K(u)) as its fermion kernel, and the displayed bare stiffness.

The choice of kernel is substantive. A scalar oscillator built from the graph Hamiltonian would normally yield a second-order positive operator such as (\mathsf H^2+m^2), whose determinant and logarithmic derivative differ from those of (K(u)). Hartnoll--Yang's bosonic Matsubara operator is likewise second order. Nothing in their construction forces the first-order affine kernel (K(u)); it must be postulated or derived from a graph Dirac/fermion operator.

## 5. Legendre transform and constraint options

A Legendre transform can explain the quadratic piece if an auxiliary source (J) has Gaussian generating functional (W_0(J)=\tfrac12J^2+(b+\delta)J). Eliminating (J), with a determinant-dependent source term added, reproduces a potential of the displayed form. This is a valid constructive representation, but it assumes both the Gaussian susceptibility and the determinant coupling; it does not obtain them from the conformal primon gas.

The cell-field action above can also be read as a Hubbard--Stratonovich or collective-coordinate model. Its exactness after integration does not make its ingredients compulsory: the scalar susceptibility, shift (b+\delta), kernel choice, and identification of the graph Grassmann variable with a physical fermion or ghost still require independent justification.

## 6. Coefficient and physical status

- **Theorem-grade:** the logarithmic derivative, the saddle equation, the Joukowski determinant identity, and the bosonic/Grassmann determinant signs.
- **Computation-grade:** the accompanying Sage file checks these identities on a three-mode rational test operator, checks the normalized one-complex-boson Gaussian, and evaluates a three-mode off-diagonal Grassmann Gaussian directly in the exterior algebra, including its ordering signs.
- **Identification-grade:** treating (n) as a lepton depth, (T) as a black-hole-cell operator, or the Grassmann fields as physical fermions/ghosts.
- **Not derived here or in Hartnoll--Yang:** the values and particle dependence of (b,\delta,c); the scalar stiffness (\log\varphi/c); why (K(u)), rather than a scalar (\mathsf H^2)-type kernel, is physical; a source map from one black-hole cell to (n); and any curvature or Ricci coupling.

The conclusion is therefore specific: the potential exactly generates the Banach feedback, but the original Hartnoll--Yang bosonic path integral does not induce it. After an irrelevant positive overall normalization, one complex Grassmann graph multiplet supplies the determinant with no fractional species. The scalar stiffness, affine fermion kernel, and cell-to-lepton source map remain conditional microscopic inputs.

The executable receipt is `experiments/sage/chemical_determinant_action.sage`.
