# Investigating the floor, the boundary, and the banner before redrafting

**2026-09-08.** The letter is unchanged by this investigation. This receipt
checks the missing explanations against their source calculations rather
than restoring their earlier conclusions by default.

**Result:** 56 checks pass: 44 exact algebraic checks and 12 high-precision
numerical checks. The substantive results are a conditional finite-floor
solution satisfying the gravitational boundary condition, a radiation/vacuum
extension, an anisotropic counterexample, and a corrected integer-dimension
limit of the BTZ Gaussian. The corner-to-digit algebra also checks out.

## 1. A finite floor is not excluded by the local gravitational condition

[Tzanavaris–Boyle–Turok, equations (5)–(6)](https://arxiv.org/html/2606.18128v1#S3),
derive the gravitational coframe condition

$$
(K^i{}_j-K\delta^i{}_j)\,\bar\mu\to0,
\qquad\text{equivalently}\qquad K^i{}_j\bar\mu\to0.
$$

For a regular FLRW slice in cosmic time,

$$
K^i{}_j=H\delta^i{}_j,\qquad
\bar\mu=a^3\operatorname{Vol}_{\gamma},\qquad
K^i{}_j\bar\mu=Ha^3\delta^i{}_j\operatorname{Vol}_{\gamma}.
$$

At a finite, nonzero $a$, the condition therefore reduces to $H=0$.
Unlike a singular bang, a regular floor cannot use a vanishing volume form
to suppress nonzero extrinsic curvature.

This is a direct substitution into the gravitational boundary momentum,
not an extension of the paper's singular-FLRW perturbation theorem. That
theorem assumes a specific matter class and a singular background.

There are three distinct questions:

1. Does a candidate regular slice have zero gravitational boundary momentum?
2. Is there a bulk solution reaching it with positive acceleration?
3. Why should that slice be treated as a physical boundary, with which matter
   boundary data, rather than as an interior slice of a smooth continuation?

The first two can be checked in the existing toy model. The third is not
settled by the matrix or by a vanishing gravitational momentum.

The paper's Appendix, equation (16b), is also important: matter variation has
its own boundary terms. For its fluid description the authors fix appropriate
potentials or parcel data. Vanishing gravitational momentum alone is not
stationarity under every possible matter variation. An Einstein–Cartan
or four-derivative microscopic completion would require its own action audit.

## 2. The dust toy model has an exact smooth solution

Canonical Chapter 12 §12.1.6 and source script
11_qm_brandt_arithmetic/sage/46_cosmological_bounce_krein.sage
insert the effective negative stiff component; notebook 35 repeats that test.
The chapter explicitly labels its identification with the seven-mode sector
as an identification and its Friedmann dynamics as a toy model.

Write $C=8\pi G/3>0$, with positive density coefficients $M,S$:

$$H^2=C\left(\frac{M}{a^3}-\frac{S}{a^6}\right).$$

Setting $V=a^3$ gives an exact solution, centered on the bounce,

$$
V(t)=\frac{S}{M}+\frac94CMt^2,\qquad
a(t)=V(t)^{1/3}.
$$

The checks verify both the Friedmann constraint and the acceleration equation
for dust plus an effective negative stiff fluid. In particular,

$$
a_{\min}^3=\frac{S}{M},\qquad
\dot H(0)=\frac{3CM^2}{2S}>0,\qquad
Ha^3=\frac32CMt\longrightarrow0.
$$

Thus this effective solution has a genuine regular minimum and satisfies the
gravitational free-boundary condition if restricted to either half about
$t=0$. Its even continuation is smooth. It is not the odd scale-factor
continuation through zero used in the two-sheeted bang.

The source script printed the positive acceleration but did not evaluate its
equation directly; the new receipt verifies it symbolically rather than
relying on that printed label.

The Ricci scalar at the bounce is

$$R(0)=\frac{9CM^2}{S}=\frac{24\pi GM^2}{S}.$$

It is finite for fixed positive coefficients, but becomes arbitrarily large
as $S$ decreases at fixed $M$. A bounded Brandt spectrum therefore does not
by itself bound the dimensional curvature of this family. A physical
dictionary must relate these coefficients and the geometric scale to that
spectrum.

Chapter 12 separately identifies a lattice scale with the Planck scale. This
receipt does not erase that proposal. Rather, matching the dynamical minimum
to the proposed lattice floor still requires $S/M=a_{\min}^3$ in a specified
normalization of $a$. The spectrum's seven negative signs do not compute that
ratio in source 46.

## 3. Adding radiation and positive vacuum energy does not remove the floor

The dust exponent is not essential to the conditional mechanism. For a flat
effective model with nonnegative dust, radiation and cosmological constant,
and positive $S$,

$$
H^2=C\left(\frac{M}{a^3}+\frac{R_r}{a^4}-\frac{S}{a^6}\right)
      +\frac{\Lambda}{3},
$$

the turning point obeys

$$M a_{\min}^3+R_r a_{\min}^2+
\frac{\Lambda}{3C}a_{\min}^6=S.$$

If at least one of $M,R_r,\Lambda$ is positive, the left side increases
strictly from zero to infinity for $a>0$. There is exactly one positive
root. Below it $H^2<0$. Eliminating $S$ from the acceleration equation yields

$$
\dot H_{\min}
=\frac{3CM}{2a_{\min}^3}
 +\frac{CR_r}{a_{\min}^4}
 +\Lambda>0.
$$

The symbolic factorization and derivative are checked. The sign and
uniqueness statements follow from these expressions and the stated domain,
not from a finite grid scan. With radiation alone, the balance becomes
$a_{\min}^2=S/R_r$, rather than the dust cube root.

Without the negative term, a flat model with positive material density and
nonnegative $\Lambda$ cannot have $H=0$. The effective source is doing real
dynamical work; its origin and consistency cannot be replaced by the statement
that negative eigenvalues have no positive hopping pole.

**Their own positive-curvature solutions already contain a bounce branch.**
[Boyle–Turok (2021), equation (3) and page 3](https://arxiv.org/pdf/2109.06204)
also discuss the branch that contracts to a nonzero minimum and re-expands.
For their radiation/vacuum model,

$$
H^2=\frac{r/a^4+\lambda}{3}-\frac{\kappa}{a^2}.
$$

At $\kappa>0$ and $9\kappa^2>4\lambda r$, the upper root

$$
a_{\min}^2=\frac{3\kappa+\sqrt{9\kappa^2-4\lambda r}}{2\lambda}
$$

has $\dot H=\sqrt{9\kappa^2-4\lambda r}/(3a_{\min}^2)>0$.
The receipt checks the example $\kappa=\lambda=1$, $r=2$:
$a_{\min}^2=2$ and $\dot H=1/6$.

This is not the flat negative-stiff-fluid proposal. It does show why asking
whether their equations ever allow a finite bounce is too broad. The sharper
question concerns a selected finite boundary, the flat setting, and the
microscopic source proposed in the thesis.

## 4. An isotropic turnaround is not the general boundary test

The condition is tensorial. At finite volume, it requires the full extrinsic
curvature to vanish, not merely its trace.

As a local counterexample, take

$$K^i{}_j=\operatorname{diag}(s,-s,0),\qquad s\ne0.$$

The mean expansion is zero, but the gravitational momentum is nonzero;
its squared matrix norm is $2s^2\bar\mu^2$ in the chosen orthonormal frame.
This is an algebraic boundary-data counterexample, not a constructed global
Bianchi solution.

Therefore a volume bounce does not automatically satisfy the free-boundary
condition once shear is present. Stability, perturbations and matter boundary
conditions remain separate calculations. A contracting/expanding solution
need not be an admissible freely varied boundary merely because $H=0$.

## 5. The banner: two different issues must not be merged

### Golden phases do not give one matrix the golden spectrum

The matrix in
[Blacker–Hartnoll, equation (36)](https://arxiv.org/html/2604.02514v1#S3.E36)
has eigenvalues $2\cos\Theta$ and $2i\sin\Theta$.
The exact identities

$$2\cos(2\pi/5)=1/\varphi,\qquad 2\cos(4\pi/5)=-\varphi$$

select the real eigenvalue at **two different phases**. At each phase the
other eigenvalue is nonzero and imaginary. Consequently neither matrix
has the two-real-eigenvalue spectrum of the golden Brandt sector.

The identities remain motivation for a two-frequency or other physical
construction, but do not exhibit it. The original “three descriptions of one
two-dimensional space” conclusion was stronger than its calculation.

The separate golden Galois identity
$\sigma(1/\varphi)=-\varphi$ is exact and is rechecked here. It exchanges
the two golden signs, not all eight positive and seven negative directions;
it is not a derived time-evolution or stress-tensor law.

### Keeping the finite terms changes the integer-dimension limit

In the same paper, equations (49)–(51) express the Gaussian coefficient in
terms of the interior Green function and phase. Equations (91), (93)–(94)
provide their near-singularity reconstruction. The leading fixed-noninteger
formula (59) contains $1/\sin^2(\pi\Delta)$; substituting an integer directly
is not a uniform limiting argument.

Retain the finite digamma terms, set $\Delta=2$, $k=0$, $z_{\mathcal H}=L=1$,
and fix nonzero positive frequency $\omega$. Define

$$
\tau=\log(z_F/z_{\mathcal H}),\qquad
A=\tau-\gamma_E-\operatorname{Re}\psi(1+i\omega/2),\qquad
B=\frac{\pi}{2}\coth(\pi\omega/2).
$$

For sufficiently large $\tau$, $A>0$; $G_{\mathrm{int}}=(A-iB)^{-1}$ at
the retained asymptotic order. Gamma recurrence in the normalization
product gives a positive real multiple of $i(A-iB)$, so

$$
e^{i\Theta}=\frac{B+iA}{\sqrt{A^2+B^2}},\qquad
\sin(2\Theta)=\frac{2AB}{A^2+B^2}.
$$

Although the leading phase tends to $i$, its finite correction matters
in the denominator. Direct substitution gives

$$
\nu=-\frac{1}{2A},\qquad s''=\frac{1}{2A},\qquad
\operatorname{Re}\chi=\frac{\delta^2}{4A^2+\delta^4}.
$$

For the normalized Gaussian in one real component of $Z$,

$$
\operatorname{Var}(\operatorname{Re}Z)
=\frac{1}{4\operatorname{Re}\chi}
=\frac{A^2}{\delta^2}+\frac{\delta^2}{4}.
$$

It is finite and nonzero at finite depth and grows quadratically with depth
in this approximation. It is **not** a delta function or a one-state Hilbert
space. The paper uses equal past/future cutoffs in this setup; it also
discusses changing the past-cutoff prescription. These distinctions matter
when interpreting a spreading rate.

The numerical reconstruction uses the Gamma products, not the simplified
answer, at 80-digit working precision with $\omega=1$, $\delta=0.2$ and
$\tau=10,30,100$. At $\Delta=2$ it agrees with the symbolic result to relative
error below $10^{-65}$. Values at $\Delta=2\pm10^{-4}$ are also finite.
This is a check of the retained near-singularity coefficients, **not**
a full finite-radius hypergeometric evolution or a renormalized
dimension-zero field theory.

For example, at $\tau=30$, $\operatorname{Re}\chi\approx
1.1297363092053\times10^{-5}$, not infinity. The leading noninteger
expression cannot justify the original no-spreading claim.
Moreover, the bulk scalar's AdS/CFT dimension is not automatically the
dimension of a four-derivative cosmological scalar. No physical $\Delta=0$
identification is established by the $\Delta=2$ calculation.

## 6. The corner-to-digit explanation is sound algebra, not a selection law

Receipt 98's eight rows and receipt 101's CRT table were reconstructed
directly. With $\chi_m(k)=\zeta_{12}^{mk}$:

- The four real time-corner value rows are $\chi_0,\chi_6$ and the real and
  imaginary parts of $\chi_3$.
- Two further rows are the mod-three residue projectors assembled from
  $\chi_0,\chi_4,\chi_8$.
- The remaining rows are the two derivative moments at $1$ and $-1$.

The relevant characters annihilate the other corner's order-three or
order-four subgroup, respectively. The shared center accounts for the
overlap. All eight row identities, determinant $-768$ and the product with
the digit vector are verified exactly.

The CRT table has row totals $(-34,-96,111,51)$ and column totals
$(129,28,-125)$, also checked. Multiplying the digits by $i^k$ twice gives
the parity multiplier $(-1)^k$.

This restores a genuine explanatory link to the constraint system in the
letter. It does not derive the right-hand integers or a physical gauge
assignment. Notebook 171's distinction between the full time torus and its
quotient does not invalidate these finite character identities.

## Editorial integration, 2026-09-08

- Q18 can start from an explicit gravitationally compatible effective floor,
  then ask about its microscopic source, matter boundary data and selection.
- Q21 must not assume integer dimension removes spreading or leaves one
  physical state.
- Q26 must distinguish two phase samples from a single golden-spectrum
  operator.
- The corner-to-digit explanation can be restored with its selection limit.
- Q6/Q29 need notebook 171's quotient/time-torus distinction.

The audit itself left the letter and thesis unchanged. Following approval, these
results were integrated into letter §§5–6 and questions 6, 18, 21, 26 and 29;
Chapter 12's finite-floor derivation and open problem; and Chapter 13's banner
limit, dictionary and dependent interpretations, including the Chapter 11 consumer.
The original letter remains unchanged as the historical record. The independent
momentum-polynomial calculations and the parked photon–lepton braid question are
preserved.
Saved calculation:
[_out/172_boundary_floor_banner_audit.json](_out/172_boundary_floor_banner_audit.json).
Run the accompanying Sage script with Sage's Python mode and a temporary
DOT_SAGE directory, as in receipts 170–171. It prints JSON without writing
files. No new Lean formalization or microscopic cosmological derivation is claimed.
