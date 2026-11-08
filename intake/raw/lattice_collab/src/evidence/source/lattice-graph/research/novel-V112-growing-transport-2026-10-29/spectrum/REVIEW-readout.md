# Independent review of the growing all-lift frame

2026-10-29. Reviewed `../readout/NOTE.md` independently, including the
Gegenbauer normalization, subtraction of degrees at most 30, shell
normalization, and the assertion for every complex coefficient vector.
The paper argument passes; no mathematical correction is required.

1. The spherical addition kernel on probability S7 is
   `(k+3) C_k^3/3`. Summing even degrees through even K gives `C_K^4`.
   Its diagonal is `binom(K+7,7)`, so subtracting `C_30^4` removes exactly
   degrees 0,2,...,30 and leaves the stated dimension.

2. The Gegenbauer integral has density `35(1-z²)^3/32`, whose integral is
   one. With `a=K sin²θ/2`, taking absolute values gives at most
   `(35/32)*16*∫₀¹v³e^(-av)dv ≤ 105/a⁴`.
   Thus the coefficient 1680 in `K^(-4)sin^(-8)θ` is correct. Integer
   polarization gives `sin²θ≥1/(4X²)`, hence 430080 in the arithmetic
   separation bound. This does not require an asymptotic kernel formula.

3. Subtracting the low kernel changes the normalized off-diagonal bound
   to `(epsilon+eta)/(1-eta)`, since its absolute value is at most its
   diagonal dimension by Cauchy–Schwarz. The row-sum estimate must include
   the factor `M-1` for both terms, as the note does. The supplied exact
   constants give the claimed bound below 1/10 at `K≥144X³, X≥2`.

4. For an orthogonal left multiplication, the inverse is multiplication
   by the octonion conjugate. Shell conjugation therefore proves
   self-adjointness of Bp. Invariance of the spherical kernel gives
   `Bp e=(1/sqrt(rp*d))Σ_x R_K(.,conj(x)/sqrt(p))`.
   Conjugation permutes the full shell. Pairing antipodes retains two
   copies of every even kernel state, so this is exactly `sqrt(2) h_p`.
   There is no missing shell-size or degree-dependent factor here.

5. The shell aggregation matrix J has orthonormal columns, hence its
   compressed Gram matrix H retains the spectrum in `[1-rho,1+rho]`.
   Consequently `||Σ c_p Bp e||²=2 c*Hc` for every complex vector c.
   The uniform assertion about all height phases follows directly; it
   is not a statement about a selected set of phases or sampled lifts.

6. With the inner product taken linear in its first argument, the
   evaluation constraints are `sqrt(2d)<g,h_p>=a_p`. The minimum-norm
   solution and its squared norm are exactly the expressions in the
   note: `g=(2d)^(-1/2)Σ(H^(-1)a)_p h_p` and
   `||g||²=a*H^(-1)a/(2d)`. Evaluation has norm `sqrt(d)`, so the reader
   cost bounds 5/11 and 5/9 are correct. The argument proves optimality
   for this fixed evaluation reader, not for every imaginable reader.

The result supplies a uniformly conditioned all-lift frame and a
nearorthogonal prime orbit. The note correctly separates those from the
actual field-clock state, records the scalar extraction cost, and does
not infer a desert gate estimate from phase-independent vector norms.
No new analytical assumption or contradiction with the linear-height
spectrum law was found: `K~X³` resolves the finite arithmetic samples,
whereas `K~t` retains a fixed fraction of the natural clock in L2.
