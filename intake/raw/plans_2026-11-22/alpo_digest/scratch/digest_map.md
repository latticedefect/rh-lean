# The digest's path, in codes (from paper/riemann_hypothesis.pdf, "Dirichlet L-functions and the critical line",
# an expanded guide to L. Alpöge's Lean proof; the graders read its text extracted from paper/riemann_hypothesis.pdf)

The digest proves: for every primitive Dirichlet character psi, L(s, psi) != 0 for Re s > 1/2 (then imprimitive by Euler
factors, the strip by the functional equation, RH as the conductor-1 case). Its whole route:

  one-sided bound  H_psi(y) <= y^(1/2+9eps)  on [Y, Y^(3/2)] for arbitrarily large Y   (no absolute value; windows only)
  where H_psi = G_1 + (1/(3o+1)) sum_{j=1}^{o-1} Re G_{psi^[j]},  G_chi(y) = sum_{n<=y} Lambda(n) chi(n) (y/n - 1) + y L'/L(1,chi)
  (G_1 = S_1 - y log y + (1+gamma)y), then Landau's positivity on windows => no pole right of 1/2+9eps.

Codes (mechanisms of the digest):
- A1  Mellin/pole data: the Mellin transform of G_chi is -(L'/L - s l_chi)/(s(s-1)); zeros become simple poles with
      residue -m/(rho(rho-1)); positive weights a_chi keep shared zeros from cancelling (poleData).
- A2  Landau one-sided window theorem (landau_window): g <= R_U on [U,(1+delta)U] for arbitrarily large U with
      int R_U e^{-theta u} <= e^{eta U}  =>  no pole in Re s > theta; uses derivatives of the Laplace transform, nearest pole,
      positive real residue. Only an UPPER bound, only on windows, no gaps assumption.
- A3  Final reductions: Euler-factor stripping to imprimitive chi, functional equation (strip), zeta's trivial zeros.
- B1  Auxiliary prime pair q, d (pairEx): uniform primes in progressions with the Siegel zero kept, zero density, a
      quadratic large-sieve second moment and a maximal argument; square-root bounds |G_theta(y)| <= y^(1/2+eps/2) for the
      twisted characters on a whole interval [Y, Y^J]; |L'/L(1)| <= 4 log y.
- B2  Thin estimate (thinH): zero-free region + explicit formula PsiThin => |G_theta(y)| <= y exp(-x^(eps/8)/2) at huge y.
- C1  Abelian CM host field E (art map with parity correction), Behrend-type thick set T2 (no short relations, orbit
      control), biased random top set T1 (probability ratio 1 : 3/4) => every retained character gets coefficient 1/(3o+1).
- C2  Fourier balance ch_balance: (Frobenius divisibility sum A over inert primes) - (archimedean term M, with log w and
      L'/L(1, chi_-d)) = (1/f) sum_theta theta(g) w G_theta(a/w); extraction ch_core turns an upper bound on A - M per
      translate into the one-sided bound on H_psi plus discarded small character sums.
- D1  Arakelov slopes of hermitian lattices, Harder-Narasimhan filtration, approximate tight frame (frame codimension
      lemma), mean-slope transfer theoremFSharp: many small source lattices mapping into one target pass their average
      slope with a log loss.
- E1  Theta towers on unitary groups U(r) over the CM field: column kernels with stabilizer weights, row tower, Bessel
      periods (BesselId), Rallis inner product for the row spectrum.
- E2  Local p-adic divisibility (Loc.ThmA): Lubin-Tate formal logarithms, jets of theta series on Frobenius orbits,
      linear-program capacity F_p(D), valuation lower bound; this is the "finite-place gain" (Stepanov-like forced vanishing).
- E3  Archimedean side: CM period log Omega = gamma + log(pi/v) - Re L'/L(1, chi_-d) (Chowla-Selberg / Kronecker limit),
      Gaussian jet bounds, gamma-factor/Stirling row eigenvalues, Phi(y) = y log y - y.
- F1  Geometric covolume: arithmetic Hilbert-Samuel and bigness on unitary Shimura covers, integral projectors (lcv_le),
      Ohsawa-Takegoshi L2 interpolation with Jacobian (ot0).
- F2  Spectral concentration (LinkS): Bessel-period correlation blocks nearly orthogonal => approximate frame.
- G1  Cohomological window VWin: lengths of Sha_{l,e} (Tate twists, locally trivial above l), minus part (Stickelberger /
      Euler systems), plus part cases I-V (Kato, Hida/unitary deformation, GSp4), uniform fixed-layer bound LemmaK
      (K-theory/homology torsion of GL_N(O_L)), Iwasawa mu = 0 on 2-power cyclotomic towers, gap selection of a window.
- H1  Automorphic Galois input: Galois representations for polarized regular algebraic cusp forms on GL_a over CM fields
      with local-global compatibility (Row0b), theta lift TLiftK, constituent extraction, quadratic patching, local
      parameter assignment RecTExists.
- I1  Cancellation and budget: key_identity (period and level terms cancel exactly), proposition_size_bound (tower length
      m ~ x^(1/2) gives the square-root exponent 1/2+9eps), winPairs (one prime pair on a window), topDesWin (finite join
      of eventual properties).
- Z   Not in the digest.

Grades (how close a hypothesis is to the digest's path):
- S  the digest's own statement, or equal to one of its statements by rfl / a short Lean equivalence (e.g. GRH right of
     1/2 for every Dirichlet character = Theorem 1.1).
- W  the same shape as a digest step but asking MORE: e.g. a one-sided x^(1/2+eps) bound at ALL large x rather than on
     windows; a bound for zeta alone; a two-sided bound where the digest needs one side. Same job, harder input.
- M  the digest uses this mechanism for the same job (divisibility at finite places vs size at infinity of one object;
     slope/frame transfer; Sha lengths on towers; Galois reps for congruences), on our objects.
- N  near: shares objects with the digest (theta series, Hecke operators, Iwasawa towers, CM fields, Galois
     representations, Ramanujan bounds) but uses them for a different job than the digest does.
- E  an RH-equivalent criterion the digest never uses (Weil positivity, Li coefficients, de Bruijn-Newman, Lee-Yang,
     Nyman-Beurling, Hilbert-Polya operators, the record's PFLevel transfer, Riesz/Hardy-Littlewood criteria ...).
- O  other: physics dictionary, structure, combinatorics, not RH-equivalent as stated and not on the digest's path.
- T  a binder or side condition (a variable, a type, 0 < e, 1 < x, s.re bound) with no content of its own.
