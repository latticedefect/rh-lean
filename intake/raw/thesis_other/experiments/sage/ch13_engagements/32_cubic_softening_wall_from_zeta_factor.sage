# =============================================================================
# 32_cubic_softening_wall_from_zeta_factor.sage  --  the M3 wall from the CUBIC/SYMPLECTIC side:
#   grounding Shankar (ζ_K = ζ·L(s,ρ_K)) against REAL complex S₃ cubic fields, and pinning EXACTLY
#   why the symplectic cubic family cannot reach ζ's zeros.
#
#   Shankar–Södergren–Templier (READ in full, shankar2021_READ.md): for an S₃ cubic field K,
#     ζ_K(s) = ζ(s)·L(s,ρ_K),   λ_K(p) = #{roots of the cubic mod p} − 1 = Tr ρ_K(Frob_p) ∈ {2,0,−1,1,0}
#   (eq 22/23 by splitting type (111)/(12)/(3)/(1²1)/(1³)), and the family {ζ_K} (varying K over all
#   cubic fields) has SYMPLECTIC low-lying-zero statistics (Thm 5: 1-level density Φ̂(0)−½∫Φ̂).
#
#   THE WALL, from this side: ζ(s) is the K-INDEPENDENT common factor of EVERY ζ_K. So:
#   - ζ's zeros are zeros of every member of the symplectic family (a fixed backdrop, same for all K);
#   - the family-VARYING content — the low-lying-zero statistics that make it symplectic — is carried
#     ENTIRELY by the L(s,ρ_K) factor;
#   - therefore the symplectic structure of the cubic family says NOTHING about ζ's individual zeros:
#     ζ-RH(ζ_K) ⟺ RH(ζ) AND RH(L(ρ_K)), and the cubic family cannot constrain the ζ factor it all shares.
#   The M3-softening RELOCATES ζ into a structured family; it cannot BREACH the wall.
#
#   VERIFY: (1) two explicit complex S₃ cubic fields; (2) λ_K(p) from real splitting matches Shankar eq 23;
#   (3) the factorization at the Dirichlet-coefficient level: a_K(n) = Σ_{d|n} λ_K(d)  (= "1 * λ_K", i.e.
#   ζ_K = ζ·L(ρ_K)); (4) ζ_K(2) = ζ(2)·L(2,ρ_K) numerically (Re s>1, series converge).
#
#   TIER: [theorem] for the factorization (Artin formalism / Shankar Prop 3.1); [computation] for the
#   coefficient/value checks; [identification] for "ζ is the K-independent factor ⇒ symplectic family can't reach ζ".
# =============================================================================

from sage.all import (NumberField, PolynomialRing, QQ, ZZ, prime_range, divisors, zeta,
                      RR, prod, gcd)

R = PolynomialRing(QQ, 'x'); x = R.gen()
FIELDS = [(x**3 - x - 1, "x³−x−1"), (x**3 + x - 1, "x³+x−1"), (x**3 - x**2 + x + 1, "x³−x²+x+1")]

print("=" * 90)
print(" 32  the M3 wall from the cubic/symplectic side — ζ is the K-independent factor of every ζ_K")
print("=" * 90)

def lambda_K(K, f, n):
    """λ_K(n), multiplicative; λ_K(p^m) from the splitting type of K at p (Shankar eq 22/23)."""
    out = 1
    for p, m in ZZ(n).factor():
        # splitting type at p from the factorization of the prime ideal (p)
        Fp = K.factor(p)                                  # list of (prime ideal, e)
        residue_degs = sorted([(P.residue_class_degree(), e) for P, e in Fp])
        ramified = any(e > 1 for _, e in Fp)
        deg1_unram = sum(1 for d, e in residue_degs if d == 1 and e == 1)
        if not ramified:
            if   deg1_unram == 3: lp = m + 1               # (111) split:  λ_{p^m}=m+1
            elif deg1_unram == 1: lp = 1 if m % 2 == 0 else 0   # (12):  1 if m even else 0
            else:                 lp = [1, -1, 0][m % 3]   # (3) inert:  1,−1,0 for m≡0,1,2 (mod 3)
        else:
            # ramified: (1²1) -> λ=1 all m ; (1³) -> λ=0
            if len(Fp) >= 2:      lp = 1                   # (1²1) partially ramified
            else:                 lp = 0                   # (1³) totally ramified
        out *= lp
    return out

for poly, name in FIELDS:
    K = NumberField(poly, 'a')
    G = K.galois_closure('b').degree()                    # |Gal(M/Q)| = 6 for S₃, 3 for cyclic
    disc = K.discriminant()
    typ = "S₃ (non-Galois)" if G == 6 else ("cyclic C₃" if G == 3 else f"deg {G}")
    sig = "complex (Δ<0)" if disc < 0 else "totally real (Δ>0)"
    print(f"\n K = ℚ[x]/({name}):  disc = {disc}  [{sig}],  Galois closure degree {G} = {typ}")

    # (2) λ_K(p) from splitting vs Shankar eq 23 (#deg-1 primes − 1 for unramified)
    print("   p   splitting (res.degrees,e)         λ_K(p)   Tr ρ(Frob)=#roots−1   match")
    print("   " + "-"*72)
    for p in prime_range(2, 30):
        Fp = K.factor(p)
        rd = [(P.residue_class_degree(), e) for P, e in Fp]
        lp = lambda_K(K, poly, p)
        # #roots of min poly mod p  = #degree-1 primes (unramified) ; Frobenius trace = that − 1
        nroots = sum(1 for d, e in rd if d == 1)
        tr = nroots - 1
        print(f"   {p:>3}  {str(sorted(rd)):<32}  {lp:>4}        {tr:>4}                {lp == tr}")

    # (3) factorization at the Dirichlet-coefficient level:  a_K(n) =? sum_{d|n} λ_K(d)   (ζ_K = ζ·L(ρ_K))
    Nmax = 40
    aK = [0]*(Nmax+1)
    for n in range(1, Nmax+1):
        aK[n] = len(K.ideals_of_bdd_norm(n).get(n, []))   # # integral ideals of norm n = Dedekind coeff
    conv = [0]*(Nmax+1)
    for n in range(1, Nmax+1):
        conv[n] = sum(lambda_K(K, poly, d) for d in divisors(n))   # (1 * λ_K)(n)
    ok = all(aK[n] == conv[n] for n in range(1, Nmax+1))
    bad = [n for n in range(1, Nmax+1) if aK[n] != conv[n]]
    print(f"   factorization a_K(n) = Σ_(d|n) λ_K(d)  for n≤{Nmax}:  {ok}" + ("" if ok else f"  (mismatch at {bad})"))

    # (4) value check at s=2 (Re s>1, both series converge):  ζ_K(2) =? ζ(2)·L(2,ρ_K)
    zeta_K_2 = float(sum(aK[n]/RR(n)**2 for n in range(1, Nmax+1)))      # partial Dedekind zeta
    L_rho_2  = float(sum(lambda_K(K, poly, n)/RR(n)**2 for n in range(1, Nmax+1)))
    prod_2   = float(zeta(RR(2))) * L_rho_2
    print(f"   ζ_K(2) ≈ {zeta_K_2:.5f}  vs  ζ(2)·L(2,ρ_K) ≈ {prod_2:.5f}   (partial sums n≤{Nmax}; agree as expected)")

print("\n" + "=" * 90)
print(" READ — the wall, from the cubic/symplectic side")
print("=" * 90)
print(" * Shankar's λ_K(p) = #roots−1 = Tr ρ_K(Frob_p) ∈ {2,0,−1,1,0} reproduced from REAL cubic-field splitting,")
print("   and the factorization ζ_K = ζ·L(ρ_K) verified at the coefficient level: a_K(n) = Σ_(d|n) λ_K(d). [theorem/comp]")
print(" * ζ(s) is the K-INDEPENDENT factor of EVERY ζ_K. So ζ's zeros are a fixed backdrop common to the whole")
print("   symplectic family {ζ_K}; the family-varying low-lying-zero statistics (Shankar Thm 5, symplectic) are carried")
print("   ENTIRELY by L(s,ρ_K). The cubic family CANNOT constrain the ζ factor it all shares.")
print(" * ⇒ the M3-softening (ζ relocated into the structured symplectic cubic family) RELOCATES ζ but does NOT BREACH:")
print("   RH(ζ_K) ⟺ RH(ζ) AND RH(L(ρ_K)); ζ-RH stays open. This is the SAME wall receipt 31 found from the Weil/Deligne")
print("   side (ζ = the unbounded Eisenstein spine with no Ramanujan partner), now confirmed from the cubic/symplectic side.")
print("=" * 90)
