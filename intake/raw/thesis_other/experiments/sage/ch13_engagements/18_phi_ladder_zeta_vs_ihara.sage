# =============================================================================
# 18_phi_ladder_zeta_vs_ihara.sage
#   Is the phi-ladder lattice zeta zeta_L (issue 0007 LEAD 1) a genuinely NEW
#   attack on classical RH, or is it the Ihara graph-RH of B_2(167) (issue 0006,
#   Ch13 sec.13.1.1) re-expressed in the golden base? This receipt settles the
#   issue's own central question (0007 line 34: "Is zeta_L the phi-basis shadow of
#   the Ihara zeta?") computationally, and pins down two honest catches that the
#   seed's optimistic framing hides.
#
# WHY THIS MATTERS (the thread, issues 0006 + 0007, source = geometric-lepton
#   FINAL/DERIVATION_CHAIN_CLEAN.md L688-1230, L1716-1825):
#   The seed defines a "lattice zeta"
#       zeta_L(s) = sum_{occupied rungs n} g_n * phi^(-ns)         (Dirichlet form)
#       zeta_L(s) = prod_{n>=1} (1 - phi^(-ns) (137/144)^n)^(-1)   (Euler-product form)
#   with masses m_n = m_e*phi^n the poles, g_n the residues/couplings, and
#   CONJECTURES a functional equation zeta_L(s) = Phi(s) zeta_L(1-s) that "would
#   prove all zeros on the critical line (RH for particles)". Issue 0007's BEAD
#   PAYOFF (2026-05-31) sharpened this to the mirror about the electron (n=0):
#   zeta_L(s) = zeta_L(-s) iff g_n = g_{-n}, critical line Re(s)=0, anchored on the
#   boxed identity m(n)*m(-n) = m_e^2 (GUT<->dark mirror, n=+-47).
#   The seed self-flags all RH material SPECULATIVE; the functional equation is
#   "explicitly conjectured, not derived". LEAD 1 was chosen (Tom, 2026-05-31) as
#   "a different attack -- construct the functional equation rather than do the
#   adelic lift" -- claimed cleaner than the 0006 Connes-Deninger-Meyer wall.
#
# THE REFORMULATION (substitute x = phi^(-s); then zeta_L = sum_n g_n x^n):
#   * s <-> -s   <=>  x <-> 1/x   <=>  functional eqn needs g_n = g_{-n}
#                     (palindromic / self-inversive); critical line Re(s)=0 <=> |x|=1.
#   * s <-> 1-s  <=>  x <-> 1/(phi x); critical line Re(s)=1/2 <=> |x|=phi^(-1/2).
#   So the s<->-s / Re(s)=0 / g_n=g_{-n} reading (BEAD) is the clean one.
#
# WHAT THIS RECEIPT CHECKS, and the honest result it forces:
#   A. The framework's ONLY object with a genuine THEOREM-grade zero set is the
#      Ihara zeta of B_2(167): zeros = u-roots of  q u^2 - lambda u + 1 = 0  per
#      Hecke eigenvalue lambda; cuspidal |u| = 1/sqrt(q) by Deligne 1974 (= sec.13.1.1,
#      receipt 15). The Eisenstein photon lambda=q+1=3 gives the real root u=1.
#   B. BASE-DEPENDENCE (honest catch #2): the SAME proven cuspidal circle |u|=1/sqrt(2)
#      sits at Re(s) = log_b(sqrt 2) = {0.5 (b=q=2, the Ihara->Dirichlet base of
#      sec.13.1.1), 0.347 (b=e), 0.720 (b=phi)}. So the phi-base MOVES the proven line
#      off 1/2 -- the base change e->phi (seed Revelation 7) is doing real work, not a
#      free reparametrization. And |x|=1 <=> Re(s)=0 (in EVERY base) is the Eisenstein
#      u=1 mode -- the photon/DC backbone, the SMOOTH spine that has no Ramanujan
#      bound (0006), NOT the cuspidal resonance circle.
#   C. FUNCTIONAL EQUATION =/=> RH (honest catch #1): a palindromic (g_n=g_{-n})
#      Laurent polynomial need NOT have its zeros on |x|=1. Explicit witnesses below.
#      So even a proven functional equation would give zero-SYMMETRY about the line,
#      not zeros ON it -- exactly as for classical zeta.
#   D. The seed's concrete g_n = (137/144)^n is NOT palindromic (g_{-n}=(144/137)^n),
#      and the unitary partner 7/144 (137/144 + 7/144 = 1) is not its reciprocal, so
#      the transmission<->reflection split is NOT the s<->-s mirror. The Euler-product
#      zeta_L has POLES (all at one Re(s)), no zeros -- no RH content as written.
#
# TIER: [computation] for every number here (Sage; Wolfram-cross-checkable).
#   [identification] only for the reading "zeta_L = Ihara zeta in the phi-base".
#   NOT a proof or disproof of anything -- it is a STRUCTURAL diagnosis of LEAD 1.
# =============================================================================

from sage.all import BrandtModule, CDF, RR, sqrt, log, e, ZZ, PolynomialRing, QQ

q = 2
golden = (1 + sqrt(RR(5))) / 2          # phi
print("=" * 78)
print(" 18  phi-ladder zeta_L  vs  Ihara zeta of B_2(167)  --  is LEAD 1 a new attack?")
print("=" * 78)
print(f"   phi = {float(golden):.10f}   q = {q}   1/sqrt(q) = {float(1/sqrt(RR(q))):.6f}")

# -----------------------------------------------------------------------------
# PART A -- the framework's genuine zero set: the Ihara zeta of B_2(167).
#   Eigenvalues of T_2 via CHARPOLY ROOTS (not .eigenvalues() -- AGENT_NOTES
#   precedent: .eigenvalues() can misbehave on irrational/complex spectra).
# -----------------------------------------------------------------------------
B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
charpoly_roots = B.charpoly().roots(CDF, multiplicities=False)
evs = sorted(charpoly_roots, key=lambda z: (z.real(), z.imag()))
print(f"\n PART A.  Ihara zeta zeros of B_2(167)  (dim {n}: 1 Eisenstein + 2 golden + 12 orbit-b)")
print("   lambda            u-roots of 2u^2 - lambda u + 1 = 0          |u|        sector")
print("   " + "-" * 74)
res_circle = 1 / sqrt(RR(q))
cusp_on_circle = True
for lam in evs:
    disc = (lam * lam - 4 * q)
    u1 = (lam + disc.sqrt()) / (2 * q)
    u2 = (lam - disc.sqrt()) / (2 * q)
    is_eis = abs(lam - (q + 1)) < 1e-6                       # Eisenstein lambda = q+1 = 3
    if is_eis:
        sector = "Eisenstein (photon/DC): u = {1, 1/q}"
    else:
        sector = "cuspidal (matter): |u| = 1/sqrt(q)"
        if abs(abs(u1) - res_circle) > 1e-6:
            cusp_on_circle = False
    print(f"   {complex(lam):+.4f}   u = {complex(u1):+.4f}, {complex(u2):+.4f}   "
          f"|u1|={abs(u1):.5f}   {sector}")
print(f"\n   all 14 cuspidal u on |u| = 1/sqrt(q) = {float(res_circle):.5f}:  {cusp_on_circle}   "
      f"(Deligne 1974 = sec.13.1.1)")
print("   Eisenstein lambda=3 gives the REAL root u=1 (|u|=1) -- the photon/DC backbone.")

# -----------------------------------------------------------------------------
# PART B -- honest catch #2: the critical line is BASE-DEPENDENT.
#   The proven cuspidal circle |u| = 1/sqrt(q) maps to Re(s) = log_b(sqrt q) under
#   u = b^(-s).  |x|=1 (Re(s)=0) is the Eisenstein u=1 mode in EVERY base.
# -----------------------------------------------------------------------------
print("\n PART B.  Where does each locus sit, base by base?   (u = b^(-s)  =>  Re(s) = -log_b|u|)")
print("   base b      cuspidal circle |u|=1/sqrt2      Eisenstein u=1      Eisenstein u=1/2")
print("   " + "-" * 74)
bases = [("q = 2  (Ihara->Dirichlet, THM)", RR(2)),
         ("e      (natural)", RR(e)),
         ("phi    (golden ladder)", golden)]
for name, b in bases:
    re_cusp = float(-log(res_circle) / log(b))      # = log_b(sqrt q)
    re_eis1 = float(-log(RR(1)) / log(b))            # u=1  -> 0 always
    re_eishalf = float(-log(RR(1)/q) / log(b))       # u=1/q -> log_b(q)
    print(f"   {name:32s}  Re(s)={re_cusp:+.4f}        Re(s)={re_eis1:+.4f}        Re(s)={re_eishalf:+.4f}")
print("   --> The proven critical line is 1/2 ONLY in base q=2. In base phi it is 0.7202.")
print("   --> Re(s)=0 (|x|=1, the BEAD line) is the EISENSTEIN u=1 photon mode in every base,")
print("       i.e. the SMOOTH spine with no Ramanujan bound (0006) -- NOT the cuspidal circle.")

# -----------------------------------------------------------------------------
# PART C -- honest catch #1: a functional equation does NOT give RH.
#   A palindromic (self-inversive, g_n = g_{-n}) polynomial can have roots ON or OFF
#   the unit circle. Symmetry alone fixes only that roots come in pairs {z, 1/z}.
# -----------------------------------------------------------------------------
print("\n PART C.  Functional equation (g_n = g_{-n}) does NOT imply zeros on |x|=1:")
Rx = PolynomialRing(QQ, 'x')
x = Rx.gen()
witnesses = [
    ("x^2 - 3x + 1   (palindromic)", x**2 - 3*x + 1),     # roots real, off |x|=1
    ("x^2 + x + 1    (palindromic)", x**2 + x + 1),        # roots = cube roots of unity, ON |x|=1
]
for label, poly in witnesses:
    roots = poly.roots(CDF, multiplicities=False)
    mods = [abs(r) for r in roots]
    on = all(abs(m - 1) < 1e-9 for m in mods)
    print(f"   {label:34s} roots |.| = {[round(float(m),4) for m in mods]}   "
          f"all on |x|=1? {on}")
print("   --> Both are palindromic (self-inversive); one has roots on |x|=1, one does not.")
print("       So the functional equation gives zero-SYMMETRY about the line, not zeros ON it.")

# -----------------------------------------------------------------------------
# PART D -- the seed's concrete g_n test: g_n = (137/144)^n.
# -----------------------------------------------------------------------------
print("\n PART D.  The seed's transmission g_n = (137/144)^n  --  is it the s<->-s mirror?")
t = QQ(137)/144      # transmission
rfl = QQ(7)/144      # reflection
print(f"   transmission 137/144 = {float(t):.6f} ,  reflection 7/144 = {float(rfl):.6f} ,"
      f"  sum = {float(t+rfl):.6f}  (unitary, =1: {t+rfl==1})")
print(f"   g_n = (137/144)^n  =>  g_{{-n}} = (144/137)^n .  g_n = g_{{-n}}?  "
      f"{t == 1/t}  (palindromic FAILS)")
print(f"   g_n * g_{{-n}} = 1 always (that is the m(n)m(-n)=m_e^2 mass mirror, phi^n*phi^-n=1),")
print(f"   but the RESIDUE mirror g_n=g_{{-n}} needs a DIFFERENT g_n than transmission.")
print(f"   is reflection the reciprocal of transmission?  (137/144)*(7/144) = {float(t*rfl):.6f} "
      f"(=/=1) -> unitary split is NOT the s<->-s mirror.")

# Euler-product zeta_L: where are its poles?  factor n vanishes when phi^(-ns)(137/144)^n=1
#   => phi^(-s) = 144/137 => s = -ln(144/137)/ln(phi)  (same Re(s) for every n).
s_pole = float(-log(RR(144)/137) / log(golden))
print(f"\n   Euler-product zeta_L = prod (1 - phi^(-ns)(137/144)^n)^(-1):")
print(f"     every factor contributes POLES on the vertical line Re(s) = {s_pole:+.4f} "
      f"(verified: BEAD toy pole -0.1036).")
print(f"     a convergent Euler product is nonzero -> zeta_L has NO zeros as written;")
print(f"     there is no zero set for an 'RH' to constrain without a completed continuation.")

# -----------------------------------------------------------------------------
# PART E -- synthesis.
# -----------------------------------------------------------------------------
print("\n" + "=" * 78)
print(" SYNTHESIS")
print("=" * 78)
print(" * The ONLY framework object with a theorem-grade ZERO set is the Ihara zeta of")
print("   B_2(167): cuspidal zeros on |u|=1/sqrt(q) by Deligne (sec.13.1.1).  zeta_L's")
print("   genuine content IS that object in the phi-base -- answering 0007's own question.")
print(" * Catch #2 (base-dependence): the proven line is 1/2 only in base q=2; in base phi")
print("   the same circle sits at 0.7202, and Re(s)=0 (the BEAD line) is the Eisenstein")
print("   u=1 photon mode -- the smooth spine with NO Ramanujan bound (the 0006 residue).")
print(" * Catch #1: a functional equation gives zero-symmetry, not zeros-on-the-line.")
print(" * The seed's g_n=(137/144)^n is not palindromic; the unitary split is not the mirror;")
print("   the Euler-product zeta_L has poles, not zeros.")
print(" => LEAD 1, as framed, REFORMULATES the 0006 wall (the unbounded Eisenstein/zeta")
print("    spine) rather than bypassing it.  The base change e->phi is the real content,")
print("    and it is exactly the open identification gap -- not a free reparametrization.")
print("=" * 78)
