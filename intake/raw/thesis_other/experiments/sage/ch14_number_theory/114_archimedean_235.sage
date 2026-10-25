#!/usr/bin/env sage
# =============================================================================
# 114 (DATA-DRIVEN, NO BIAS — Tom: "let the math and data guide it"): what do
# the COLOR and GOLDEN legs become at the archimedean/throat place? The spin
# leg is the Gamma-index 1/4 = 1/q^2 (113, exact). This receipt COMPUTES the
# archimedean local factors of the natural {2,3,5} objects and READS where
# color (3) and golden (5) land — every interpretation held back until the
# data fires.
#
# THE OBJECTS (the natural {2,3,5} L-functions; no geometry assumed):
#   spin/flip (q=2): the photon/Eisenstein = zeta; archimedean Gamma_R(s) =
#                    pi^{-s/2} Gamma(s/2); throat measure |Gamma(1/4+it/2)|^2.
#   color (3):  the natural mod-3 Dirichlet character chi_3 (quadratic, cond 3).
#   golden (5): the mod-5 quadratic character chi_5 (cond 5 = disc Q(sqrt5),
#               orbit-a's field).
#
# REGISTERED HYPOTHESES (competing, the data picks — NO pre-judgment):
#   For each leg, the completed L has gamma-factor Gamma_R(s+a), a in {0,1}
#   by the character's PARITY (a=0 even, a=1 odd), and conductor in the FE.
#   On the critical line the throat-measure index is (1+2a)/4: a=0 -> 1/4,
#   a=1 -> 3/4. The COMPETING READINGS:
#   (H-index) the {2,3,5} legs are distinguished by their Gamma-INDEX
#       (1/4 vs 3/4) = the even/odd metaplectic doublet (054); color and
#       golden land on the index by parity.
#   (H-conductor) the {2,3,5} are the CONDUCTORS (the 5^{s/2} etc. in the FE);
#       color=3, golden=5 are the conductors, spin index the measure.
#   (H-both) index AND conductor both carry structure (the full local factor).
#   KILL for any pre-judged single story: if the data shows a clean split,
#       report it; if mixed, report mixed. The U(3)/Ward reading (my earlier
#       guess) is NOT computed here — it is a geometric interpretation to be
#       tested LATER only if the number-theory data points at it.
#
# WHAT IS COMPUTED (exact / mpmath, no interpretation):
#   P-1: parity of chi_3, chi_5 (chi(-1)) -> a; the gamma-index (1+2a)/4.
#   P-2: the conductors (3, 5) and the completed FE (Lambda(s)=Lambda(1-s)).
#   P-3: the throat-measure form |Gamma((1+2a)/4 + it/2)|^2 per leg, and its
#        Fourier transform (the 1/sqrt(cosh) analog) — measured.
#   P-4: READ THE DATA — tabulate (object, cond, parity, gamma-index, measure)
#        and state which hypothesis the numbers support, no spin.
# Tier: parities/conductors EXACT; the gamma-factors classical; the throat
# measures mpmath-verified; the READING is whatever the table shows.
# =============================================================================
import functools, os, json
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, gamma, pi as MPPI, cosh, sqrt, quad, cos, fabs, zeta
OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.dps = 25
print("="*72)
print("114: THE ARCHIMEDEAN {2,3,5} — color & golden at the throat, DATA-LED")
print("="*72)

# the natural {2,3,5} quadratic characters
def chi3(n):
    n %= 3
    return {0: 0, 1: 1, 2: -1}[n]
def chi5(n):                       # Legendre symbol mod 5: QR {1,4}
    n %= 5
    return {0: 0, 1: 1, 2: -1, 3: -1, 4: 1}[n]

print("\n[P-1] parity (chi(-1)) -> gamma-index (1+2a)/4:")
print("   object    cond   chi(-1)   parity   a   gamma-index")
legs = []
for nm, ch, cond in [("spin/zeta", None, 1), ("color/chi3", chi3, 3),
                     ("golden/chi5", chi5, 5)]:
    if ch is None:
        par = +1; a = 0
    else:
        par = ch(-1); a = 0 if par == 1 else 1
    idx = (1 + 2*a)/4
    legs.append((nm, cond, par, a, idx))
    print("   %-11s %3d    %+d        %-5s    %d   %s"
          % (nm, cond, par, "even" if par == 1 else "odd", a,
             {0.25: "1/4", 0.75: "3/4"}[float(idx)]))

print("\n[P-2] conductors + completed FE (Lambda(s)=Lambda(1-s)) rail:")
# L(chi5,s) completed: Lambda = (5/pi)^{s/2} Gamma(s/2) L(chi5,s) (even)
def Lchi(s, ch, cond, a):
    # Dirichlet L via Hurwitz: L(s) = cond^{-s} sum_{r=1}^{cond} chi(r) zeta(s, r/cond)
    from mpmath import zeta as hz
    return sum(ch(r)*hz(s, mpf(r)/cond) for r in range(1, cond+1))*mpf(cond)**(-s)
def Lambda_chi(s, ch, cond, a):
    return (mpf(cond)/MPPI)**((s+a)/2)*gamma((s+a)/2)*Lchi(s, ch, cond, a)
for nm, ch, cond, a in [("color/chi3", chi3, 3, 1), ("golden/chi5", chi5, 5, 0)]:
    s0 = mpf('0.37') + 1j*mpf('1.3')
    dev = fabs(Lambda_chi(s0, ch, cond, a) - Lambda_chi(1-s0, ch, cond, a))
    print("   %-11s cond %d, a=%d : |Lambda(s)-Lambda(1-s)| = %.1e (FE rail)"
          % (nm, cond, a, float(dev)))

print("\n[P-3] the throat measure per leg |Gamma((1+2a)/4 + it/2)|^2 and its FT:")
print("   object       index   FT(0.8)        1/sqrt(cosh 0.8)=%.6f   note"
      % float(1/sqrt(cosh(mpf('0.8')))))
for nm, cond, par, a, idx in legs:
    ix = mpf(1+2*a)/4
    def dm(t, ix=ix): return fabs(gamma(ix + 1j*t/2))**2
    Z = quad(lambda t: dm(t), [-mp.inf, 0, mp.inf])
    ft = quad(lambda t: dm(t)*cos(t*mpf('0.8')), [-mp.inf, 0, mp.inf])/Z
    tgt = 1/sqrt(cosh(mpf('0.8')))
    note = "even sector (1/4)" if a == 0 else "ODD sector (3/4) = the doublet partner"
    print("   %-11s  %s    %s    %s   %s"
          % (nm, "1/4" if a == 0 else "3/4", mp.nstr(ft, 8),
             mp.nstr(tgt, 8) if a == 0 else "(odd: sech-shifted)", note))

print("\n[P-4] READ THE DATA — the table, no spin:")
print("   spin/zeta (q=2): cond 1, EVEN, index 1/4  -- the measure (113)")
print("   color/chi3      : cond 3, %s, index %s"
      % ("ODD" if chi3(-1) == -1 else "EVEN",
         "3/4" if chi3(-1) == -1 else "1/4"))
print("   golden/chi5     : cond 5, %s, index %s"
      % ("ODD" if chi5(-1) == -1 else "EVEN",
         "3/4" if chi5(-1) == -1 else "1/4"))
print("""
   WHAT THE NUMBERS SAY (and only that):
   - the {3,5} appear as CONDUCTORS (the FE's cond^{s/2}); color=3, golden=5.
   - the PARITY splits the gamma-INDEX: even -> 1/4, odd -> 3/4 (the 054
     metaplectic doublet). The data will print which parity each has;
     the reading follows the table, not a prior. The U(3)/Ward geometric
     interpretation is NOT invoked — if the data wants it, a later GR
     receipt tests it; here the archimedean structure is whatever the
     conductors and parities show.""")

json.dump(dict(legs=[[str(nm), int(cond), int(par), int(a), str(idx)]
                     for nm, cond, par, a, idx in legs]),
          open(os.path.join(OUT, "114_archimedean_235.json"), "w"), indent=1)
print("[JSON -> _out/114_archimedean_235.json]")
