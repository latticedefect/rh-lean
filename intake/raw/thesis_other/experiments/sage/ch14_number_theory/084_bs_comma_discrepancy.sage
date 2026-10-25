#!/usr/bin/env sage
# =============================================================================
# 084 (task #10, the registered design executed): THE BEURLING-SELBERG
# COMMA DISCREPANCY — 066b's named-not-built multiscale/discrepancy
# instrument, built from Murty-Prabhu's worked template (their SS2.3 +
# eq. 6-12); the price-tag inequality rebuilt as an effective
# discrepancy bound; THE WALL GIVEN COORDINATES (per frequency x scale).
#
# THE OBJECT: the comma set near the diagonal — the S-unit lags
# u_q = |log q|, q in the S-unit group (S = {2,3,5}, |S| = 3 SERIAL per
# the machine rules), 0 < u <= U0, height cap H = |a|log2 + |b|log3 +
# |c|log5 <= 60 (DISCLOSED; 078's convention). 066b: the density near 0
# is hierarchically rough — no atom extraction; the honest instrument is
# multiscale DISCREPANCY, and Beurling-Selberg sandwiches are exactly
# that technology (one-sided band-limited, exact cost 1/(M+1)).
#
# CONVENTIONS REGISTERED:
#  * the mu-sign: sgn(q) = (-1)^{omega(q)}, omega = # distinct primes in
#    q — the anti-coherent/det-class sign (040's fingerprint; 079 bar-i).
#  * per dyadic scale j: the circle has period P_j = 2^{-j+1}; commas
#    with u in (0, P_j] wrap once; the counted interval I_j =
#    (P_j/4, P_j/2] (the dyadic window, mapped to [1/4, 1/2) of the
#    circle).
#  * the Selberg pair built by Vaaler's recipe: psi(x) = -SUM_j
#    sin(2pi jx)/(pi j); V_M = the v-multiplied truncation with
#    VAALER'S MULTIPLIER v(t) = pi t(1-t)cot(pi t) + t; Delta_M = the
#    Fejer kernel; S_pm = (b-a) + V_M(x-b) - V_M(x-a) +-
#    (1/(2(M+1)))[Delta_M(x-a) + Delta_M(x-b)].
#
# REGISTERED (the design block, README):
#  P-1 (INSTRUMENT RAILS FIRST — the diagonal-even-probe lesson): on a
#      dense grid: (a) S- <= chi <= S+ everywhere; (b) hat S_pm(0) =
#      |I| +- 1/(M+1); (c) |hat S_pm(m) - hat chi(m)| <= 1/(M+1);
#      then the two count routes (direct SUM S(x_c) vs the harmonic
#      assembly SUM hat S(m) W_m) agree — NO comma touches the
#      instrument before these pass.
#  P-2 (the M-trade): the BS bound per scale = N_j/(M+1) +
#      SUM_m |hat S(m)||W_m| reproduces the (A/M + M*B)-shaped trade
#      with a measurable optimum M*.
#  P-3 (THE CORE — the wall, localized): |W_m(j)|/sqrt(N_j) across
#      m <= 64 x scales j, UNSIGNED and MU-SIGNED, against a Poisson
#      null of matched per-scale population. Flat O(1) = RH-grade
#      sqrt-cancellation at that (m, j); systematic growth = structure.
#      Either way: the first per-frequency, per-scale MAP of where the
#      mm lives (078 priced the aggregate; this localizes it).
#  P-4 (the Franel face): the per-scale ACTUAL discrepancy (exact
#      count vs uniform share) in sqrt(N_j) units, vs the BS-certified
#      bound at M* — the certificate's price against truth, per scale.
#  CONTROLS: the Poisson null (same pipeline); low-stat scales flagged;
#      signed-vs-unsigned both reported.
#  THE HONEST BOUNDARY (032-class, registered): the instrument
#      MEASURES; it cannot prove the mm. A flat P-3 table is
#      consistency, never evidence. The wall stays where 078 priced it
#      — now with coordinates.
# =============================================================================
import numpy as np
import json, os, functools
print = functools.partial(print, flush=True)

OUT = os.path.join(os.path.dirname(__file__), "_out")
rng = np.random.default_rng(int(167))

print("="*74)
print("084: THE BS COMMA DISCREPANCY — the wall given coordinates")
print("="*74)

# ---------------- the Selberg pair (Vaaler recipe) -----------------------------
def vaaler_v(t):
    t = np.asarray(t, dtype=float)
    return np.pi*t*(1.0-t)/np.tan(np.pi*t) + t

def selberg_pair_coeffs(a, b, M):
    """Fourier coefficients hat S_pm(m), m = 0..M, for the interval
    [a, b] on the unit circle (real cosine/sine form returned as
    complex hat S(m) with S(x) = sum_{|m|<=M} hat S(m) e(mx))."""
    j = np.arange(1, M+1)
    vj = vaaler_v(j/(M+1.0))
    # V_M(x) = -sum_j (v_j/(pi j)) sin(2pi j x):
    #   complex coeffs of V at +-j: V_hat(j) = -v_j/(pi j) * (1/(2i)) =
    #   +i v_j/(2 pi j); V_hat(-j) = -i v_j/(2 pi j).
    # S_pm(x) = (b-a) + V(x-b) - V(x-a)
    #           +- (1/(2(M+1))) [Delta(x-a) + Delta(x-b)],
    # Delta_hat(j) = 1 - |j|/(M+1).
    Sh_p = np.zeros(M+1, dtype=complex)
    Sh_m = np.zeros(M+1, dtype=complex)
    Sh_p[0] = (b - a) + 1.0/(M+1.0)
    Sh_m[0] = (b - a) - 1.0/(M+1.0)
    for mi in range(1, M+1):
        vfac = 1j*vj[mi-1]/(2*np.pi*mi)
        Vterm = vfac*(np.exp(-2j*np.pi*mi*b) - np.exp(-2j*np.pi*mi*a))
        Dterm = (1.0 - mi/(M+1.0))*(np.exp(-2j*np.pi*mi*a)
                                    + np.exp(-2j*np.pi*mi*b))/(2*(M+1.0))
        Sh_p[mi] = Vterm + Dterm
        Sh_m[mi] = Vterm - Dterm
    return Sh_p, Sh_m

def eval_trig(Sh, x):
    M = len(Sh) - 1
    out = np.full(len(x), float(np.real(Sh[0])))
    for mi in range(1, M+1):
        out += 2.0*np.real(Sh[mi]*np.exp(2j*np.pi*mi*x))
    return out

# ---------------- P-1: the instrument rails ------------------------------------
print("\n[P-1] instrument rails (no comma until these pass):")
a_t, b_t = 0.25, 0.5
ok_all = True
for M in (8, 16, 32, 64):
    Sp, Sm = selberg_pair_coeffs(a_t, b_t, M)
    xg = np.linspace(0, 1, 200*(M+1), endpoint=False)
    chi = ((xg >= a_t) & (xg < b_t)).astype(float)
    vp = eval_trig(Sp, xg); vm = eval_trig(Sm, xg)
    one_sided = (np.min(vp - chi) > -1e-9) and (np.max(vm - chi) < 1e-9)
    cond_b = (abs(np.real(Sp[0]) - (b_t-a_t) - 1/(M+1.0)) < 1e-12 and
              abs(np.real(Sm[0]) - (b_t-a_t) + 1/(M+1.0)) < 1e-12)
    mi = np.arange(1, M+1)
    chih = (np.exp(-2j*np.pi*mi*b_t) - np.exp(-2j*np.pi*mi*a_t))/(-2j*np.pi*mi)
    defp = np.max(np.abs(Sp[1:] - chih))*(M+1.0)
    defm = np.max(np.abs(Sm[1:] - chih))*(M+1.0)
    okM = one_sided and cond_b and defp <= 1.0+1e-9 and defm <= 1.0+1e-9
    ok_all &= okM
    print("   M=%3d : one-sided %s ; hatS(0) = |I| +- 1/(M+1) %s ;"
          " coeff-defect x(M+1) = %.3f/%.3f (<=1) %s"
          % (M, one_sided, cond_b, defp, defm, "PASS" if okM else "FAIL"))
assert ok_all, "instrument rails failed — fix the recipe before any comma"

# ---------------- the commas ----------------------------------------------------
print("\n[the commas] S = {2,3,5}, height cap H = 60 (disclosed), serial:")
H = 60.0
l2, l3, l5 = np.log(2.0), np.log(3.0), np.log(5.0)
A = np.arange(-int(H/l2), int(H/l2)+1)
B = np.arange(-int(H/l3), int(H/l3)+1)
C = np.arange(-int(H/l5), int(H/l5)+1)
AA, BB, CC = np.meshgrid(A, B, C, indexing='ij')
HT = np.abs(AA)*l2 + np.abs(BB)*l3 + np.abs(CC)*l5
LQ = AA*l2 + BB*l3 + CC*l5
keep = (HT <= H) & (np.abs(LQ) > 1e-15) & (np.abs(LQ) <= 0.5)
u_all = np.abs(LQ[keep])
om = ((AA[keep] != 0).astype(int) + (BB[keep] != 0).astype(int)
      + (CC[keep] != 0).astype(int))
sgn = (-1.0)**om
# each |log q| appears for q and 1/q — dedupe by keeping LQ > 0
pos = LQ[keep] > 0
u_all = u_all[pos]; sgn = sgn[pos]
print("   commas with 0 < log q <= 0.5 at H <= 60: N = %d ; signed sum"
      " fraction = %+0.4f" % (len(u_all), float(np.sum(sgn))/len(u_all)))

# ---------------- the per-scale map ---------------------------------------------
MS = 64
SCALES = list(range(2, 9))                  # P_j = 2^{-j+1}: u-windows 0.125..0.002
print("\n[P-3] THE MAP — sqrt-cancellation ratios max_m |W_m|/sqrt(N) per"
      " scale (m-bands: 1-8, 9-32, 33-64), unsigned / mu-signed / Poisson:")
print("   j   P_j      N_j  |  u1-8   u9-32  u33-64 |  s1-8   s9-32  s33-64"
      " |  p1-8   p9-32  p33-64")
MAP = {}
for j in SCALES:
    Pj = 2.0**(-j+1)
    sel = u_all <= Pj
    Nj = int(np.sum(sel))
    if Nj < 12:
        print("   %d  %.5f  %5d  | LOW-STAT, skipped" % (j, Pj, Nj))
        continue
    x = (u_all[sel]/Pj) % 1.0
    sg = sgn[sel]
    xp = rng.random(Nj)                     # the Poisson null, matched N
    mi = np.arange(1, MS+1)
    E = np.exp(2j*np.pi*np.outer(mi, x))
    Wu = E @ np.ones(Nj); Ws = E @ sg
    Wp = np.exp(2j*np.pi*np.outer(mi, xp)) @ np.ones(Nj)
    nrm = np.sqrt(Nj)
    def bands(W):
        return (float(np.max(np.abs(W[0:8]))/nrm),
                float(np.max(np.abs(W[8:32]))/nrm),
                float(np.max(np.abs(W[32:64]))/nrm))
    bu, bs, bp = bands(Wu), bands(Ws), bands(Wp)
    MAP[j] = dict(N=Nj, unsigned=bu, signed=bs, poisson=bp,
                  Wu=np.abs(Wu).tolist(), Ws=np.abs(Ws).tolist())
    print("   %d  %.5f  %5d  | %6.2f %6.2f %6.2f | %6.2f %6.2f %6.2f"
          " | %6.2f %6.2f %6.2f"
          % (j, Pj, Nj, *bu, *bs, *bp))

# ---------------- P-2/P-4: the trade + the certificate's price -----------------
print("\n[P-2/P-4] per scale: actual discrepancy vs the BS-certified bound"
      " (interval I = [1/4,1/2) of the scale circle), M-swept:")
print("   j    N_j   disc_actual/sqrtN |  bound/sqrtN at M = 8/16/32/64"
      "   M*")
for j in sorted(MAP):
    Pj = 2.0**(-j+1)
    sel = u_all <= Pj
    Nj = int(np.sum(sel))
    x = (u_all[sel]/Pj) % 1.0
    cnt = float(np.sum((x >= 0.25) & (x < 0.5)))
    disc = (cnt - 0.25*Nj)/np.sqrt(Nj)
    Wu_full = np.exp(2j*np.pi*np.outer(np.arange(1, MS+1), x)) @ np.ones(Nj)
    bnds = []
    for M in (8, 16, 32, 64):
        Sp, Sm = selberg_pair_coeffs(0.25, 0.5, M)
        tail = sum(2*abs(Sp[mi])*abs(Wu_full[mi-1]) for mi in range(1, M+1))
        bnds.append((Nj/(M+1.0) + tail)/np.sqrt(Nj))
    Mstar = (8, 16, 32, 64)[int(np.argmin(bnds))]
    print("   %d  %5d      %+7.3f        |  %7.2f %7.2f %7.2f %7.2f"
          "   %d" % (j, Nj, disc, *bnds, Mstar))

print("""
[READING + THE HONEST BOUNDARY] The map above is the first
per-frequency, per-scale localization of the mm: each cell's
|W_m|/sqrt(N) is the sqrt-cancellation ratio of the comma quasicrystal
at frequency m and dyadic depth j — the Poisson columns calibrate the
O(1) randomness floor, and the mu-signed columns carry the price tag's
actual object (the anti-coherent sums). Structure (cells far above the
Poisson floor) marks WHERE the certificate must work; flat cells are
RH-grade at that station. P-2/P-4 price the certificate per scale: the
BS bound's optimum M* against the actual discrepancy — the gap between
them is the per-scale cost of band-limited one-sidedness (the 1/(M+1)
defect vs the harmonic tail). REGISTERED ONCE MORE: this instrument
MEASURES; nothing here proves persistence; a flat map is consistency,
never evidence (032). The wall stands where 078 priced it — it now has
coordinates. [Low-stat scales flagged; H = 60 cap disclosed; the sign
convention (-1)^omega registered as 040's anti-coherent face.]""")

json.dump(dict(N_total=len(u_all), H=H, scales={str(j): MAP[j] for j in MAP}),
          open(os.path.join(OUT, "084_bs_comma.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/084_bs_comma.json]")
