"""169: mirror margin components on L in (0, 3.2], two taper widths.
Registered 2026-07-05 (P-smallL, proof.md). Computes margin(L) =
2*M0^2 + (1/pi)*int_{(0,tau0]} ghat^2 k - 2*comb for the mirror mode
cosh(w/2)*beta(w), cos^2 edge taper, delta in {1/4, 3/20} (min with L/4).
k(tau) = Re digamma(1/4 + i tau/2) - ln pi. Raw table to _out/."""

import json, math
import mpmath as mp

mp.mp.dps = 30

LNPI = mp.log(mp.pi)

def k_arch(tau):
    return mp.re(mp.digamma(mp.mpf(1)/4 + mp.mpc(0, tau)/2)) - LNPI

TAU0 = mp.findroot(k_arch, 6.28)

def beta(w, L, dmax):
    d = min(L/4, dmax)
    rIn, rOut = L/2 - d, L/2
    a = abs(w)
    if a <= rIn: return mp.mpf(1)
    if a >= rOut: return mp.mpf(0)
    return mp.cos(mp.pi/2 * (a - rIn)/d)**2

def M0(L, dmax):
    return 2*mp.quad(lambda w: mp.cosh(w/2)**2 * beta(w, L, dmax), [0, L/2 - min(L/4,dmax), L/2])

def ghat(tau, L, dmax):
    return 2*mp.quad(lambda w: mp.cosh(w/2)*beta(w, L, dmax)*mp.cos(tau*w),
                     [0, L/2 - min(L/4,dmax), L/2])

def near(L, dmax):
    return (1/mp.pi)*mp.quad(lambda t: ghat(t, L, dmax)**2 * k_arch(t), [0, 2, 4, float(TAU0)])

def comb(L, dmax):
    x = mp.e**L
    total = mp.mpf(0)
    n = 2
    while n <= x:
        f = mp.mpf(0)
        m = n
        p = None
        for q in range(2, n+1):
            if n % q == 0:
                p = q; break
        pw = p
        while pw < n: pw *= p
        if pw == n:
            f = mp.log(p)
        if f != 0:
            u = mp.log(n)
            ac = 2*mp.quad(lambda w: mp.cosh(w/2)*beta(w,L,dmax)*mp.cosh((w+u)/2)*beta(w+u,L,dmax)
                           if abs(w+u) < L/2 else mp.mpf(0), [max(-L/2, -L/2-u), 0, L/2])/2
            ac = mp.quad(lambda w: mp.cosh(w/2)*beta(w,L,dmax)*mp.cosh((w+u)/2)*beta(w+u,L,dmax),
                         [-L/2, min(L/2, L/2-u)]) if u < L else mp.mpf(0)
            total += f/mp.sqrt(n) * ac
        n += 1
    return total

rows = []
Ls = [0.05,0.1,0.2,0.3,0.4,0.5,0.6,0.693,0.8,1.0,1.2,1.6,2.0,2.4,2.8,3.2]
for dmax_name, dmax in [("1/4", mp.mpf(1)/4), ("3/20", mp.mpf(3)/20)]:
    for L in Ls:
        L = mp.mpf(L)
        m0 = M0(L, dmax)
        nb = near(L, dmax)
        cb = comb(L, dmax)
        margin = 2*m0**2 + nb - 2*cb
        rows.append(dict(taper=dmax_name, L=float(L), M0=float(m0),
                         pole=float(2*m0**2), near=float(nb), comb=float(cb),
                         margin=float(margin)))
        print(f"taper={dmax_name:5s} L={float(L):5.3f} M0={float(m0):9.6f} "
              f"pole={float(2*m0**2):10.6f} near={float(nb):10.6f} "
              f"comb={float(cb):10.6f} margin={float(margin):10.6f}")

out = dict(script="169_small_L_margin", tau0=float(TAU0), rows=rows)
with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/169_small_L_margin.json", "w") as f:
    json.dump(out, f, indent=1)
print("tau0 =", float(TAU0))
