"""
268b_goldstone_radical_gate.sage (2026-09-02)
Prime-side check that g_Phi = 2 Phi is in the RADICAL of the Weil form: the polarization
B(g_Phi, h) = 2 M0(g_Phi) M0(h) + (1/pi) int_0^inf Xi(t) hhat(t) k(t) dt - sum_n Lambda(n) n^{-1/2} [A_{g_Phi,h}(log n) + A_{h,g_Phi}(log n)]
must vanish for every h (zero side: sum_rho Xi(gamma_rho) hhat(gamma_rho) = 0). h = the x = 3 minimizer
(263.minimizers_mp) and h = a raised cosine of half-width 0.5. Receipt: _out/268b_goldstone_radical_gate.json
"""
import json, os, importlib.util, importlib.machinery
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
_l = importlib.machinery.SourceFileLoader("m263", os.path.join(HERE, "263_emap_radical_test.sage"))
m263 = importlib.util.module_from_spec(importlib.util.spec_from_loader("m263", _l)); _l.exec_module(m263)
mp.mp.dps = 30


def Phi(u, N=80):
    u = abs(mp.mpf(u)); e2u = mp.exp(2 * u)   # Phi is even; the series converges fast only for u >= 0
    return sum((2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2u) for n in range(1, N + 1))


def gPhi(u):
    return 2 * Phi(u)


def Xi(tau):
    s = mp.mpf(1) / 2 + 1j * mp.mpf(tau)
    return mp.re(mp.mpf(1) / 2 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))


def karch(tau):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(tau) / 2)) - mp.log(mp.pi)


def prime_powers(nmax):
    out = []
    for n in range(2, nmax + 1):
        m, q = n, 2; pp = None
        while q * q <= m:
            if m % q == 0:
                k = m
                while k % q == 0: k //= q
                pp = q if k == 1 else None; break
            q += 1
        if pp is None and all(n % q for q in range(2, int(n ** 0.5) + 1)): pp = n
        if pp: out.append((n, pp))
    return out


def polarization(h, a_h, hhat):
    """B(gPhi, h) on the prime side; h supported in [-a_h, a_h]."""
    M0P = mp.quad(lambda u: gPhi(u) * mp.exp(-u / 2), [-3, -1, 0, 1, 3])
    M0h = mp.quad(lambda w: h(w) * mp.exp(-w / 2), [-a_h, 0, a_h])
    arch = mp.quad(lambda t: Xi(t) * hhat(t) * karch(t), [0, 5, 15, 30, 60, 120, 250]) / mp.pi
    comb = mp.mpf(0)
    for n, p in prime_powers(60):
        ln = mp.log(n)
        A1 = mp.quad(lambda u: gPhi(u) * h(u + ln), [-a_h - ln, -ln, a_h - ln])   # A_{Phi,h}(ln) = int Phi(u) h(u+ln)
        A2 = mp.quad(lambda w: h(w) * gPhi(w + ln), [-a_h, 0, a_h])              # A_{h,Phi}(ln)
        comb += mp.log(p) / mp.sqrt(n) * (A1 + A2)
    B = 2 * M0P * M0h + arch - comb
    return dict(M0_Phi=float(M0P), M0_h=float(M0h), pole=float(2 * M0P * M0h), arch=float(arch), comb=float(comb), B=float(B),
                relative=float(B / (abs(2 * M0P * M0h) + abs(arch) + abs(comb))))


res = {}
# h1: the x = 3 minimizer
a_f, vecs = m263.minimizers_mp(3.0, N=28, dps=40, nvec=1); mp.mp.dps = 30
a = mp.mpf(a_f); c = [mp.mpf(float(v)) for v in vecs[0][1]]
def h1(w):
    w = mp.mpf(w)
    return sum(cj * mp.cos(j * mp.pi * w / a) for j, cj in enumerate(c)) if abs(w) < a else mp.mpf(0)
def h1hat(t):
    tot = mp.mpf(0)
    for j, cj in enumerate(c):
        b = j * mp.pi / a
        for s in (b, -b):
            uu = t + s
            tot += cj * (a if abs(uu) < mp.mpf(10) ** (-25) else mp.sin(uu * a) / uu)
    return tot
res["h_minimizer_x3"] = polarization(h1, a, h1hat)
print("B(Phi, g_3):", res["h_minimizer_x3"], flush=True)
# h2: raised cosine half-width 1/2
ah = mp.mpf(1) / 2
def h2(w):
    w = mp.mpf(w)
    return mp.cos(mp.pi * w / (2 * ah)) ** 2 if abs(w) < ah else mp.mpf(0)
def h2hat(t):
    return mp.quad(lambda w: h2(w) * mp.cos(t * w), [-ah, 0, ah])
res["h_raised_cosine_0p5"] = polarization(h2, ah, h2hat)
print("B(Phi, raised cosine):", res["h_raised_cosine_0p5"], flush=True)
json.dump(res, open(os.path.join(HERE, "_out", "268b_goldstone_radical_gate.json"), "w"), indent=1)
