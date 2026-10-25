"""
340_weil_form_payment_structure.sage -- 2026-09-11

THE SWING'S MEASUREMENT.  Best guess (route file 7, tonight): W_x(g) = ||T_x g||_G^2, a norm
whose CONSTANT-MODE part is the pole term 2 M_0^2 (the photon), whose cuspidal part is the
archimedean/Levy energy, and whose off-diagonal Hecke part is the prime comb.  A norm fixes
the RELATIVE WEIGHTS of its parts, so the mechanism is testable on the kernel's own object:

    weilForm x g = 2 poleMoment(g)^2 + (1/pi) int_0^inf cosTransform(g)^2 archKernel - 2 primeComb(x,g)
    poleMoment g = int g(w) e^{-w/2} dw            (RiemannHypothesis/WeilForm.lean:76)
    archKernel t = Re psi(1/4 + i t/2) - log pi     (:86)
    primeComb x g = sum_{n<=x} Lambda(n) n^{-1/2} A_g(log n),  A_g = autocorrelation  (:90)

Receipt 205 split primeComb into perfect-square teeth (the Eisenstein / parabolic channel,
Kronecker-Hurwitz weight H(0) = -1/12, receipt 206) and non-square teeth, on the tapered
mirror carrier g = cosh(w/2) * taper, L = log x in {2,4,6,8,10,12}.  It did not compare the
channels with the pole and archimedean terms.  This receipt does, with the same carrier.

Predictions registered BEFORE the run; falsifiers named.
  P1  Reproduce 205's comb, comb_square, comb_nonsquare at each L to < 1e-4 relative.
  P2  Parseval: (1/pi) int_0^inf ghat^2 = int g^2 to < 1e-6 relative (quadrature is honest).
  P3  W > 0 at every L (stability, certified on (1, 4.99] i.e. L <= 1.607 by arb; here the
      carrier windows are wider -- receipt 180b's margins are the reference).
  D1  "pole pays the squares":    2 M_0^2  ~  2 comb_square      -- PREDICT: FALSE by ~two
      orders of magnitude (205's square share is 0.8-13%).
  D2  "pole pays everything":     2 M_0^2  ~  2 comb + |E|, E < 0 -- PREDICT: TRUE to within
      the stability margin; and E < 0 because ghat concentrates at small tau where k < 0.
  If D2 holds, the mechanism's dictionary is: the photon (constant mode) carries nearly the
  whole norm; primes and archimedean nearly cancel it; W is the residual -- the knife.
  Record the fraction  2M_0^2 / (2 comb + |E|)  and the margin  W / 2M_0^2  at each L.
"""

import json, os, math
import numpy as np
from scipy.special import psi as spsi

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "340_weil_form_payment_structure"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def rowj(tag, **kw):
    d = {"tag": tag}
    for k, v in kw.items():
        if isinstance(v, bool) or v is None:
            d[k] = v
        elif isinstance(v, (int, np.integer)):
            d[k] = int(v)
        elif isinstance(v, (float, np.floating)):
            d[k] = float(v)
        else:
            d[k] = str(v)
    JSONL.write(json.dumps(d) + "\n")
    JSONL.flush()

PIf = float(pi)
LOGPI = math.log(PIf)

# ---- the 205 carrier, verbatim
def delta_of(L):
    return min(L / 4.0, 0.15)

def g_np(w, L, delta):
    rIn = L / 2 - delta
    rOut = L / 2
    a = np.abs(w)
    out = np.cosh(w / 2)
    tap = np.ones_like(w)
    mid = (a > rIn) & (a < rOut)
    tap[a >= rOut] = 0.0
    tap[mid] = np.cos(PIf / 2 * (a[mid] - rIn) / delta) ** 2
    return out * tap

def autocorr_grid(L, delta, hw=2e-4):
    w = np.arange(-L / 2, L / 2 + hw, hw)
    gw = g_np(w, L, delta)
    ug = np.arange(0.0, L + 5 * hw, 20 * hw)
    A = np.empty_like(ug)
    for i, u in enumerate(ug):
        gshift = g_np(w + u, L, delta)
        A[i] = np.trapz(gw * gshift, dx=hw)
    return w, gw, ug, A

def sieve_lambda(N):
    N = int(N)
    lam = np.zeros(N + 1)
    is_comp = np.zeros(N + 1, dtype=bool)
    for p in range(2, N + 1):
        if not is_comp[p]:
            lp = float(np.log(p))
            pk = p
            while pk <= N:
                lam[pk] = lp
                pk *= p
            is_comp[p * p::p] = True
    return lam

REF205 = {r["L"]: r for r in json.load(open(os.path.join(OUT, "205_weil_comb_orbit_channels.json")))["rows"]}

def simpson_w(n, h):
    w = np.ones(n)
    w[1:-1:2] = 4
    w[2:-1:2] = 2
    return w * h / 3.0

say("=" * 100)
say("PAYMENT STRUCTURE OF weilForm ON THE 205 CARRIER  g = cosh(w/2) * taper,  x = e^L")
say("=" * 100)
say("%-5s %12s %12s %12s %12s %12s %12s | %8s %8s %9s"
    % ("L", "2M0^2", "E_arch", "2comb_sq", "2comb_nsq", "W", "W/2M0^2", "D1 ratio", "D2 ratio", "parseval"))
for Lf in [2.0, 4.0, 6.0, 8.0, 10.0, 12.0]:
    L = float(Lf)
    delta = delta_of(L)
    w, gw, ug, A = autocorr_grid(L, delta)
    hw = w[1] - w[0]
    # pole moment  M0 = int g e^{-w/2}
    M0 = float(np.trapz(gw * np.exp(-w / 2), dx=hw))
    # cos transform on a tau grid; Simpson weights, odd point count
    ntau = 200001
    tmax = 400.0
    tau = np.linspace(0.0, tmax, ntau)
    # ghat(tau) = int g cos(tau w) dw  -- do it in chunks to bound memory
    ghat = np.empty_like(tau)
    CH = 4000
    for i in range(0, ntau, CH):
        tt = tau[i:i + CH]
        ghat[i:i + CH] = (np.cos(np.outer(tt, w)) * gw).sum(axis=1) * hw
    sw = simpson_w(ntau, tau[1] - tau[0])
    parseval_lhs = float(np.sum(sw * ghat ** 2)) / PIf
    parseval_rhs = float(np.trapz(gw ** 2, dx=hw))
    pars = abs(parseval_lhs - parseval_rhs) / parseval_rhs
    k = np.real(spsi(0.25 + 0.5j * tau)) - LOGPI
    E = float(np.sum(sw * ghat ** 2 * k)) / PIf
    # prime comb, split (205 verbatim)
    x = float(np.exp(L))
    lam = sieve_lambda(x)
    ns = np.nonzero(lam)[0]
    ns = ns[ns >= 2]
    us = np.log(ns.astype(float))
    keep = us < L
    ns, us = ns[keep], us[keep]
    Avals = np.interp(us, ug, A)
    terms = lam[ns] / np.sqrt(ns.astype(float)) * Avals
    sq = np.array([int(math.isqrt(int(n))) ** 2 == int(n) for n in ns])
    comb = float(terms.sum())
    comb_sq = float(terms[sq].sum())
    comb_nsq = float(terms[~sq].sum())
    ref = REF205[Lf]
    rel205 = max(abs(comb - ref["comb"]) / abs(ref["comb"]),
                 abs(comb_sq - ref["comb_square"]) / abs(ref["comb_square"]))
    W = 2 * M0 ** 2 + E - 2 * comb
    d1 = (2 * M0 ** 2) / (2 * comb_sq)
    d2 = (2 * M0 ** 2) / (2 * comb + abs(E)) if E < 0 else (2 * M0 ** 2 + E) / (2 * comb)
    say("%-5.1f %12.5g %12.5g %12.5g %12.5g %12.5g %12.3e | %8.2f %8.5f %9.1e"
        % (L, 2 * M0 ** 2, E, 2 * comb_sq, 2 * comb_nsq, W, W / (2 * M0 ** 2), d1, d2, pars))
    rowj("window", L=L, x=x, M0=M0, two_M0_sq=2 * M0 ** 2, E_arch=E, comb=comb,
         comb_square=comb_sq, comb_nonsquare=comb_nsq, W=W, W_over_pole=W / (2 * M0 ** 2),
         D1_pole_over_squares=d1, D2_pole_over_comb_plus_absE=d2,
         E_negative=bool(E < 0), parseval_rel=pars, rel_vs_205=rel205,
         margin_180b=ref.get("margin_cell"), W_positive=bool(W > 0))
say("")
say("columns: E_arch = (1/pi) int ghat^2 k ;  D1 = 2M0^2 / 2comb_square ;  D2 = 2M0^2 / (2comb + |E|) when E < 0")
say("reproduction of 205's comb/comb_square: max rel dev over L = see jsonl rel_vs_205")
say("")
say("done")
JSONL.close()
LOG.close()
