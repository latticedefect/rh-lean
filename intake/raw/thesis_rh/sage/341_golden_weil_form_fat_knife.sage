"""
341_golden_weil_form_fat_knife.sage -- 2026-09-11

HARD SWING.  340: zeta's Weil form is a knife because its POLE pays the primes almost exactly.
A cuspidal L-function has no pole.  Compute the Weil form of the golden newform f_6 (level
167, a_2 = -phi) on the SAME windows as 340, in the SAME kernel normalisation, and compare.

Weil explicit formula on the autocorrelation A_g (transform ghat^2), kernel normalisation:
    W^L(g) = [poles] + (1/pi) int_0^inf ghat(t)^2 k_L(t) dt - 2 sum_{n<=x} Lambda_L(n) n^{-1/2} A_g(log n)
    k_L(t) = 2 Re (d/ds log gamma_L)(1/2 + i t),  gamma_L(s) = N^{s/2} prod_j Gamma_R(s + mu_j)
          = log N + sum_j [ Re psi((1/2 + mu_j + i t)/2) - log pi ]
Calibration: zeta has N = 1, mu = {0}:  k = Re psi(1/4 + it/2) - log pi  == RiemannHypothesis/WeilForm.lean:86.

  f_6 (weight 2, level 167, analytic normalisation):  gamma = N^{s/2} Gamma_C(s+1/2)
        = N^{s/2} Gamma_R(s+1/2) Gamma_R(s+3/2)   ->  mu = {1/2, 3/2},  no pole,
        Lambda_f(p^k) = (alpha^k + beta^k) log p,  alpha+beta = a_p/sqrt p, alpha beta = 1  (p != 167)
        bad prime 167: Lambda_f(167^k) = eps^k log 167, eps = -1.
  Sym^2 f_6:  conductor 167^2, gamma = Gamma_R(s+1) Gamma_C(s+1) -> mu = {1, 1, 2}, no pole,
        Lambda(p^k) = (alpha^{2k} + 1 + beta^{2k}) log p ; at 167: log 167 (Steinberg square).
  RS = zeta * Sym^2:  W^RS = W^zeta + W^Sym2   (Weil forms add over products).

Predictions registered BEFORE the run; falsifiers named.
  P1  W^{f_6} > 0 at both embeddings, every window (GRH on window, 334: zeros on line to T=20;
      ghat is concentrated well below tau = 20 for L >= 2 so the low zeros dominate).
  P2  FAT KNIFE: the relative margin  W^f / (|arch_f| + |2 comb_f|)  is O(0.1 .. 1), versus
      zeta's  W/2M_0^2 ~ 1e-3 .. 1e-5 (340).  FALSIFIER: W^f / budget comparable to zeta's.
  P3  W^{Sym2} > 0 and W^{RS} = W^zeta + W^Sym2 has margin dominated by W^Sym2 -- i.e. the
      golden sector pads the photon's knife.  FALSIFIER: W^Sym2 <= 0 or of the size of W^zeta.
  Control: the rational newform 67a (no golden field) -- is the fat knife golden-specific or
      generic cuspidal?
"""

import json, os, math, re
import numpy as np
from scipy.special import psi as spsi

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "341_golden_weil_form_fat_knife"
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

# ---- windows: the 205/340 carrier, verbatim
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
        A[i] = np.trapezoid(gw * g_np(w + u, L, delta), dx=hw)
    return w, gw, ug, A

def simpson_w(n, h):
    w = np.ones(n)
    w[1:-1:2] = 4
    w[2:-1:2] = 2
    return w * h / 3.0

def ghat_on(tau, w, gw):
    hw = w[1] - w[0]
    out = np.empty_like(tau)
    CH = 4000
    for i in range(0, len(tau), CH):
        tt = tau[i:i + CH]
        out[i:i + CH] = (np.cos(np.outer(tt, w)) * gw).sum(axis=1) * hw
    return out

def kernel(tau, N, mus):
    k = np.full_like(tau, math.log(N))
    for mu in mus:
        k += np.real(spsi((0.5 + mu + 1j * tau) / 2.0)) - LOGPI
    return k

# ---- Hecke data via PARI
gp.eval("default(realprecision, 30); default(parisize, 800000000);")
XMAX = 22100
def newform_ap(N, pick):
    gp.eval("mf = mfinit([%d, 2], 0); E = mfeigenbasis(mf);" % N)
    n = int(gp.eval("#E"))
    idx = None
    for i in range(1, n + 1):
        mp = gp.eval("minpoly(mfcoefs(E[%d], 2)[3], x)" % i).strip()
        deg = int(gp.eval("poldegree(mfparams(E[%d])[4])" % i))
        if pick == "golden" and mp == "x^2 + x - 1":
            idx = i
        if pick == "rational" and deg == 1:
            idx = i
    gp.eval("F = E[%d]; fpol = mfparams(F)[4]; co = mfcoefs(F, %d);" % (idx, XMAX))
    deg = int(gp.eval("poldegree(fpol)"))
    embs = []
    for k in range(1, deg + 1):
        if deg == 1:
            vals = gp.eval("vector(%d, n, co[n+1])" % XMAX).strip()
        else:
            vals = gp.eval("vector(%d, n, real(subst(lift(co[n+1]), y, polroots(fpol)[%d])))" % (XMAX, k)).strip()
        arr = np.array([float(v) for v in vals.strip("[]").split(",")])
        embs.append(arr)          # arr[n-1] = a_n
    w0 = int(re.sub(r"[\[\]\s]", "", gp.eval("mfatkineigenvalues(mf, %d)[%d]" % (N, idx))).split(",")[0])
    return embs, -w0, deg

def von_mangoldt_f(a, N, eps, primes, xmax):
    """Lambda_f(n) and Lambda_Sym2(n) arrays indexed by n, analytic normalisation."""
    Lf = np.zeros(xmax + 1)
    Ls = np.zeros(xmax + 1)
    for p in primes:
        lp = math.log(p)
        if p == N:
            # Steinberg at the level prime, ANALYTIC normalisation: alpha_N = eps / sqrt(N),
            # so Lambda_f(N^k) = (eps/sqrt N)^k log N ;  Sym^2 parameter alpha_N^2 = 1/N.
            pk = p
            k = 1
            while pk <= xmax:
                Lf[pk] = ((eps / math.sqrt(N)) ** k) * lp
                Ls[pk] = (N ** (-k)) * lp
                pk *= p
                k += 1
            continue
        s1 = a[p - 1] / math.sqrt(p)     # alpha + beta
        s_prev, s_cur = 2.0, s1          # s_0, s_1
        pk = p
        k = 1
        while pk <= xmax:
            Lf[pk] = s_cur * lp
            # alpha^{2k} + beta^{2k} = s_{2k}: compute via doubling of the pair (s_k, s_{k-1})?  use s_{2k} = s_k^2 - 2
            Ls[pk] = (s_cur * s_cur - 2.0 + 1.0) * lp
            s_prev, s_cur = s_cur, s1 * s_cur - s_prev
            pk *= p
            k += 1
    return Lf, Ls

def comb_from(Lam, ns_all, us_all, Avals_all):
    return float(np.sum(Lam[ns_all] / np.sqrt(ns_all.astype(float)) * Avals_all))

ZETA340 = {json.loads(l)["L"]: json.loads(l) for l in open(os.path.join(OUT, "340_weil_form_payment_structure.jsonl"))}

say("=" * 104)
say("WEIL FORMS ON THE 205 CARRIER: zeta (340) vs the golden f_6 (167) vs Sym^2 f_6 vs RS, and control 67a")
say("=" * 104)
say("kernels: zeta k = Re psi(1/4+it/2) - log pi ;  f: log N + Re psi(1/2+it/2) + Re psi(1+it/2) - 2 log pi ;")
say("         Sym2: 2 log N + 2 Re psi(3/4+it/2) + Re psi(5/4+it/2) - 3 log pi")
say("")

FORMS = {"f6": newform_ap(167, "golden"), "67a": newform_ap(67, "rational")}
say("f_6: %d embeddings, eps = %+d ;  67a: %d embedding, eps = %+d" % (len(FORMS["f6"][0]), FORMS["f6"][1], len(FORMS["67a"][0]), FORMS["67a"][1]))
say("")
say("%-4s %-6s %4s | %11s %11s %11s | %9s %9s | %11s %11s %9s"
    % ("L", "form", "emb", "arch", "2comb", "W", "W/|arch|", "zeta W/2M0^2", "W_Sym2", "W_RS", "Sym2/zeta"))
for Lf in [2.0, 4.0, 6.0, 8.0, 10.0]:
    L = float(Lf)
    delta = delta_of(L)
    w, gw, ug, A = autocorr_grid(L, delta)
    ntau = 200001
    tau = np.linspace(0.0, 400.0, ntau)
    gh2 = ghat_on(tau, w, gw) ** 2
    sw = simpson_w(ntau, tau[1] - tau[0])
    x = float(np.exp(L))
    xm = int(x)
    primes = [int(p) for p in prime_range(2, xm + 1)]
    ns_all = np.array([n for n in range(2, xm + 1) if math.log(n) < L])
    us_all = np.log(ns_all.astype(float))
    Avals = np.interp(us_all, ug, A)
    zrow = ZETA340[Lf]
    Wz = zrow["W"]
    for name, (embs, eps, deg) in FORMS.items():
        N = 167 if name == "f6" else 67
        kf = kernel(tau, N, [0.5, 1.5])
        ks = kernel(tau, N * N, [1.0, 1.0, 2.0])
        arch_f = float(np.sum(sw * gh2 * kf)) / PIf
        arch_s = float(np.sum(sw * gh2 * ks)) / PIf
        for k, a in enumerate(embs):
            Lf_arr, Ls_arr = von_mangoldt_f(a, N, eps, primes, xm)
            comb_f = comb_from(Lf_arr, ns_all, us_all, Avals)
            comb_s = comb_from(Ls_arr, ns_all, us_all, Avals)
            Wf = arch_f - 2 * comb_f
            Ws = arch_s - 2 * comb_s
            Wrs = Wz + Ws
            budget = abs(arch_f)
            say("%-4.1f %-6s %4d | %11.4f %11.4f %11.4f | %9.4f %9.1e | %11.4f %11.4f %9.1f"
                % (L, name, k + 1, arch_f, 2 * comb_f, Wf, Wf / budget, zrow["W_over_pole"], Ws, Wrs, Ws / Wz if Wz else float('nan')))
            rowj("weil", L=L, form=name, embedding=k + 1, N=N, eps=eps, arch_f=arch_f, two_comb_f=2 * comb_f,
                 W_f=Wf, W_f_over_arch=Wf / budget, W_zeta=Wz, zeta_W_over_pole=zrow["W_over_pole"],
                 arch_sym2=arch_s, two_comb_sym2=2 * comb_s, W_sym2=Ws, W_RS=Wrs,
                 sym2_over_zeta=(Ws / Wz if Wz else None), f_positive=bool(Wf > 0), sym2_positive=bool(Ws > 0))
    say("")
say("W/|arch| is the fatness metric (a cuspidal form has no pole; arch is its only positive budget) ;  zeta column is 340's W/2M_0^2")
say("done")
JSONL.close()
LOG.close()
