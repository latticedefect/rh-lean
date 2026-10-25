"""
112_pair_window_forms.sage — 2026-07-02

Weil window quadratic forms, even sector (6 modes k = 1,3,5,7,9,11, normalized
sqrt(2/L)), on [x^{-1/2}, x^{1/2}], for three L-functions:
  zeta   : kernel Re psi(1/4 + i tau/2) - ln pi ; comb Lambda(n)
  K3     : zeta*L(chi_-3) (hexagonal pair): kernel 2 Re psi(1/2 + i tau) +
           ln(3/(4 pi^2)) ; comb (1 + chi_-3(n)) Lambda(n)
  K4     : zeta*L(chi_-4) (square pair):   kernel 2 Re psi(1/2 + i tau) +
           ln(4/(4 pi^2)) ; comb (1 + chi_-4(n)) Lambda(n)
Pole term 2*m m^T (single simple pole, all three). u-form archimedean integrals
(digamma integral representation), mp.quad at dps 30.

Gates (run before the main table):
  GA. closed-form correlation vs numeric quadrature (random spots).
  GB. zeta self-gate: qmin(x=5) vs certified 4.805644784236e-13 (receipts 100/91/92).
  GC. two-sided: c^T M c vs 2*sum_{gamma>0} G(gamma)^2 over computed zeros
      (zeta zeros via mp.zetazero; L-zeros via sign changes of the completed
      Lambda(1/2+it), real on the line), random vectors, dps 15, x = 5.

Main: for mode in {zeta, K3, K4} x x in {3, 5, 13}: eigenvalues of M, qmin,
n_neg(M - POLE), alignment of its bottom eigenvector with the pole leg, comb
teeth, first zeros of the relevant L, and -ln(qmin)/(gamma1 * L).

Output: _out/112_pair_window_forms.json
"""

import json, os, time
from mpmath import mp, mpf, mpc, pi as mpi, log as mlog, exp as mexp, \
    sqrt as msqrt, sin as msin, cos as mcos, gamma as mgamma, zetazero

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 112, "date": "2026-07-02", "gates": {}, "main": {}}
T0 = time.time()

KS = [1, 3, 5, 7, 9, 11]          # even-parity modes (odd k)
NM = len(KS)

# ---------------- basis machinery (dps 30) ----------------
mp.dps = 30
EULER = mp.euler

def corr_entry(ai, aj, u, L):
    """A_ij(u) = int g_i(w) g_j(w+u) dw, g_k = sqrt(2/L) sin(a_k (w + L/2)),
    0 <= u <= L. Closed form (both k odd)."""
    if u >= L:
        return mpf(0)
    M = L - u
    if ai == aj:
        return (M * mcos(ai * u) + msin(ai * u) / ai) / L
    t1 = (msin(aj * u) - msin(ai * u)) / (ai - aj)
    t2 = (msin(ai * u) + msin(aj * u)) / (ai + aj)
    return (t1 + t2) / L

def corr_numeric(ai, aj, u, L):
    f = lambda w: (2 / L) * msin(ai * (w + L / 2)) * msin(aj * (w + u + L / 2))
    return mp.quad(f, [-L / 2, L / 2 - u])

def pole_vec(avals, L):
    m = []
    for a in avals:
        f = lambda w: msqrt(2 / L) * msin(a * (w + L / 2)) * mexp(-w / 2)
        m.append(mp.quad(f, [-L / 2, L / 2]))
    return m

def arch_matrix(avals, L, mode):
    """u-form archimedean matrix. mode: 'zeta' | ('K', |d|)."""
    n = len(avals)
    A0 = mp.eye(n)  # normalized basis: A_ij(0) = delta_ij
    ARCH = mp.zeros(n, n)
    if mode == "zeta":
        const = -EULER - mlog(mpi)
        tail = -mlog(1 - mexp(-2 * L))
        for i in range(n):
            for j in range(i, n):
                d0 = A0[i, j]
                fint = (lambda ai, aj, dd: (lambda u:
                        (mexp(-2 * u) * dd -
                         mexp(-u / 2) * corr_entry(ai, aj, u, L)) /
                        (1 - mexp(-2 * u))))(avals[i], avals[j], d0)
                I = mp.quad(fint, [0, L])
                ARCH[i, j] = const * d0 + 2 * I + d0 * tail
                ARCH[j, i] = ARCH[i, j]
    else:
        absd = mode[1]
        const = mlog(absd / (4 * mpi ** 2)) - 2 * EULER
        tail = -2 * mlog(1 - mexp(-L))
        for i in range(n):
            for j in range(i, n):
                d0 = A0[i, j]
                fint = (lambda ai, aj, dd: (lambda t:
                        (mexp(-t) * dd -
                         mexp(-t / 2) * corr_entry(ai, aj, t, L)) /
                        (1 - mexp(-t))))(avals[i], avals[j], d0)
                I = mp.quad(fint, [0, L])
                ARCH[i, j] = const * d0 + 2 * I + d0 * tail
                ARCH[j, i] = ARCH[i, j]
    return ARCH

def comb_weights(x, chi_d):
    """[(n, weight)] with weight = (1 + chi(p)^m) * log p for n = p^m <= x.
    chi_d = None for zeta (weight = log p)."""
    out = []
    for p in prime_range(2, x + 1):
        m = 1
        while p ** m <= x:
            n = p ** m
            base = mlog(p)
            if chi_d is None:
                w = base
            else:
                c = kronecker_symbol(chi_d, p)
                w = (1 + mpf(c) ** m) * base if c != 0 else base
            if w != 0:
                out.append((int(n), w))
            m += 1
    return out

def comb_matrix(avals, L, teeth):
    n = len(avals)
    C = mp.zeros(n, n)
    for (nn, w) in teeth:
        u = mlog(nn)
        if u >= L:
            continue
        for i in range(n):
            for j in range(i, n):
                c = corr_entry(avals[i], avals[j], u, L)
                C[i, j] += 2 * w / msqrt(nn) * c
                C[j, i] = C[i, j]
    return C

def build_M(mode, x, chi_d):
    L = mlog(x)
    avals = [k * mpi / L for k in KS]
    m = pole_vec(avals, L)
    POLE = mp.zeros(NM, NM)
    for i in range(NM):
        for j in range(NM):
            POLE[i, j] = 2 * m[i] * m[j]
    ARCH = arch_matrix(avals, L, mode)
    teeth = comb_weights(x, chi_d)
    COMB = comb_matrix(avals, L, teeth)
    M = POLE + ARCH - COMB
    return M, POLE, ARCH, COMB, m, teeth, L, avals

def eig_sorted(A):
    E = mp.eigsy(A, eigvals_only=True)
    ev = sorted([E[i] for i in range(A.rows)])
    return ev

def bottom_vec(A):
    E, Q = mp.eigsy(A)
    idx = min(range(A.rows), key=lambda i: E[i])
    v = [Q[r, idx] for r in range(A.rows)]
    return E[idx], v

# ---------------- GATE A: corr closed form vs quadrature ----------------
mp.dps = 30
L5 = mlog(5)
av5 = [k * mpi / L5 for k in KS]
ga = []
import random
random.seed(int(112))
for _ in range(6):
    i = random.randrange(NM); j = random.randrange(NM)
    u = mpf(random.uniform(0.01, float(L5) * 0.95))
    d = abs(corr_entry(av5[i], av5[j], u, L5) - corr_numeric(av5[i], av5[j], u, L5))
    ga.append(mp.nstr(d, 4))
receipt["gates"]["GA_corr_closed_vs_quad"] = {"devs": ga}
print("GA corr closed-vs-quad devs:", ga)

# ---------------- GATE B: zeta self-gate at x = 5 ----------------
M_z5, P_z5, A_z5, C_z5, m_z5, teeth_z5, Lz5, avz5 = build_M("zeta", 5, None)
ev_z5 = eig_sorted(M_z5)
qmin_z5 = ev_z5[0]
CERT = mpf("4.805644784236e-13")
receipt["gates"]["GB_zeta_selfgate_x5"] = {
    "qmin": mp.nstr(qmin_z5, 15),
    "certified": mp.nstr(CERT, 15),
    "rel_dev": mp.nstr(abs(qmin_z5 - CERT) / CERT, 6),
    "spectrum": [mp.nstr(e, 12) for e in ev_z5]}
print("GB zeta x=5 qmin = %s  (certified 4.805644784236e-13; rel dev %s)"
      % (mp.nstr(qmin_z5, 12), receipt["gates"]["GB_zeta_selfgate_x5"]["rel_dev"]))

# ---------------- L-function zeros (for gamma1 and GATE C) ----------------
def L_chi(s, q):
    if q == 3:
        return 3 ** (-s) * (mp.zeta(s, mpf(1) / 3) - mp.zeta(s, mpf(2) / 3))
    if q == 4:
        return 4 ** (-s) * (mp.zeta(s, mpf(1) / 4) - mp.zeta(s, mpf(3) / 4))

def Lambda_completed(t, q):
    s = mpc(mpf(1) / 2, t)
    return (mpf(q) / mpi) ** ((s + 1) / 2) * mgamma((s + 1) / 2) * L_chi(s, q)

def L_zeros(q, Tmax, step=mpf("0.35")):
    zs = []
    t = mpf("0.2")
    f_prev = Lambda_completed(t, q)
    im_max = abs(mp.im(f_prev))
    while t < Tmax:
        t2 = t + step
        f2 = Lambda_completed(t2, q)
        im_max = max(im_max, abs(mp.im(f2)))
        if mp.re(f_prev) * mp.re(f2) < 0:
            a, b = t, t2
            fa = mp.re(f_prev)
            for _ in range(60):
                c = (a + b) / 2
                fc = mp.re(Lambda_completed(c, q))
                if fa * fc <= 0:
                    b = c
                else:
                    a, fa = c, fc
            zs.append((a + b) / 2)
        t, f_prev = t2, f2
    return zs, im_max

mp.dps = 15
Tgate = mpf(90)
zeros_zeta = [mp.im(zetazero(k)) for k in range(1, 26)]          # to ~88.8
zeros_L3, im3 = L_zeros(3, Tgate)
zeros_L4, im4 = L_zeros(4, Tgate)
receipt["main"]["L_zeros"] = {
    "zeta_first25": [mp.nstr(z, 12) for z in zeros_zeta],
    "L_chi3": [mp.nstr(z, 12) for z in zeros_L3],
    "L_chi4": [mp.nstr(z, 12) for z in zeros_L4],
    "Lambda_im_max_scan": [mp.nstr(im3, 3), mp.nstr(im4, 3)]}
print("L(chi3) zeros:", [mp.nstr(z, 10) for z in zeros_L3[:6]])
print("L(chi4) zeros:", [mp.nstr(z, 10) for z in zeros_L4[:6]])

# ---------------- GATE C: two-sided at x = 5 (dps 15) ----------------
def Ghat(a, k, tau, L):
    sgn = (-1) ** ((k - 1) // 2)
    if abs(a - tau) < mpf("1e-12"):
        t1 = L / 2
    else:
        t1 = msin((a - tau) * L / 2) / (a - tau)
    t2 = msin((a + tau) * L / 2) / (a + tau)
    return sgn * msqrt(2 / L) * (t1 + t2)

def zero_side(cvec, zeros_list, avals, L):
    tot = mpf(0)
    for gz in zeros_list:
        Gc = mp.fsum([cvec[i] * Ghat(avals[i], KS[i], gz, L) for i in range(NM)])
        tot += 2 * Gc ** 2
    return tot

def mat_apply(M, c):
    return mp.fsum([c[i] * M[i, j] * c[j] for i in range(NM) for j in range(NM)])

gateC = {}
random.seed(int(212))
# rebuild x=5 matrices at dps 15 for speed consistency of the gate
mp.dps = 15
M_z5g, _, _, _, _, _, L5g, av5g = build_M("zeta", 5, None)
M_k3g, _, _, _, _, _, _, _ = build_M(("K", mpf(3)), 5, -3)
cases = [("zeta", M_z5g, zeros_zeta),
         ("K3", M_k3g, sorted(zeros_zeta + zeros_L3))]
for name, Mg, zl in cases:
    rows = []
    for _ in range(2):
        c = [mpf(random.uniform(-1, 1)) for _ in range(NM)]
        zs = zero_side(c, zl, av5g, L5g)
        ms = mat_apply(Mg, c)
        rows.append({"matrix_side": mp.nstr(ms, 10), "zero_side": mp.nstr(zs, 10),
                     "ratio": mp.nstr(zs / ms, 8)})
    gateC[name] = rows
    print("GC %-5s ratios:" % name, [r["ratio"] for r in rows])
receipt["gates"]["GC_two_sided_x5"] = gateC

# ---------------- MAIN TABLE (dps 30) ----------------
mp.dps = 30
G1 = {"zeta": mpf("14.134725141734693790"),
      "K3": min(zeros_L3) if zeros_L3 else mpf("8.0397"),
      "K4": min(zeros_L4) if zeros_L4 else mpf("6.0209")}
main = {}
for mode_name, mode_arg, chi_d in [("zeta", "zeta", None),
                                   ("K3", ("K", mpf(3)), -3),
                                   ("K4", ("K", mpf(4)), -4)]:
    for x in [3, 5, 13]:
        key = "%s_x%d" % (mode_name, x)
        M, POLE, ARCH, COMB, m, teeth, L, avals = build_M(mode_arg, x, chi_d)
        ev = eig_sorted(M)
        qmin = ev[0]
        AP = ARCH - COMB
        apmin, apvec = bottom_vec(AP)
        ap_ev = eig_sorted(AP)
        n_neg = sum(1 for e in ap_ev if e < 0)
        mnorm = msqrt(mp.fsum([mi ** 2 for mi in m]))
        align = abs(mp.fsum([apvec[i] * m[i] for i in range(NM)])) / mnorm
        g1 = G1[mode_name]
        cval = -mlog(qmin) / (g1 * L) if qmin > 0 else None
        main[key] = {
            "x": int(x), "L": mp.nstr(L, 12),
            "comb_teeth": {str(n): mp.nstr(w, 10) for n, w in teeth},
            "qmin": mp.nstr(qmin, 12),
            "spectrum": [mp.nstr(e, 10) for e in ev],
            "AP_spectrum": [mp.nstr(e, 10) for e in ap_ev],
            "n_neg_AP": int(n_neg),
            "ghost_pole_alignment": mp.nstr(align, 8),
            "pole_norm2": mp.nstr(2 * mnorm ** 2, 10),
            "gamma1_used": mp.nstr(g1, 12),
            "c_leakage": mp.nstr(cval, 8) if cval is not None else "NA",
            "minus_ln_qmin": mp.nstr(-mlog(qmin), 10) if qmin > 0 else "NA"}
        print("%-9s qmin = %-14s  n_neg(A-P) = %d  align = %s  c = %s"
              % (key, mp.nstr(qmin, 8), n_neg, mp.nstr(align, 6),
                 main[key]["c_leakage"]))
receipt["main"]["table"] = main
receipt["main"]["runtime_sec"] = float(time.time() - T0)

# ---------------- save ----------------
def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    try:
        if o in ZZ:
            return int(o)
    except Exception:
        pass
    if isinstance(o, float):
        return o
    return o if isinstance(o, (str, int)) else str(o)

path = os.path.join(OUT, "112_pair_window_forms.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path, " runtime %.1fs" % (time.time() - T0))
