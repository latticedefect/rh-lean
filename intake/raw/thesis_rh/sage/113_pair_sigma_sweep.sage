"""
113_pair_sigma_sweep.sage — 2026-07-02

Sigma-detuned window forms (95's family construction) for zeta, K3 = zeta*L(chi_-3),
K4 = zeta*L(chi_-4). Even sector, 6 modes, dps 30.
Family: arch kernel exponential e^{-t/2} -> (e^{-sigma t} + e^{-(1-sigma) t})/2
(via Re psi(sigma+i tau) + Re psi(1-sigma+i tau); for zeta the halved arguments),
comb weight n^{-1/2} -> (n^{-sigma} + n^{sigma-1})/2, pole
2 m m^T -> m_sig m_1sig^T + m_1sig m_sig^T.

Gates: (G1) sigma = 1/2 reproduces 112's qmin values (zeta/K3/K4 at x = 5).
       (G2) zeta anchor (x=5, sigma=0.48) vs receipt 95's -1.79e-5.
       (G3) FE symmetry: qmin(0.44) vs qmin(0.56).
Main:  qmin(sigma) for K3/K4 at x in {5, 13}, sigma in {0.40, 0.44, 0.48, 0.50};
       crossing bracket in delta = 1/2 - sigma for K3/K4 at x = 5;
       dps-50 concordance at 1/2 (K3, x=5).

Output: _out/113_pair_sigma_sweep.json
"""

import json, os, time
from mpmath import mp, mpf, pi as mpi, log as mlog, exp as mexp, \
    sqrt as msqrt, sin as msin, cos as mcos

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 113, "date": "2026-07-02", "gates": {}, "main": {}}
T0 = time.time()

KS = [1, 3, 5, 7, 9, 11]
NM = len(KS)
mp.dps = 30
EULER = mp.euler

def corr_entry(ai, aj, u, L):
    if u >= L:
        return mpf(0)
    M = L - u
    if ai == aj:
        return (M * mcos(ai * u) + msin(ai * u) / ai) / L
    t1 = (msin(aj * u) - msin(ai * u)) / (ai - aj)
    t2 = (msin(ai * u) + msin(aj * u)) / (ai + aj)
    return (t1 + t2) / L

def pole_vec_a(avals, L, a):
    out = []
    for aa in avals:
        f = lambda w: msqrt(2 / L) * msin(aa * (w + L / 2)) * mexp(-a * w)
        out.append(mp.quad(f, [-L / 2, L / 2]))
    return out

def build_M_sigma(mode, x, chi_d, sig):
    L = mlog(x)
    avals = [k * mpi / L for k in KS]
    ms = pole_vec_a(avals, L, sig)
    m1s = pole_vec_a(avals, L, 1 - sig)
    POLE = mp.zeros(NM, NM)
    for i in range(NM):
        for j in range(NM):
            POLE[i, j] = ms[i] * m1s[j] + m1s[i] * ms[j]
    ARCH = mp.zeros(NM, NM)
    if mode == "zeta":
        const = -EULER - mlog(mpi)
        tail = -mlog(1 - mexp(-2 * L))
        for i in range(NM):
            for j in range(i, NM):
                d0 = mpf(1) if i == j else mpf(0)
                fint = (lambda ai, aj, dd: (lambda u:
                        (mexp(-2 * u) * dd -
                         (mexp(-sig * u) + mexp(-(1 - sig) * u)) / 2 *
                         corr_entry(ai, aj, u, L)) /
                        (1 - mexp(-2 * u))))(avals[i], avals[j], d0)
                I = mp.quad(fint, [0, L])
                ARCH[i, j] = const * d0 + 2 * I + d0 * tail
                ARCH[j, i] = ARCH[i, j]
    else:
        absd = mode[1]
        const = mlog(absd / (4 * mpi ** 2)) - 2 * EULER
        tail = -2 * mlog(1 - mexp(-L))
        for i in range(NM):
            for j in range(i, NM):
                d0 = mpf(1) if i == j else mpf(0)
                fint = (lambda ai, aj, dd: (lambda t:
                        (2 * mexp(-t) * dd -
                         (mexp(-sig * t) + mexp(-(1 - sig) * t)) *
                         corr_entry(ai, aj, t, L)) /
                        (1 - mexp(-t))))(avals[i], avals[j], d0)
                I = mp.quad(fint, [0, L])
                ARCH[i, j] = const * d0 + I + d0 * tail
                ARCH[j, i] = ARCH[i, j]
    COMB = mp.zeros(NM, NM)
    for p in prime_range(2, x + 1):
        e = 1
        while p ** e <= x:
            n = p ** e
            base = mlog(p)
            if chi_d is None:
                w = base
            else:
                c = kronecker_symbol(chi_d, p)
                w = (1 + mpf(c) ** e) * base if c != 0 else base
            if w != 0:
                u = mlog(n)
                wt = w * (mpf(n) ** (-sig) + mpf(n) ** (sig - 1))
                for i in range(NM):
                    for j in range(i, NM):
                        cc = corr_entry(avals[i], avals[j], u, L)
                        COMB[i, j] += wt * cc
                        COMB[j, i] = COMB[i, j]
            e += 1
    return POLE + ARCH - COMB

def qmin_of(A):
    E = mp.eigsy(A, eigvals_only=True)
    return min(E[i] for i in range(A.rows))

MODES = {"zeta": ("zeta", None), "K3": (("K", mpf(3)), -3), "K4": (("K", mpf(4)), -4)}

# ---------------- G1: sigma = 1/2 reproduces 112 ----------------
ref112 = {"zeta": mpf("4.80564478424e-13"), "K3": mpf("4.64917045452e-5"),
          "K4": mpf("0.000749784773017")}
g1 = {}
for name, (marg, chid) in MODES.items():
    q = qmin_of(build_M_sigma(marg, 5, chid, mpf(1) / 2))
    g1[name] = {"qmin_half_x5": mp.nstr(q, 12), "ref_112": mp.nstr(ref112[name], 12),
                "rel_dev": mp.nstr(abs(q - ref112[name]) / abs(ref112[name]), 4)}
    print("G1 %-5s sigma=1/2 x=5 qmin %s (112: %s, rel dev %s)"
          % (name, mp.nstr(q, 10), mp.nstr(ref112[name], 10), g1[name]["rel_dev"]))
receipt["gates"]["G1_half_matches_112"] = g1

# ---------------- G2: zeta anchor sigma = 0.48, x = 5 (95: -1.79e-5) --------
q048 = qmin_of(build_M_sigma("zeta", 5, None, mpf("0.48")))
receipt["gates"]["G2_zeta_x5_s048"] = {"qmin": mp.nstr(q048, 10),
                                       "receipt95": "-1.79e-05"}
print("G2 zeta x=5 sigma=0.48 qmin =", mp.nstr(q048, 8), " (95: -1.79e-5)")

# ---------------- G3: FE symmetry ----------------
qa = qmin_of(build_M_sigma(("K", mpf(3)), 5, -3, mpf("0.44")))
qb = qmin_of(build_M_sigma(("K", mpf(3)), 5, -3, mpf("0.56")))
receipt["gates"]["G3_FE_symmetry_K3_x5"] = {
    "qmin_044": mp.nstr(qa, 12), "qmin_056": mp.nstr(qb, 12),
    "abs_dev": mp.nstr(abs(qa - qb), 4)}
print("G3 K3 x=5 qmin(0.44) = %s vs qmin(0.56) = %s (dev %s)"
      % (mp.nstr(qa, 10), mp.nstr(qb, 10), mp.nstr(abs(qa - qb), 4)))

# ---------------- main sweep ----------------
main = {}
for name in ["K3", "K4"]:
    marg, chid = MODES[name]
    for x in [5, 13]:
        row = {}
        for s in [mpf("0.40"), mpf("0.44"), mpf("0.48"), mpf("0.50")]:
            q = qmin_of(build_M_sigma(marg, x, chid, s))
            row[mp.nstr(s, 3)] = mp.nstr(q, 10)
        main["%s_x%d" % (name, x)] = row
        print("%-7s" % ("%s x%d" % (name, x)), row)
receipt["main"]["sweep"] = main

# ---------------- crossing bracket at x = 5 ----------------
cross = {}
for name in ["K3", "K4"]:
    marg, chid = MODES[name]
    deltas = [mpf(d) for d in ["0.001", "0.003", "0.01", "0.03", "0.1"]]
    vals = []
    for d in deltas:
        q = qmin_of(build_M_sigma(marg, 5, chid, mpf(1) / 2 - d))
        vals.append((mp.nstr(d, 4), mp.nstr(q, 8)))
    cross[name] = vals
    print("cross %-3s x=5:" % name, vals)
receipt["main"]["crossing_x5"] = cross

# ---------------- dps-50 concordance (K3, x=5, sigma=1/2) ----------------
mp.dps = 50
q50 = qmin_of(build_M_sigma(("K", mpf(3)), 5, -3, mpf(1) / 2))
mp.dps = 30
receipt["main"]["dps50_concordance_K3_x5"] = {
    "qmin_dps50": mp.nstr(q50, 15), "qmin_dps30_112": mp.nstr(ref112["K3"], 15),
    "rel_dev": mp.nstr(abs(q50 - ref112["K3"]) / ref112["K3"], 4)}
print("dps50 K3 x=5 qmin =", mp.nstr(q50, 12), " rel dev vs 112:",
      receipt["main"]["dps50_concordance_K3_x5"]["rel_dev"])
receipt["main"]["runtime_sec"] = float(time.time() - T0)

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

path = os.path.join(OUT, "113_pair_sigma_sweep.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path, " runtime %.1fs" % (time.time() - T0))
