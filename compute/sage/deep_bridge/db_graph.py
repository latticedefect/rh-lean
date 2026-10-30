# db_graph.py EIGDIR OUTDIR : part (B1) of deep_bridge (proposal.md §1). Reads eig_<p>_<ell>.npz (db_brandt_eigs.py),
# cusp Hecke Euler product of the Brandt graph at ell on u = ell^{-1/2-eps} e^{i phi}: prime-cut and Lambda-cut partial
# products against the exact finite product; controls (Kesten-McKay random spectra, one eigenvalue off the circle, photon kept).
import sys, os, json, time, math
import numpy as np
t0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - t0), *a, flush=True)
EIG, OUT = sys.argv[1], sys.argv[2]
LEVELS = [(1013, 2), (1013, 3), (5003, 2), (5003, 3), (20021, 2), (50021, 2)]
PHI = [0.3, 0.7, 1.1, 1.5, 1.9, 2.3, 2.7, 3.1]; EPS = [0.0, 0.01, 0.05]
MMAX = 200000; MK = sorted(set(int(round(10 ** (k / 8))) for k in range(0, 43))); MK = [m for m in MK if m <= MMAX]
SEED = 20261030; rs = np.random.default_rng(SEED)

def mobius_upto(n):
    mu = np.ones(n + 1, dtype=np.int64); isp = np.ones(n + 1, dtype=bool); isp[:2] = False
    for q in range(2, n + 1):
        if isp[q]:
            isp[2 * q::q] = False; mu[q::q] *= -1; mu[q * q::q * q] = 0
    return mu
MU = mobius_upto(400)

def cvec(theta, M=MMAX, CH=2000):
    """c(m) = sum_j 2 cos(m theta_j), m = 1..M (N_c(m) = ell^{m/2} c(m))."""
    c = np.zeros(M + 1)
    for a in range(1, M + 1, CH):
        m = np.arange(a, min(a + CH, M + 1)); c[m] = 2 * np.cos(np.outer(m, theta)).sum(axis=1)
    return c

def cuts(c, ell, phi, eps, extra=None):
    """Lambda-cut and prime-cut cumulative logs at the checkpoints MK. extra(m) adds a non-unitary pair's c(m)."""
    r = ell ** (-eps); m = np.arange(1, MMAX + 1)
    with np.errstate(over='ignore', invalid='ignore'):
        lam = c[1:] * np.exp(m * (math.log(r) + 1j * phi)) / m
    Lc = np.cumsum(lam)
    # prime cut: q(m) = pi_c(m) u^m with Moebius over the divisors for m <= 200 (d <= m/2 terms are <= ell^{-m/4} beyond)
    q = lam.copy()
    for mm in range(2, 201):
        acc = 0j
        for d in range(1, mm):
            if mm % d == 0 and MU[mm // d] != 0:
                acc += MU[mm // d] * c[d] * ell ** ((d - mm) / 2.0)
        q[mm - 1] = (c[mm] + acc) * (r ** mm) * np.exp(1j * mm * phi) / mm
    um = (ell ** (-0.5 - eps)) ** m * np.exp(1j * m * phi)
    with np.errstate(under='ignore', invalid='ignore', divide='ignore'):   # series below 1e-4 (complex log1p loses accuracy near 1e-16)
        big = np.abs(um) > 1e-4
        fac = np.where(big, -np.log(1 - um) / np.where(big, um, 1), 1 + um / 2 + um * um / 3 + um ** 3 / 4)
    Pc = np.cumsum(q * fac)
    return Lc[np.array(MK) - 1], Pc[np.array(MK) - 1]

def exact(theta, ell, phi, eps):
    r = ell ** (-eps)
    z1 = r * np.exp(1j * (phi + theta)); z2 = r * np.exp(1j * (phi - theta))
    return complex(-(np.log1p(-z1) + np.log1p(-z2)).sum())

def km_sample(n, ell):
    out = []; A = 2 * math.sqrt(ell)
    fmax = (ell + 1) * A / ((ell + 1) ** 2 - A ** 2) * 1.01
    while len(out) < n:
        a = rs.uniform(-A, A, 4 * n); y = rs.uniform(0, fmax, 4 * n)
        f = (ell + 1) * np.sqrt(A ** 2 - a ** 2) / ((ell + 1) ** 2 - a ** 2)
        out.extend(a[y < f].tolist())
    return np.arccos(np.array(out[:n]) / A)

def analyse(theta, ell):
    out = {}
    c = cvec(theta)
    for eps in EPS:
        for phi in PHI:
            ex = exact(theta, ell, phi, eps); L, Pp = cuts(c, ell, phi, eps)
            eL = np.abs(L - ex); eP = np.abs(Pp - ex)
            dmin = float(np.min(np.abs(np.angle(np.exp(1j * (np.concatenate([phi + theta, phi - theta])))))))
            out["%g_%g" % (eps, phi)] = dict(errL=eL.tolist(), errP=eP.tolist(), exact=[ex.real, ex.imag], dmin=dmin)
    return out

res = dict(params=dict(LEVELS=LEVELS, PHI=PHI, EPS=EPS, MMAX=MMAX, MK=MK, seed=SEED), levels={})
for (p, ell) in LEVELS:
    Z = np.load(os.path.join(EIG, "eig_%d_%d.npz" % (p, ell))); ev = Z["ev"]
    top = ev[-1]; cusp = ev[:-1]; A = 2 * math.sqrt(ell)
    assert abs(top - (ell + 1)) < 1e-9
    theta = np.arccos(np.clip(cusp / A, -1, 1))
    R = dict(H=len(ev), ncusp=len(cusp), max_abs_a=float(np.abs(cusp).max()), ramanujan=A, top=float(top))
    R["arith"] = analyse(theta, ell); log(p, ell, "arith done")
    R["random_km"] = []
    for draw in range(5):
        R["random_km"].append(analyse(km_sample(len(cusp), ell), ell)); log(p, ell, "KM draw", draw)
    # (c2) one cusp eigenvalue off the circle: alpha = ell^{1/2+0.05} e^{i theta0}, beta = ell^{1/2-0.05} e^{-i theta0}
    th0 = theta[len(theta) // 2]; c = cvec(theta); m = np.arange(MMAX + 1)
    c_off = c.copy()
    with np.errstate(over='ignore', invalid='ignore'):
        c_off[1:] += (ell ** (0.05 * m[1:]) * np.exp(1j * m[1:] * th0) + ell ** (-0.05 * m[1:]) * np.exp(-1j * m[1:] * th0)).real \
                     - 2 * np.cos(m[1:] * th0)
    off = {}
    for eps in EPS:
        phi = PHI[0]; L, _ = cuts(c_off, ell, phi, eps)
        al = ell ** 0.05 * np.exp(1j * th0); be = ell ** -0.05 * np.exp(-1j * th0); r = ell ** (-eps)
        ex = exact(np.delete(theta, len(theta) // 2), ell, phi, eps) - complex(np.log(1 - al * r * np.exp(1j * phi)) + np.log(1 - be * r * np.exp(1j * phi)))
        off["%g_%g" % (eps, phi)] = dict(err=np.abs(L - ex).tolist())
    R["offcircle"] = off
    # (c3) photon kept: |m-th term| of the Lambda series = (ell^{m/2} + ell^{-m/2})/m on |u| = ell^{-1/2}
    R["photon_log10_term"] = {str(M): (M / 2) * math.log10(ell) - math.log10(M) for M in [10, 100, 1000, 10000]}
    res["levels"]["%d_%d" % (p, ell)] = R; log(p, ell, "done")
res["seconds"] = time.time() - t0
with open(os.path.join(OUT, "graph_B1.json"), "w") as f: json.dump(res, f)
log("wrote graph_B1.json")
