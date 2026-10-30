# db_zeta.py OUTDIR [XMAX] : part (A) of deep_bridge (proposal.md §0, §3).
# Partial Euler products of zeta, L(eta) = zeta_{Q(cbrt 2)}/zeta, zeta_K (K = Q(sqrt -3)) at s = 1/2 + eps + i t, x <= XMAX,
# the pole-normalised errors, the explicit-formula normalisation check against PARI zeros, and the random controls.
# Run from the repository root: sage -python compute/sage/deep_bridge/db_zeta.py <receipt>/data 1e8
import sys, os, json, time, math
import numpy as np
import mpmath as mp
from sage.all import pari
t0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - t0), *a, flush=True)
OUT = sys.argv[1]; XMAX = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 8
TS = [10.0, 17.0, 23.0, 35.0, 51.0, 100.0, 250.0, 1000.0]
EPS = [0.0, 0.01, 0.05]
SEED = 20261030
mp.mp.dps = 25
CK = [10 ** (k / 8) for k in range(16, 8 * int(round(math.log10(XMAX))) + 1)]   # checkpoints 1e2 .. XMAX

def primes_upto(N):
    s = np.ones(N // 2 + 1, dtype=bool); s[0] = False      # s[i] <-> 2i+1
    for i in range(1, int(N ** 0.5) // 2 + 1):
        if s[i]:
            q = 2 * i + 1; s[q * q // 2::q] = False
    pr = 2 * np.nonzero(s)[0] + 1
    return np.concatenate([[2], pr[pr <= N]]).astype(np.int64)

def powmod_vec(b, e, m):
    r = np.ones_like(m); b = b % m; e = e.copy()
    while np.any(e > 0):
        odd = (e & 1) == 1
        r = np.where(odd, (r * b) % m, r); b = (b * b) % m; e >>= 1
    return r

def li1s(x, s):   # li(x^{1-s}) := -E1((s-1) log x)
    return complex(-mp.e1((s - 1) * mp.log(x)))

def redmod(z):    # reduce the imaginary part mod 2 pi into (-pi, pi]
    im = (z.imag + math.pi) % (2 * math.pi) - math.pi
    return complex(z.real, im)

log("sieve to", XMAX); P = primes_upto(XMAX); log("primes:", len(P))
lp = np.log(P.astype(float))
cls = np.zeros(len(P), dtype=np.int8)        # 0 ramified (2, 3), 1 split cube (eta: (1-p^-s)^-2), 2 split non-cube, 3 inert
m3 = P % 3
cube = np.zeros(len(P), dtype=bool)
idx1 = np.nonzero(m3 == 1)[0]
cube[idx1] = powmod_vec(np.full(len(idx1), 2, dtype=np.int64), (P[idx1] - 1) // 3, P[idx1]) == 1
cls[(m3 == 1) & cube] = 1; cls[(m3 == 1) & ~cube] = 2; cls[m3 == 2] = 3; cls[P <= 3] = 0
ckidx = np.searchsorted(P, np.array(CK), side='right')   # number of primes <= x

def partial_logs(s, kind, rng=None, CH=1 << 20):
    """cumulative log of the local factors at the checkpoints. kind: zeta, eta, K, stein (random phases on primes)."""
    out = np.zeros(len(CK), dtype=complex); acc = 0j; j = 0
    for a in range(0, len(P), CH):
        b = min(a + CH, len(P)); z = np.exp(-s * lp[a:b]); c = cls[a:b]
        if kind == "zeta": term = -np.log1p(-z)
        elif kind == "stein": term = -np.log1p(-rng[a:b] * z)
        elif kind == "eta":
            term = np.where(c == 1, -2 * np.log1p(-z), np.where(c == 2, -np.log1p(z + z * z),
                            np.where(c == 3, -np.log1p(-z * z), 0)))
        elif kind == "K":
            term = np.where((c == 1) | (c == 2), -2 * np.log1p(-z), np.where(c == 3, -np.log1p(-z * z), 0))
            term = np.where(P[a:b] == 3, -np.log1p(-z), term)
            term = np.where(P[a:b] == 2, -np.log1p(-z * z), term)   # 2 is inert in K (fix: cls 0 had dropped it)
        cs = acc + np.cumsum(term)
        while j < len(CK) and ckidx[j] <= b:
            k = ckidx[j] - a
            out[j] = cs[k - 1] if k >= 1 else acc
            j += 1
        acc = cs[-1]
    return out

# ---- targets ----
Lz = pari('lfuncreate(1)'); Le = pari('lfuncreate(x^3-2)'); LK = pari('lfuncreate(x^2+x+1)')
def target(kind, s):
    sp = pari('%.17g + %.17g*I' % (s.real, s.imag))
    if kind == "zeta": v = complex(mp.zeta(s))
    elif kind == "eta": v = complex(pari.lfun(Le, sp)) / complex(mp.zeta(s))
    else: v = complex(pari.lfun(LK, sp))
    return v
zz = [float(g) for g in pari('lfunzeros(lfuncreate(1), 1000)')]
log("zeta zeros to 1000:", len(zz))
def nearest(t, Z): return float(min(abs(t - g) for g in Z))
res = dict(params=dict(XMAX=XMAX, TS=TS, EPS=EPS, CK=CK, seed=SEED, nprimes=len(P)), A={}, N={}, ctrl={})

# ---- (N) explicit-formula normalisation check (Lambda-cut, zero sum with |gamma| <= 1000) ----
for x in [10 ** 4 + 0.5, 10 ** 5 + 0.5, 10 ** 6 + 0.5]:
    for s in [complex(0.75, 17.0), complex(0.5, 17.0)]:
        L = math.log(x); acc = 0j; k = 1
        while 2 ** k <= x:
            pk = P[P <= x ** (1.0 / k)]
            acc += np.sum(np.exp(-k * s * np.log(pk.astype(float)))) / k; k += 1
        lhs = acc - complex(mp.log(mp.zeta(s))) - li1s(x, s)
        zs = 0j
        for g in zz:
            for rho in (complex(0.5, g), complex(0.5, -g)):
                zs += complex(mp.e1((s - rho) * L))
        d = redmod(lhs - zs)
        res["N"]["%g_%g" % (x, s.real)] = dict(lhs=[lhs.real, lhs.imag], zerosum=[zs.real, zs.imag], diff=abs(d))
        log("N x=%g s=%s  lhs=%.5f%+.5fi zero-sum=%.5f%+.5fi |diff|=%.2e" % (x, s, lhs.real, lhs.imag, zs.real, zs.imag, abs(d)))

# ---- (A) ----
for kind in ["zeta", "K", "eta"]:
    res["A"][kind] = {}
    for eps in EPS:
        for t in TS:
            s = complex(0.5 + eps, t)
            try: tv = target(kind, s)
            except Exception as e: log("target fail", kind, s, e); continue
            lt = complex(mp.log(tv))
            cum = partial_logs(s, kind)
            pole = np.array([li1s(x, s) for x in CK]) if kind != "eta" else np.zeros(len(CK), dtype=complex)
            E = np.array([redmod(c - lt - q) for c, q in zip(cum, pole)])
            plain = np.array([(c - lt).real for c in cum])      # log |P_x / L(s)| : the plain product's error
            res["A"][kind]["%g_%g" % (eps, t)] = dict(absE=np.abs(E).tolist(), E_re=E.real.tolist(), E_im=E.imag.tolist(),
                                                     plain_logmod=plain.tolist(), abs_pole=np.abs(pole).tolist(),
                                                     target=[tv.real, tv.imag], dist_zeta_zero=nearest(t, zz))
        log("A", kind, "done")

# ---- controls (x <= 1e7) ----
rs = np.random.default_rng(SEED)
X7 = min(10 ** 7, XMAX); j7 = CK.index(min(CK, key=lambda c: abs(c - X7)))
for draw in range(3):
    ph = np.exp(2j * np.pi * rs.random(len(P)))
    # Cramer: n >= 3 kept with probability 1/log n
    n = np.arange(3, X7 + 1, dtype=np.int64); keep = rs.random(len(n)) < 1.0 / np.log(n.astype(float)); C = n[keep]
    lc = np.log(C.astype(float)); cidx = np.searchsorted(C, np.array(CK[:j7 + 1]), side='right')
    for eps in EPS:
        for t in TS:
            s = complex(0.5 + eps, t)
            st = partial_logs(s, "stein", rng=ph)[:j7 + 1]
            cs = np.concatenate([[0], np.cumsum(-np.log1p(-np.exp(-s * lc)))])
            cr = np.array([cs[i] for i in cidx]) - np.array([li1s(x, s) - li1s(2.0, s) for x in CK[:j7 + 1]])
            res["ctrl"].setdefault("stein_%d" % draw, {})["%g_%g" % (eps, t)] = dict(re=st.real.tolist(), im=st.imag.tolist())
            res["ctrl"].setdefault("cramer_%d" % draw, {})["%g_%g" % (eps, t)] = dict(re=cr.real.tolist(), im=cr.imag.tolist())
    log("control draw", draw, "done (Cramer primes kept: %d)" % len(C))
res["seconds"] = time.time() - t0
with open(os.path.join(OUT, "zeta_A.json"), "w") as f: json.dump(res, f)
log("wrote", os.path.join(OUT, "zeta_A.json"))
