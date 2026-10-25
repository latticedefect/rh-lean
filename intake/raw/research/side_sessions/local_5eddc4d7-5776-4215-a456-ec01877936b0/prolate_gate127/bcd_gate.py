# Steps B-D for gate 127, with the exact Jacobi matrix of the throat measure.
#   J: a_n = 0, b_n = sqrt(n(n-1/2))   (Meixner-Pollaczek, lambda = 1/4; step A, exact)
#   B: 127's double-precision grid Lanczos, and mp reorthogonalized Lanczos, vs exact b_n
#   C: e0^T cos(u J_N) e0 vs 1/sqrt(cosh u)   (Throat.throat in Lean)
#   D: W = J^2 + N - sum_{p<P, m<=3} c_{p,m} cos(m log p * J), c as in 127; count negative eigs
import sys
import numpy as np
import mpmath as mp
from scipy.linalg import eigh_tridiagonal, eigh
from sage.all import prime_range, Newforms

mp.mp.dps = 40

def b_exact(n):
    return mp.sqrt(mp.mpf(n) * (n - mp.mpf(1) / 2))

# ---------- B: Lanczos ----------
def lanczos_127(Nj, grid_size, grid_range):
    s = np.linspace(-grid_range, grid_range, grid_size); ds = s[1] - s[0]
    from scipy.special import gamma as G
    w = np.array([abs(G(complex(0.25, t / 2))) ** 2 / (4 * np.pi ** 2) for t in s])
    q0 = np.ones_like(s); q0 /= np.sqrt(np.sum(q0 ** 2 * w) * ds)
    qs, b = [q0], [0.0]
    for n in range(Nj):
        sq = s * qs[-1]
        a = np.sum(sq * qs[-1] * w) * ds
        r = sq - a * qs[-1] - (b[-1] * qs[-2] if n else 0)
        bn = np.sqrt(np.sum(r ** 2 * w) * ds); b.append(bn)
        if bn < 1e-12: break
        qs.append(r / bn)
    return b

def lanczos_mp_reorth(Nj, grid_size, grid_range):
    h = mp.mpf(2 * grid_range) / (grid_size - 1)
    s = [-grid_range + i * h for i in range(grid_size)]
    w = [abs(mp.gamma(mp.mpc(mp.mpf(1) / 4, t / 2))) ** 2 * h for t in s]
    ip = lambda f, g: mp.fsum(fi * gi * wi for fi, gi, wi in zip(f, g, w))
    q = [mp.mpf(1)] * grid_size
    nq = mp.sqrt(ip(q, q)); q = [v / nq for v in q]
    Q, b = [q], [mp.mpf(0)]
    for n in range(Nj):
        r = [si * qi for si, qi in zip(s, Q[-1])]
        for _ in range(2):  # full reorthogonalization, twice
            for qk in Q:
                c = ip(r, qk); r = [ri - c * qki for ri, qki in zip(r, qk)]
        bn = mp.sqrt(ip(r, r)); b.append(bn)
        Q.append([ri / bn for ri in r])
    return b

print("== B: Lanczos vs exact b_n = sqrt(n(n-1/2))")
b127 = lanczos_127(50, 2000, 80)
bmp = lanczos_mp_reorth(50, 2000, 80)
for n in [1, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50]:
    ex = b_exact(n)
    print("  n=%2d  exact %.12f   127 %.12f (err %.1e)   mp-reorth %s (err %.1e)" % (
        n, float(ex), b127[n], abs(b127[n] - float(ex)), mp.nstr(bmp[n], 14), float(abs(bmp[n] - ex))))
sys.stdout.flush()

# ---------- C: (0,0) entry ----------
print("\n== C: e0^T cos(u J_N) e0  vs  1/sqrt(cosh u)   (abs error)")
us = [("log2", np.log(2)), ("log3", np.log(3)), ("log5", np.log(5)), ("log7", np.log(7)),
      ("log13", np.log(13)), ("log29", np.log(29)), ("log97", np.log(97)), ("log199", np.log(199)),
      ("log499", np.log(499)), ("3log499", 3 * np.log(499))]
print("  N     " + " ".join("%9s" % k for k, _ in us) + "   #eig in [-1,1]")
for N in [15, 20, 30, 40, 50, 100, 200, 400, 800, 1600, 3200]:
    off = np.array([np.sqrt(n * (n - 0.5)) for n in range(1, N)])
    lam, V = eigh_tridiagonal(np.zeros(N), off)
    w0 = V[0, :] ** 2
    errs = [abs(np.sum(w0 * np.cos(u * lam)) - 1 / np.sqrt(np.cosh(u))) for _, u in us]
    print("  %-5d " % N + " ".join("%9.1e" % e for e in errs) + "   %d" % np.sum(np.abs(lam) <= 1))
sys.stdout.flush()

# mp cross-check at N = 50
N = 50
Jmp = mp.zeros(N, N)
for n in range(1, N):
    Jmp[n - 1, n] = Jmp[n, n - 1] = b_exact(n)
E, Q = mp.eigsy(Jmp)
for k, u in us[:4]:
    val = mp.fsum(Q[0, i] ** 2 * mp.cos(mp.mpf(u) * E[i]) for i in range(N))
    print("  mp N=50 %-6s  %s  vs  %s" % (k, mp.nstr(val, 20), mp.nstr(1 / mp.sqrt(mp.cosh(u)), 20)))
sys.stdout.flush()

# ---------- D: the gate ----------
forms = Newforms(167, 2, names='a')
f = forms[1]
Kf = f.hecke_eigenvalue_field(); sig = Kf.complex_embeddings()[0]
def ap(p):
    try: return float(sig(f.coefficient(p)).real())
    except Exception: return float(f.coefficient(p))

def prime_terms(Pm):
    out = []
    for p in prime_range(2, Pm):
        a = ap(p); bound = 2 * np.sqrt(float(p))
        if abs(a) > bound + 0.01: continue
        th = np.arccos(min(max(a / bound, -1), 1))
        for m in range(1, 4):
            out.append((m * np.log(float(p)), 2 * np.cos(m * th) * np.log(float(p)) / float(p) ** (m / 2.0) / np.pi))
    return out

def gate_mp(N, Pm):
    Jm = mp.zeros(N, N)
    for n in range(1, N):
        Jm[n - 1, n] = Jm[n, n - 1] = b_exact(n)
    E, Q = mp.eigsy(Jm)
    W = Jm * Jm
    for i in range(N): W[i, i] += i
    for u, c in prime_terms(Pm):
        cosd = [mp.cos(mp.mpf(u) * E[i]) for i in range(N)]
        for j in range(N):
            for k in range(j, N):
                v = c * mp.fsum(Q[j, i] * Q[k, i] * cosd[i] for i in range(N))
                W[j, k] -= v
                if k != j: W[k, j] -= v
    ev = sorted(mp.eigsy(W, eigvals_only=True))
    return ev

def gate_np(N, Pm):
    off = np.array([np.sqrt(n * (n - 0.5)) for n in range(1, N)])
    lam, V = eigh_tridiagonal(np.zeros(N), off)
    J = np.diag(off, 1) + np.diag(off, -1)
    W = J @ J + np.diag(np.arange(N, dtype=float))
    for u, c in prime_terms(Pm):
        W -= c * (V * np.cos(u * lam)) @ V.T
    return np.sort(eigh(W, eigvals_only=True))

print("\n== D: gate with prime terms c * cos(m log p J)   (127 got dim(Sonin) = 2,2,3,5,6)")
print("  size  P_max  prec   dim(Sonin)  min_eig        gap        N-=2?")
for N, Pm in [(15, 200), (20, 300), (30, 400), (40, 500), (50, 500)]:
    ev = gate_mp(N, Pm)
    neg = [e for e in ev if e < -1e-8]; pos = [e for e in ev if e > 1e-8]
    gap = (min(pos) - max(neg)) if neg and pos else float('inf')
    print("  %4d  %5d  mp40   %2d          %+12.6f   %10.6f   %s" % (
        N, Pm, len(neg), float(ev[0]), float(gap), "YES" if len(neg) == 2 else "NO"))
    sys.stdout.flush()
for N, Pm in [(50, 500), (100, 500), (200, 500), (400, 500), (800, 500)]:
    ev = gate_np(N, Pm)
    neg = ev[ev < -1e-8]; pos = ev[ev > 1e-8]
    gap = (pos.min() - neg.max()) if len(neg) and len(pos) else float('inf')
    print("  %4d  %5d  f64    %2d          %+12.6f   %10.6f   %s" % (
        N, Pm, len(neg), ev[0], gap, "YES" if len(neg) == 2 else "NO"))
    sys.stdout.flush()
