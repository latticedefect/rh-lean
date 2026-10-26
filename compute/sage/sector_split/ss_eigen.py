# ss_eigen.py -- numerical Hecke eigenbasis check of the sector identity (float64, exp_hecke_generator caches, B_q for q <= 47/43).
# Usage: PYTHONDONTWRITEBYTECODE=1 sage -python ss_eigen.py p   -> eigen_<p>.json, eigen_<p>.log
# Normalised coordinates Sq = U^{-1/2} B_q U^{1/2} (symmetric), e = U^{1/2} P_eta, W = permutation (u o W = u).
# Gross weights w_f = |<f, e>|^2 (f orthonormal real eigenvectors), a_f^W = f^T W f; S+-(n) = sum_{a_f^W = +-1} w_f lambda_f(n)
# compared with (S +- D)/2 of the rows for every n <= NMAX whose prime factors are all <= QMAX.
import sys, json, math, numpy as np
p = int(sys.argv[1])
L = np.load("../exp_hecke_generator/level_%d.npz" % p)
u = L["u"]; H = len(u); xs = [int(a) for a in L["CM"]]; Wp = [int(a) for a in L["Wperm"]]
qs = [int(q) for q in L["primes"]]
Dh = np.sqrt(u)
Sq = {q: (L["B%d" % q] / Dh[:, None]) * Dh[None, :] for q in qs}
Wm = np.zeros((H, H))
for a in range(H): Wm[Wp[a], a] = 1
rng = np.random.default_rng(7)
C = sum(rng.normal() * Sq[q] / math.sqrt(q) for q in qs)
ev, F = np.linalg.eigh((C + C.T) / 2)
lam = {q: np.einsum('ij,ik,kj->j', F, Sq[q], F) for q in qs}
off = max(np.max(np.abs(F.T @ Sq[q] @ F - np.diag(lam[q]))) for q in qs)
aW = np.einsum('ij,ik,kj->j', F, Wm, F)
offW = np.max(np.abs(F.T @ Wm @ F - np.diag(aW)))
om = complex(-0.5, math.sqrt(3) / 2)
P = np.zeros(H, complex)
for k, a in enumerate(xs): P[a] += om ** k
e = Dh * P
w = np.abs(F.T @ e) ** 2
eis = int(np.argmin(np.abs(lam[2] - 3)))
P0 = np.zeros(H); P0[xs] = 1; w0 = np.abs(F.T @ (Dh * P0)) ** 2
cusp = np.array([j for j in range(H) if j != eis])
plus = cusp[aW[cusp] > 0]; minus = cusp[aW[cusp] < 0]
res = dict(p=p, H=H, eig_offdiag=float(off), W_offdiag=float(offW), W_eigs_pm1=float(np.max(np.abs(np.abs(aW) - 1))),
           eis_lambda2=float(lam[2][eis]), eis_W=float(aW[eis]), eis_weight=float(w[eis]), sum_w=float(w.sum()),
           sum_w_plus=float(w[plus].sum()), sum_w_minus=float(w[minus].sum()), dim_plus=len(plus), dim_minus=len(minus),
           min_w=float(w[cusp].min()), n_w_below_1em10=int(np.sum(w[cusp] < 1e-10)),
           triv_w_plus=float(w0[plus].sum()), triv_w_minus=float(w0[minus].sum()), triv_max_w_minus=float(w0[minus].max()),
           deligne_max=float(max(np.max(np.abs(lam[q][cusp]) / (2 * math.sqrt(q))) for q in qs)))
# rows to compare
if p in (167, 1013):
    Z = np.load("rows_%d.npz" % p); S, D = Z["S"], Z["D"]
else:
    Z = np.load("/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz" % p)
    S = Z["G"][1][1].real; D = Z["D_f%d_r1" % {5003: 0}[p]].real
NM = min(len(S) - 1, 20000)
QMAX = max(qs)
def lamn(n, j):
    r = np.ones(len(j)); m = n
    for q in qs:
        if m % q == 0:
            k = 0
            while m % q == 0: m //= q; k += 1
            a, b = np.ones(len(j)), lam[q][j]
            for _ in range(k - 1): a, b = b, lam[q][j] * b - q * a
            r = r * (b if k >= 1 else 1)
    return r if m == 1 else None
dev = []; cnt = 0
for n in range(1, NM + 1):
    lp = lamn(n, plus); lm = lamn(n, minus)
    if lp is None: continue
    cnt += 1
    sp = float(w[plus] @ lp); sm = float(w[minus] @ lm)
    dev.append(max(abs(sp - (S[n] + D[n]) / 2), abs(sm - (S[n] - D[n]) / 2)) / max(1.0, abs(S[n]) + abs(D[n])))
res["n_checked"] = cnt; res["max_rel_dev_sectors"] = float(max(dev)); res["QMAX"] = QMAX; res["NM"] = NM
res["w_plus_sorted_top"] = sorted(w[plus].tolist(), reverse=True)[:6]; res["w_minus_sorted_top"] = sorted(w[minus].tolist(), reverse=True)[:6]
json.dump(res, open("eigen_%d.json" % p, "w"), indent=1)
with open("eigen_%d.log" % p, "w") as fh:
    for k, v in res.items(): fh.write("%s: %s\n" % (k, v)); print("[p=%d] %s: %s" % (p, k, v))
