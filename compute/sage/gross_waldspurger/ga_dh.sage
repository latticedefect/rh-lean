# ga_dh.sage -- part (b): the term distribution of Lambda_S(rho) = sum_f w_f Lambda(f, rho) at the level's strip zeros, p = 5003.
# Usage: sage ga_dh.sage NB NCPU  -> ga_dh_5003.json, ga_dh_5003.npz
# Data: ../exp_hecke_generator/level_5003.npz (B_q, q <= 43; u; CM; Wperm), ../exp_sector_split/zeros_5003.json (Lambda_S zeros).
# CM columns of M(n) = T(n)U (theta series of L_i conj(L_b), b in CM) rebuilt here for n <= NB.
import sys, json, time
import numpy as np
import mpmath as mp
sys.stdout.reconfigure(line_buffering=True)
NB = int(sys.argv[1]); NCPU = int(sys.argv[2]); p = int(5003)
t0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - t0), *a)
lev = np.load("../exp_hecke_generator/level_5003.npz")
u = lev["u"]; CM = [int(a) for a in lev["CM"]]; Wp = [int(a) for a in lev["Wperm"]]; H = int(lev["H"])
prq = [int(q) for q in lev["primes"]]
Br = BrandtModule(p); Lid = Br.right_ideals(); assert len(Lid) == H
uS = [2 * ZZ(x) for x in Br.monodromy_weights()]; assert [float(a) for a in uS] == list(u)
log("H", H, "CM", CM, "W on CM", [Wp[a] for a in CM])
@parallel(ncpus=NCPU)
def col(i, b, prec):
    return [int(t) for t in Lid[i].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]
M = {b: np.zeros((NB + 1, H)) for b in CM}
for (args, kw), val in col([(i, b, NB) for b in CM for i in range(H)]):
    i, b = args[0], args[1]; M[b][:, i] = val
log("CM columns to n = %d done" % NB)
w3 = np.exp(2j * np.pi / 3)
P = np.zeros(H, complex)
for k, a in enumerate(CM): P[a] += w3 ** k
Y = sum(P[b] * M[b] for b in CM)                    # Y[n] = M(n) P = B(n) x  (x = U P)
x = u * P
S = np.array([np.vdot(x, Y[n] / u).conjugate() for n in range(NB + 1)])  # <B(n)x, x> = (B x)^T U^-1 conj(x)
Wm = np.zeros((H, H)); 
for a in range(H): Wm[Wp[a], a] = 1
Dv = np.array([np.sum((Y[n] / u)[[Wp[a] for a in range(H)]] * 0) for n in range(NB + 1)])
# D(n) = <B(n) W x, x>; W x = U (W P) (u o W = u); B(n) W x = M(n) (W P)
WP = np.zeros(H, complex)
for a in range(H): WP[Wp[a]] += P[a]
YW = sum(WP[b] * M[b] for b in CM if WP[b] != 0) if all(Wp[a] in CM for a in CM) else None
D = np.array([np.sum(YW[n] / u * np.conj(x)) for n in range(NB + 1)])
S2 = np.array([np.sum(Y[n] / u * np.conj(x)) for n in range(NB + 1)])
log("S(1..6)", np.round(S2[1:7].real, 9), "D(1..6)", np.round(D[1:7], 9), "S(47), D(47)", S2[47], D[47])
# eigenbasis from B_q (symmetric frame A = U^-1/2 B U^1/2)
sq = np.sqrt(u)
A = {q: (lev["B%d" % q] * sq[None, :]) / sq[:, None] for q in prq}
rng = np.random.default_rng(int(20261026))
cq = rng.normal(size=len(prq))
Ag = sum(c * A[q] for c, q in zip(cq, prq)); Ag = (Ag + Ag.T) / 2
ev, E = np.linalg.eigh(Ag)
gaps = np.diff(ev); log("generic eig min gap %.3e" % gaps.min())
lam = {q: np.einsum("if,ij,jf->f", E, A[q], E) for q in prq}
res = max(np.linalg.norm(A[q] @ E - E * lam[q][None, :]) for q in prq)
log("joint eigenvector residual max_q ||A_q E - E diag|| = %.2e" % res)
z = P * sq                                           # z = U^-1/2 x
c_f = E.T @ z                                        # <x, f>-type coefficient (E real)
wf = np.abs(c_f) ** 2
epsf = np.einsum("if,ij,jf->f", E, Wm, E)
log("sum w = %.12f; eps range %.3f..%.3f; mass eps=+1 %.12f, eps=-1 %.12f" % (wf.sum(), epsf.min(), epsf.max(), wf[epsf > 0].sum(), wf[epsf < 0].sum()))
eis = int(np.argmax(np.abs(lam[2] - 3) < 1e-8)); log("Eisenstein index", eis, "w_eis = %.2e" % wf[eis])
# S_f(n) = (e_f . A(n) z) conj(e_f . z),  A(n) z = U^-1/2 M(n) P = Y[n] / sq
Sf = np.array([(E.T @ (Y[n] / sq)) * np.conj(c_f) for n in range(NB + 1)])   # (NB+1, H)
errS = np.max(np.abs(Sf.sum(axis=1) - S2)); errD = np.max(np.abs((Sf * epsf[None, :]).sum(axis=1) - D))
log("check sum_f S_f(n) = S(n): %.2e ; sum_f eps_f S_f(n) = D(n): %.2e (n <= %d)" % (errS, errD, NB))
# Hecke check: S_f(q) = w_f lambda_f(q)
errH = max(np.max(np.abs(Sf[q] - wf * lam[q])) for q in prq if q <= NB)
log("check S_f(q) = w_f lambda_f(q), q <= 43: %.2e" % errH)
# AFE kernel G(s, n) = (sqrt p / 2 pi n)^s Gamma(s, 2 pi n / sqrt p)
mp.mp.dps = 25
sp = mp.sqrt(p)
def Gvec(s):
    return np.array([complex((sp / (2 * mp.pi * n)) ** s * mp.gammainc(s, 2 * mp.pi * n / sp)) for n in range(1, NB + 1)])
zr = json.load(open("../exp_sector_split/zeros_5003.json"))["row"]["zeros"]
pts = []
for (re, im) in zr:
    if im < 12: pts.append(("zero_offline" if abs(re - 0.5) > 0.02 else "zero_online", complex(re, im)))
rng2 = np.random.default_rng(int(7))
for k in range(int(20)): pts.append(("random", complex(rng2.uniform(0.45, 0.6), rng2.uniform(7, 11))))
pts.append(("line1", complex(1.0, 8.0))); pts.append(("line1", complex(1.0, 10.0)))
out = []
Sfn = Sf[1:NB + 1]
for kind, s in pts:
    g1 = Gvec(mp.mpc(s.real, s.imag)); g2 = Gvec(mp.mpc(2 - s.real, -s.imag))
    tf = (Sfn * g1[:, None]).sum(axis=0) + epsf * (Sfn * g2[:, None]).sum(axis=0)
    tf[eis] = 0
    LS = tf.sum(); Lp = tf[epsf > 0].sum(); Lm = tf[epsf < 0].sum()
    LS_rows = (S2[1:NB + 1] * g1).sum() + (D[1:NB + 1] * g2).sum()
    a = np.abs(tf); tot = a.sum(); srt = np.sort(a)[::-1]
    top = [float(srt[:k].sum() / tot) for k in (1, 2, 3, 5, 10)]
    half = int(np.searchsorted(np.cumsum(srt) / tot, 0.5) + 1)
    PR = float(tot ** 2 / (a ** 2).sum())
    # how many terms of each sector, and the share of the golden-like small orbits is n/a here
    idx = np.argsort(-a)[:5]
    out.append(dict(kind=kind, s=[s.real, s.imag], LS=[LS.real, LS.imag], LS_rows=[LS_rows.real, LS_rows.imag],
                    absLS_over_sum=float(abs(LS) / tot), Lplus=[Lp.real, Lp.imag], Lminus=[Lm.real, Lm.imag],
                    abs_Lp_over_Lm=float(abs(Lp) / abs(Lm)), top_share=top, n_half=half, participation=PR,
                    top5=[dict(f=int(i), w=float(wf[i]), eps=float(np.sign(epsf[i])), abs_t_share=float(a[i] / tot),
                               phase=float(np.angle(tf[i]))) for i in idx]))
    log("%-12s s=%.4f%+.4fi |Λ_S|/Σ|t| %.2e (rows %.2e) |Λ+|/|Λ-| %.4f top1/2/3/5/10 %s n_half %d PR %.1f" % (
        kind, s.real, s.imag, abs(LS) / tot, abs(LS_rows) / tot, abs(Lp) / abs(Lm), " ".join("%.3f" % t for t in top), half, PR))
json.dump(dict(p=p, NB=NB, checks=dict(errS=float(errS), errD=float(errD), errHecke=float(errH), joint_residual=float(res),
               sum_w=float(wf.sum()), mass_plus=float(wf[epsf > 0].sum()), mass_minus=float(wf[epsf < 0].sum()),
               n_w_below_1e10=int((wf < 1e-10).sum())), points=out, seconds=time.time() - t0), open("ga_dh_5003.json", "w"), indent=1, default=float)
np.savez("ga_dh_5003.npz", wf=wf, epsf=epsf, lam2=lam[2], lam3=lam[3], S=S2, D=D)
log("done")
