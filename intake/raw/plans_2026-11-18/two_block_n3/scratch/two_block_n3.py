"""two_block_n3 (quick test, not registered): level_three_block's two-block test one rung up, widen_core at n = 3.
Level x = 4, windows on [-a, a] with a = log 4 / 2, primes 2 and 3 (m = 4 sits at the support edge: F(2) = 0).
Q_kappa = A + kappa c c^T on even Legendre modes; V_N = first N modes, H = complement;
gamma = ||Q_V^{-1/2} B_VH||^2 against mu_F(N) = max_T k(T) - C - (k(T) - k(0)) eps_N(T), C = sum_{m<4} 2 Lambda(m) m^{-1/2}.
Matrices: widen_budget.level unchanged; fourier_bound, constrained_min from level_three_block unchanged.

Usage (repo root, sage -python):
  two_block_n3.py mats <cache.json> <J> <dps> <comb> <out.json>
  two_block_n3.py analyse <mats.json> <Jp,Jp> <out.json>
"""
import sys, os, json, time
from fractions import Fraction

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[".."] * 5))
sys.path.insert(0, os.path.join(ROOT, "compute", "sage", "widen_budget"))
sys.path.insert(0, os.path.join(ROOT, "compute", "sage", "level_three_block"))
import widen_budget as wb
import level_three_block as ltb

XINT = 4
NGL = 300
NS = [6, 8, 10, 12, 16, 20, 24, 30, 40]
KAPPAS = [1e2, 1e3, 1e4, 1e5, 1e6]

def stage_mats(cache, J, dps, comb, out):
    import mpmath as mp
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, J)
    nodes = wb.gl_nodes(mp, NGL)
    L = wb.level(mp, data, nodes, XINT, J, mp.mpf(Fraction(comb)))
    primes = sorted(L["Pr"].keys())
    assert primes == [2, 3], primes
    A = L["Ar"] + wb.msum(mp, J, L["Pr"].values())
    G, c, a = L["G"], L["c"], L["a"]
    offdiag = max(abs(G[i, j]) for i in range(J) for j in range(J) if i != j)
    d = [1 / mp.sqrt(G[i, i]) for i in range(J)]
    B = [[mp.nstr(A[i, j] * d[i] * d[j], 45) for j in range(J)] for i in range(J)]
    b = [mp.nstr(c[i] * d[i], 45) for i in range(J)]
    # photon-free minimum on V_J at full precision (mpmath), the widen_budget lambda(4) check
    Bm = mp.matrix(J, J)
    for i in range(J):
        for j in range(J): Bm[i, j] = A[i, j] * d[i] * d[j]
    bm = mp.matrix([c[i] * d[i] for i in range(J)])
    # orthonormal complement of bm by Gram-Schmidt
    Zc = []
    for k in range(J):
        v = mp.matrix([1 if i == k else 0 for i in range(J)])
        for w in [bm / mp.norm(bm)] + Zc:
            v = v - (w.T * v)[0] * w
        nv = mp.norm(v)
        if nv > mp.mpf(10) ** (-dps // 3) and len(Zc) < J - 1: Zc.append(v / nv)
    Zm = mp.matrix(J, J - 1)
    for k, v in enumerate(Zc):
        for i in range(J): Zm[i, k] = v[i]
    M = Zm.T * Bm * Zm
    ev = mp.eigsy(M, eigvals_only=True)
    lam_c = min(ev)
    json.dump({"dps": dps, "comb": comb, "J": J, "NGL": NGL, "x": XINT, "primes": primes, "a": mp.nstr(a, 45),
               "gram_offdiag_max": mp.nstr(offdiag, 5), "lam_c_mp": mp.nstr(lam_c, 20), "B": B, "b": b,
               "wall_s": round(time.time() - t0, 1)}, open(out, "w"))
    print(f"mats x={XINT} J={J} dps={dps} comb={comb}: primes {primes}, gram offdiag {mp.nstr(offdiag, 3)}, "
          f"photon-free min on V_J (mp) {mp.nstr(lam_c, 12)}, {time.time() - t0:.0f}s", flush=True)

def stage_analyse(mats, jps, out):
    import numpy as np
    from mpmath import mpf
    D = json.load(open(mats))
    J = D["J"]
    Bf = np.array([[float(mpf(x)) for x in row] for row in D["B"]])
    bf = np.array([float(mpf(x)) for x in D["b"]])
    a = float(mpf(D["a"]))
    asym = float(np.max(np.abs(Bf - Bf.T)))
    Bf = (Bf + Bf.T) / 2
    comb = float(Fraction(D["comb"]))
    C = comb * sum(2 * np.log(p) / np.sqrt(p) for p in D["primes"])
    ltb.NS = [N for N in NS if N < max(jps)]
    muF, k0, checks = ltb.fourier_bound(np, a, C)
    rows = []
    for Jp in jps:
        A = Bf[:Jp, :Jp]; cv = bf[:Jp]
        lam_c_full = ltb.constrained_min(np, A, cv)
        for N in ltb.NS:
            if N >= Jp: continue
            mu_fin = float(np.linalg.eigvalsh(A[N:, N:])[0])
            lam_c = ltb.constrained_min(np, A[:N, :N], cv[:N])
            for kap in KAPPAS:
                Q = A + kap * np.outer(cv, cv)
                QV, QVH = Q[:N, :N], Q[:N, N:]
                ev, U = np.linalg.eigh(QV)
                r = {"Jp": Jp, "N": N, "kappa": kap, "lam0": float(ev[0]), "lam1": float(ev[1]), "lam_c_V": lam_c,
                     "lam_c_full": lam_c_full, "mu_fin": mu_fin, "mu_F": muF[N]["mu_F"], "T_F": muF[N]["T"]}
                if ev[0] > 0:
                    M = (U @ np.diag(ev ** -0.5) @ U.T) @ QVH
                    r["gamma"] = float(np.linalg.norm(M, 2) ** 2)
                    r["beta0"] = float(np.linalg.norm(QVH.T @ U[:, 0]))
                    r["beta0sq_over_lam0"] = r["beta0"] ** 2 / float(ev[0])
                    S = Q[N:, N:] - QVH.T @ np.linalg.solve(QV, QVH)
                    r["schur_min"] = float(np.linalg.eigvalsh((S + S.T) / 2)[0])
                else:
                    r["gamma"] = r["beta0"] = r["beta0sq_over_lam0"] = r["schur_min"] = None
                rows.append(r)
    json.dump({"source": mats, "dps": D["dps"], "comb": D["comb"], "a": a, "C": C, "asym": asym, "k0": k0,
               "checks": checks, "lam_c_mp": D["lam_c_mp"], "muF": {str(k): v for k, v in muF.items()}, "rows": rows},
              open(out, "w"), indent=1)
    lo, hi = min(jps), max(jps)
    print(f"x={XINT} a={a:.6f} C={C:.6f} k0={k0:.6f} asym {asym:.1e} checks {checks}")
    print(f"photon-free min on V_{J} (mp): {D['lam_c_mp']}; float on V_{hi}: {[r for r in rows if r['Jp'] == hi][0]['lam_c_full']:.4e}")
    print(f"| N | best kappa | lam0 | gamma({hi}) | gamma({lo}) | beta0^2/lam0 | mu_fin({hi}) | mu_F (T) | gamma/mu_F | schur min | pass |")
    for N in ltb.NS:
        best = None
        for kap in KAPPAS:
            rh = [r for r in rows if r["Jp"] == hi and r["N"] == N and r["kappa"] == kap]
            rl = [r for r in rows if r["Jp"] == lo and r["N"] == N and r["kappa"] == kap]
            if not rh or not rl or rh[0]["gamma"] is None or rl[0]["gamma"] is None: continue
            rh, rl = rh[0], rl[0]
            ok = rh["gamma"] <= rh["mu_F"] / 2 and abs(rh["gamma"] - rl["gamma"]) <= 0.1 * rh["gamma"]
            ratio = rh["gamma"] / rh["mu_F"] if rh["mu_F"] > 0 else float("inf")
            if best is None or ratio < best[0]: best = (ratio, kap, ok, rh, rl)
        if best is None:
            r = [r for r in rows if r["Jp"] == hi and r["N"] == N][-1]
            print(f"| {N} | - | Q_V not > 0 (lam0 {r['lam0']:.3e} at kappa {r['kappa']:.0e}; lam_c(V_N) {r['lam_c_V']:.3e}) | | | | | {r['mu_F']:.4f} ({r['T_F']}) | | | no |")
            continue
        ratio, kap, ok, rh, rl = best
        print(f"| {N} | {kap:.0e} | {rh['lam0']:.4e} | {rh['gamma']:.4e} | {rl['gamma']:.4e} | {rh['beta0sq_over_lam0']:.4e} | "
              f"{rh['mu_fin']:.4f} | {rh['mu_F']:.4f} ({rh['T_F']}) | {ratio:.3e} | {rh['schur_min']:.3e} | {'yes' if ok else 'no'} |")

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "mats": stage_mats(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6])
    elif cmd == "analyse": stage_analyse(sys.argv[2], [int(t) for t in sys.argv[3].split(",")], sys.argv[4])
