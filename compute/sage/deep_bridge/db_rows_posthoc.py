# db_rows_posthoc.py OUTDIR : POST HOC (not registered) addition to (B2): the level-row error on scaled windows x <= c*N0
# and at common x, sup over x and max over the 8 heights, arithmetic rows against the random beyond-window rows.
# Uses the functions of db_rows.py (exec of its definitions; same seed for the random rows).
import sys, os, json, math
import numpy as np
OUT = sys.argv[1]
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "db_rows.py")).read().split("le, lk = None, None")[0]
sys.argv = [sys.argv[0], OUT]; exec(src)
CS = [1.5, 2, 5, 10, 30, 100]; XC = [1000, 3000, 7560]
le, lk = lam_targets(214419)
res = {}
for p in LEVELS:
    Z = np.load(BR + "rows_%d.npz" % p)
    S = Z["G"][1][1].real.astype(float).copy(); S[0] = 0; M = len(S) - 1; N0 = p // 108 + 1
    lg = np.log(np.maximum(np.arange(M + 1), 2)); lg[:2] = 1
    be = le[:M + 1] / lg; be[:2] = 0
    rows = {"arith": S}
    for draw in range(5):
        Sr = S.copy(); sg = rs.choice([-1.0, 1.0], size=M + 1); Sr[N0:] = np.abs(S[N0:]) * sg[N0:]; rows["random_%d" % draw] = Sr
    R = {}
    for nm, row in rows.items():
        c = logderiv_coeffs(row, M); b = c / lg; b[:2] = 0
        for eps in [0.0, 0.05]:
            E = np.max([np.abs(partials(b, complex(0.5 + eps, t), M) - partials(be, complex(0.5 + eps, t), M)) for t in TS], axis=0)
            run = np.maximum.accumulate(E)
            R["%s_%g" % (nm, eps)] = dict(scaled={str(cc): float(run[min(int(cc * N0), M)]) for cc in CS},
                                         common={str(x): float(run[x]) for x in XC if x <= M})
    res[str(p)] = dict(N0=N0, M=M, R=R)
    print(p, "N0", N0, "arith eps0 sup_{x<=cN0} max_t e:", R["arith_0"]["scaled"], "common:", R["arith_0"]["common"], flush=True)
    print(p, "  random eps0 (5 draws) at c=10:", [round(R["random_%d_0" % d]["scaled"]["10"], 3) for d in range(5)], flush=True)
json.dump(res, open(os.path.join(OUT, "rows_B2_posthoc.json"), "w"), indent=1)
