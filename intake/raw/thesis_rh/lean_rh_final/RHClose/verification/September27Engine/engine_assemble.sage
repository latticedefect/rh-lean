"""
engine_assemble.sage (2026-09-27)
From engine_simulate_nodes.jsonl: entry centres C_il = sum (3/16) w_j g_i g_l m and product radii R_il (mpmath, 60
digits), h_i by the exact-moment cosh series, pencil = 2 h_i h_l + (mu - lam) delta_il 2a/(4i+1) + C_il/pi with radius
(R_il + 3e-14)/pi + mu_rad * 2a/(4i+1) delta_il, for mu_rad in {1.5e-10 (farFloor_bounds), 1e-15}.
Compares with receipt 299's arb pencil (build_pencil) and tries the dominance certificate with V = eigenvectors.
Writes engine_assemble.json.
"""
import json, os, sys, time, importlib.util, importlib.machinery
import mpmath as mp
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import engine_mirror as e
mp.mp.dps = 60
J = 45
ALO = mp.mpf(547636693701297529412127) / mp.mpf(10) ** 24
AHI = mp.mpf(547636693701297529412130) / mp.mpf(10) ** 24
a = mp.log(mp.mpf(299) / 100) / 2
Sg = mp.mpf(2) ** 160; S = mp.mpf(2) ** 200; QN = mp.mpf(2) ** 68
lam = mp.mpf(2437) / mp.mpf(10) ** 11
rule = json.load(open(os.path.join(HERE, "rule18.json")))
W = [mp.mpf(int(v)) / mp.mpf(2) ** 64 for v in rule["W"]]
tailc = mp.sqrt(2) * 2 * mp.mpf(25) ** 180 / mp.factorial(180)
t0 = time.time()
C = [[mp.mpf(0)] * J for _ in range(J)]; R = [[mp.mpf(0)] * J for _ in range(J)]
maxe = mp.mpf(0); maxem = mp.mpf(0)
for line in open(os.path.join(HERE, "engine_simulate_nodes.jsonl")):
    row = json.loads(line)
    for rec in row["nodes"]:
        P = mp.mpf(int(rec["P"])); tau = P / QN
        w = mp.mpf(3) / 16 * W[rec["j"]]
        gh = []; ge = []
        for i in range(J):
            gv, gr = int(rec["g"][i][0]), int(rec["g"][i][1])
            gh.append(ALO * gv / Sg)
            c_i = mp.sqrt(mp.mpf(2) / (4 * i + 1))
            err = AHI * (gr / Sg + c_i * tailc + c_i * mp.sqrt(mp.mpf(2) / 3) * tau * (AHI - ALO)) + (AHI - ALO) * abs(gv) / Sg
            ge.append(err); maxe = max(maxe, err)
        mh = mp.mpf(int(rec["m"][0])) / S; me = mp.mpf(int(rec["m"][1])) / S; maxem = max(maxem, me)
        for i in range(J):
            for l in range(i, J):
                prod = gh[i] * gh[l] * mh
                C[i][l] += w * prod
                R[i][l] += abs(w) * ((abs(gh[i]) + ge[i]) * (abs(gh[l]) + ge[l]) * (abs(mh) + me) - abs(prod))
print("sums done", time.time() - t0, "max g err", mp.nstr(maxe, 4), "max m err", mp.nstr(maxem, 4), flush=True)
# h_i
def s(i, m):
    return sum(F(e.legNum(i, j), 2 ** (2 * i) * (2 * j + 2 * m + 1)) for j in range(i + 1))
h = []
for i in range(J):
    tot = mp.mpf(0)
    for m in range(40):
        q = s(i, m)
        tot += (a / 2) ** (2 * m) / mp.factorial(2 * m) * mp.mpf(q.numerator) / q.denominator
    h.append(2 * a * tot)
mu = mp.re(mp.digamma(mp.mpf(1) / 4 + 45j / 2)) - mp.log(mp.pi) - mp.sqrt(2) * mp.log(2)
print("mu", mp.nstr(mu, 20), "a", mp.nstr(a, 20), flush=True)
cen = [[mp.mpf(0)] * J for _ in range(J)]; rad0 = [[mp.mpf(0)] * J for _ in range(J)]
for i in range(J):
    for l in range(J):
        ii, ll = min(i, l), max(i, l)
        cen[i][l] = 2 * h[i] * h[l] + C[ii][ll] / mp.pi + ((mu - lam) * 2 * a / (4 * i + 1) if i == l else 0)
        rad0[i][l] = (R[ii][ll] + mp.mpf(3) / 10 ** 14) / mp.pi
out = {"max_node_g_err": mp.nstr(maxe, 5), "max_node_m_err": mp.nstr(maxem, 5),
       "max_entry_radius_quad": mp.nstr(max(rad0[i][l] for i in range(J) for l in range(J)), 5)}
# compare with receipt 299
SAGE_DIR = os.path.abspath(os.path.join(HERE, "../../../../sage"))
ld = importlib.machinery.SourceFileLoader("r299", os.path.join(SAGE_DIR, "299_legendre_block_margin.sage"))
sp = importlib.util.spec_from_loader("r299", ld); r299 = importlib.util.module_from_spec(sp)
cwd = os.getcwd(); os.chdir(SAGE_DIR); ld.exec_module(r299)
rep, pen = r299.build_pencil(299, 100, 45, 45, 200, 160)
os.chdir(cwd)
dmax = mp.mpf(0)
for i in range(J):
    for l in range(J):
        ref = mp.mpf(str(pen["Mhat"][i][l].mid())) - (lam * mp.mpf(str(pen["Ghat"][i].mid())) if i == l else 0)
        dmax = max(dmax, abs(ref - cen[i][l]))
out["max_abs_diff_vs_299"] = mp.nstr(dmax, 5)
print("max |ours - 299|", mp.nstr(dmax, 5), flush=True)
# certificate trial
A = mp.matrix(J, J)
for i in range(J):
    for l in range(J):
        A[i, l] = (cen[i][l] + cen[l][i]) / 2
E, Vm = mp.eigsy(A)
ev = sorted([E[k] for k in range(J)])
out["eig_min"] = mp.nstr(ev[0], 8); out["eig_next"] = mp.nstr(ev[1], 8)
for murad in [mp.mpf("1.5e-10"), mp.mpf("1e-15")]:
    rad = [[rad0[i][l] + (murad * 2 * a / (4 * i + 1) if i == l else 0) for l in range(J)] for i in range(J)]
    Cm = Vm.T * A * Vm
    absV = mp.matrix(J, J)
    for i in range(J):
        for l in range(J):
            absV[i, l] = abs(Vm[i, l])
    Rm = mp.matrix(J, J)
    for i in range(J):
        for l in range(J):
            Rm[i, l] = rad[i][l]
    Em = absV.T * Rm * absV
    worst = None
    for i in range(J):
        lhs = sum(abs(Cm[i, l]) + Em[i, l] for l in range(J))
        rhs = 2 * (Cm[i, i] - Em[i, i])
        slack = rhs - lhs
        worst = slack if worst is None or slack < worst else worst
    out[f"dominance_worst_slack_murad_{mp.nstr(murad, 2)}"] = mp.nstr(worst, 6)
    print("mu radius", mp.nstr(murad, 2), "worst dominance slack", mp.nstr(worst, 6), flush=True)
json.dump(out, open(os.path.join(HERE, "engine_assemble.json"), "w"), indent=1)
print(json.dumps(out, indent=1))
