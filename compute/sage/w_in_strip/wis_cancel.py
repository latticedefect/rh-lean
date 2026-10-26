# wis_cancel.py -- P5: at each off-line zero of Lambda_S (sector_split's zeros_<p>.json, row "offline", read from the receipt),
# Phi (independent: Lambda_eta from a(n), mpmath), E+, E- (nodes), Lambda_S (fz_common.QR, independent float), and the balance
# Phi + E+ + E- = Lambda_S = 0.   Usage: sage -python wis_cancel.py p   -> cancel_<p>.json/.log
import sys, json, math, time, cmath; sys.dont_write_bytecode = True
import numpy as np, fl_common as F, fz_common as fz, wis_common as W
p = int(sys.argv[1]); LOG = open("cancel_%d.log" % p, "w"); T0 = time.time()
def say(s): s = "[p=%d %6.1fs] %s" % (p, time.time() - T0, s); print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
d = F.load(p); Q = W.Epm("nodes_eta_%d.npz" % p)
Z = json.load(open("/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-26_sector_split/data/zeros_%d.json" % p))
zs = [complex(a, b) for a, b in Z["row"]["offline"]]
dq = dict(p=p, row="eta", S=d["S"], D=d["D"])
qr = {}
def lamS(z):
    k = min(int(z.imag // 5), 7)
    if k not in qr: qr[k] = fz.QR(dq, fz.band_alpha(5.0 * (k + 1)))
    return qr[k].lam([z])[0]
rows = []
say("%8s %8s | %10s %10s %10s | %7s %7s %7s | %9s %9s | %s" % ("Re", "Im", "|Phi|", "|E+|", "|E-|", "argPhi", "argE+", "argE-", "|sum|/max", "|LamS|/max", "cancelling pair"))
for z in zs:
    Ph = W.Phi_mp(d, z); P, M = Q.at([z]); Ep, Em = P[0], M[0]; L = lamS(z)
    mx = max(abs(Ph), abs(Ep), abs(Em))
    pair = "Phi vs E+" if abs(Em) < 0.1 * min(abs(Ph), abs(Ep)) else ("Phi vs E-" if abs(Ep) < 0.1 * min(abs(Ph), abs(Em)) else ("E+ vs E-" if abs(Ph) < 0.1 * min(abs(Ep), abs(Em)) else "all three"))
    r = dict(z=[z.real, z.imag], absPhi=abs(Ph), absEp=abs(Ep), absEm=abs(Em), argPhi=cmath.phase(Ph), argEp=cmath.phase(Ep), argEm=cmath.phase(Em),
             sum_rel=abs(Ph + Ep + Em) / mx, lamS_rel=abs(L) / mx, pair=pair, Em_over_Ep=abs(Em) / abs(Ep))
    rows.append(r)
    say("%8.4f %8.4f | %10.3e %10.3e %10.3e | %7.3f %7.3f %7.3f | %9.1e %9.1e | %s  (|E-|/|E+| = %.2e)" % (z.real, z.imag, abs(Ph), abs(Ep), abs(Em), r["argPhi"], r["argEp"], r["argEm"], r["sum_rel"], r["lamS_rel"], pair, r["Em_over_Ep"]))
json.dump(rows, open("cancel_%d.json" % p, "w"), indent=1)
