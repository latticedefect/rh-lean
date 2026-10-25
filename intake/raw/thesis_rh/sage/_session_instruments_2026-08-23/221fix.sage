# Corrected per-level predictor on 221's saved cells:
# S - T =? -(6/(p-1)) * sum_n w_n * [ sum_t H(4n-t^2)*chi_p(t^2-4n)  - lambda(n) + 4*H0*sqrt(n)*[n=sq] ]-ish
# report chi-part and lambda-part separately; fit against measured S-T.
import json
import numpy as np
from math import log as mlog, sqrt as msqrt
rows = [json.loads(l) for l in open("_out/221_cells.jsonl") if "S_norm" in l]
def carrier(L):
    a = L/2.0
    def A(t):
        t = abs(t)
        if t >= 2*a: return 0.0
        w = np.linspace(-a, a-t, 3001)
        return float(np.trapezoid(np.cosh(w/2.0)*np.cosh((w+t)/2.0), w))
    return A
def hur(N):
    if N == 0: return QQ(-1)/12
    if N < 0: return QQ(0)
    return QQ(pari(N).qfbhclassno())
print("th    p     X   S-T_meas   chi_part   lam_part   chi+lam")
out=[]
for r in sorted(rows, key=lambda r:(r["theta"], r["p"])):
    p = r["p"]; X = r["X"]; L = mlog(X)
    A = carrier(L)
    chi_s = 0.0; lam_s = 0.0
    n = 2
    while n <= X:
        f = factor(n)
        if len(f)==1 and n % p != 0:
            lam = float(mlog(int(f[0][0])))
            w = lam*A(mlog(n))/msqrt(n)
            cs = QQ(0)
            t = -int(2*msqrt(n))
            while t*t < 4*n:
                D = t*t-4*n
                cs += hur(-D)*kronecker(D,p)
                t += 1
            chi_s += w*float(cs)/2.0
            lamn = sum(min(d, n//d) for d in divisors(n))
            lam_s += w*float(lamn)/2.0
        n += 1
    chi_part = -12.0*chi_s/(p-1)
    lam_part = 12.0*lam_s/(p-1)     # sign per ES: hyperbolic enters with minus in Tr; net in S-T: +? report both
    meas = r["S_minus_T"]
    print("%.2f %5d %4d  %9.4f  %9.4f  %9.4f  %9.4f" % (r["theta"], p, X, meas, chi_part, lam_part, chi_part+lam_part))
    out.append({"theta":r["theta"],"p":p,"X":X,"meas":meas,"chi":chi_part,"lam":lam_part})
json.dump(out, open("_out/221b_corrected_predictor.json","w"), indent=1)
