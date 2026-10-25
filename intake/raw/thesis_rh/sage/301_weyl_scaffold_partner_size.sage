"""
301_weyl_scaffold_partner_size.sage  (2026-09-04)

Size of the Weyl-scaffold sum S_W(L) = Σ_{q ≤ e^L, q a prime power} c_q(L)·(q² − 3q + 1), with the window's
comb coefficients c_q(L) = log p · Acorr(log q, L)/√q (278/282's window analytics, reused verbatim), against
the measured offsets BC − W = +2.79, +4.79, +9.16 at L = 4, 5, 6 (receipt 282, 2026-09-02vv) and the comb(L)
itself.  Also S_q(L) = Σ c_q·q and the 12/(p−1)-normalized value at p = 167.  Numbers only.
Receipt: _out/301_weyl_scaffold_partner_size.{json,stdout.txt}
"""
import json, os
from math import log, sqrt, sinh, cosh, exp

def Acorr(t, L):
    t = abs(t)
    if t >= L: return 0.0
    return sinh((L - t)/2.0) + ((L - t)/2.0)*cosh(t/2.0)

def prime_power_log(n):
    m = n; p = None; d = 2
    while d*d <= m:
        if m % d == 0:
            p = d
            while m % d == 0: m //= d
            break
        d += 1
    if p is None: return log(n)
    return log(p) if m == 1 else None

offset = {4: 2.79, 5: 4.79, 6: 9.16}   # receipt 282: mean(BC − W) at L = 4, 5, 6
rows = []
for L in (4, 5, 6):
    X = exp(L); comb = 0.0; SW = 0.0; SQ = 0.0; n = 2
    while n <= X:
        lp = prime_power_log(n)
        if lp is not None:
            c = lp*Acorr(log(n), L)/sqrt(n)
            comb += c; SW += c*(n*n - 3*n + 1); SQ += c*n
        n += 1
    row = dict(L=int(L), comb=float(comb), S_weyl=float(SW), S_q=float(SQ), offset_BC_minus_W=float(offset[L]),
               ratio_S_weyl_over_offset=float(SW/offset[L]), S_weyl_scaled_167=float(12.0/166.0*SW))
    rows.append(row)
    print("L=%d  comb=%.3f  S_weyl=%.1f  S_q=%.1f  BC-W=%.2f  S_weyl/(BC-W)=%.1f  (12/166)*S_weyl=%.2f" %
          (L, comb, SW, SQ, offset[L], SW/offset[L], 12.0/166.0*SW))
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(out, exist_ok=True)
json.dump(dict(script="301_weyl_scaffold_partner_size", date="2026-09-04", rows=rows),
          open(os.path.join(out, "301_weyl_scaffold_partner_size.json"), "w"), indent=1)
