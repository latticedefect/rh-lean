"""
114_pole_leg_balance_limit.sage — 2026-07-02

Window Weil form on the truncated pole leg g_L = e^{-w/2} on [-L/2, L/2],
L = log x (single function, no basis). Computes, at dps 30:
  B_x = [2*M0*M1 + Arch - Comb](g_L) / e^{L/2}
with closed forms M0 = 2 sinh(L/2), M1 = L, A(u) = e^{-u/2}(e^{L/2}-e^{u-L/2}),
A(0) = 2 sinh(L/2); Arch = (-euler-ln pi)A(0)
+ 2*int_0^L [e^{-2u}A(0) - e^{-u/2}A(u)]/(1-e^{-2u}) du - A(0) ln(1-e^{-2L});
Comb = 2 sum_{n<=x} Lambda(n) n^{-1/2} A(log n).
Reports per x: B_x, and the renormalized lines pole/e^{L/2} (vs 2L),
comb/e^{L/2} (vs 2L - 2*euler - 2), thermal (vs -euler-ln pi), tower integral
(vs -2 ln 2). Reference constant: 2 + euler - ln(4 pi).
Zero-side partial: 2*sum_{gamma<=88} |G_L(gamma)|^2/e^{L/2} with
|G_L(tau)|^2 = (e^{L/2}+e^{-L/2}-2cos(tau L))/(1/4+tau^2), 25 zeta zeros.

Output: _out/114_pole_leg_balance_limit.json
"""

import json, os, time
from mpmath import mp, mpf, pi as mpi, log as mlog, exp as mexp, cos as mcos, \
    sinh as msinh, zetazero

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 114, "date": "2026-07-02", "rows": {}}
T0 = time.time()

mp.dps = 30
EULER = mp.euler
B_REF = 2 + EULER - mlog(4 * mpi)
receipt["B_reference_2_plus_gamma_minus_ln4pi"] = mp.nstr(B_REF, 20)
print("B reference =", mp.nstr(B_REF, 15))

mp.dps = 15
ZED = [mp.im(zetazero(k)) for k in range(1, 26)]
mp.dps = 30
ZED = [mpf(mp.nstr(z, 15)) for z in ZED]

XLIST = [5, 13, 50, 200, 1000, 5000, 20000]
for x in XLIST:
    L = mlog(x)
    eh = mexp(L / 2)
    M0 = 2 * msinh(L / 2)
    M1 = L
    pole = 2 * M0 * M1
    A0 = M0

    def A(u):
        return mexp(-u / 2) * (eh - mexp(u - L / 2))

    comb = mpf(0)
    for p in prime_range(2, x + 1):
        e = 1
        while p ** e <= x:
            n = p ** e
            comb += 2 * mlog(p) / mp.sqrt(n) * A(mlog(n))
            e += 1

    fint = lambda u: (mexp(-2 * u) * A0 - mexp(-u / 2) * A(u)) / (1 - mexp(-2 * u))
    tower_int = 2 * mp.quad(fint, [0, L])
    thermal = (-EULER - mlog(mpi)) * A0
    tailterm = -A0 * mlog(1 - mexp(-2 * L))
    arch = thermal + tower_int + tailterm

    W = pole + arch - comb
    Bx = W / eh

    zero_partial = mp.fsum([2 * (eh + 1 / eh - 2 * mcos(g * L)) /
                            ((mpf(1) / 4 + g ** 2) * eh) for g in ZED])

    row = {
        "L": mp.nstr(L, 10),
        "B_x": mp.nstr(Bx, 12),
        "B_x_minus_B": mp.nstr(Bx - B_REF, 6),
        "pole_renorm_minus_2L": mp.nstr(pole / eh - 2 * L, 8),
        "comb_renorm_minus_[2L-2g-2]": mp.nstr(comb / eh - (2 * L - 2 * EULER - 2), 8),
        "thermal_renorm": mp.nstr(thermal / eh, 10),
        "thermal_limit": mp.nstr(-EULER - mlog(mpi), 10),
        "tower_renorm": mp.nstr(tower_int / eh, 10),
        "tower_limit_minus2ln2": mp.nstr(-2 * mlog(2), 10),
        "tail_renorm": mp.nstr(tailterm / eh, 6),
        "zero_side_partial_25zeros": mp.nstr(zero_partial, 8)}
    receipt["rows"][str(int(x))] = row
    print("x=%-6d B_x = %-16s  B_x - B = %-12s  comb_dev = %-12s tower_dev = %s"
          % (x, row["B_x"], row["B_x_minus_B"],
             row["comb_renorm_minus_[2L-2g-2]"],
             mp.nstr(tower_int / eh + 2 * mlog(2), 6)))

receipt["runtime_sec"] = float(time.time() - T0)

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    try:
        if o in ZZ:
            return int(o)
    except Exception:
        pass
    if isinstance(o, float):
        return o
    return o if isinstance(o, (str, int)) else str(o)

path = os.path.join(OUT, "114_pole_leg_balance_limit.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path, " runtime %.1fs" % (time.time() - T0))
