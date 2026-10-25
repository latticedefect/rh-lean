"""
307b: verification of receipt 307's negative.  2026-09-11

307 found bornWitness(p,g) >> weilForm(x,g) at every level and every window, with
bornWitness/dim constant (vertical Sato-Tate).  Before that is reported as a negative
against `scaffold_born_tower_transfer`, the two ways it could be MY error:

 (a) tau-truncation of the archimedean integral.  k(tau) < 0 for tau < ~6.3 and
     k(tau) ~ log(tau/2) > 0 after, so truncating DISCARDS positive mass and
     understates weilForm.  Swept TAUMAX to check weilForm has stabilised.
 (b) the floor.  bornWitness = 2*sum_i ghat(theta_i)^2 is a sum of squares, so it is
     bounded below by its photon term alone, 2*ghat(0)^2 (the Eisenstein eigenvalue
     t = 3 gives 3/(2 sqrt 2) > 1, which Real.arccos clips to 0).  Checked directly
     against weilForm, and against the pole term 2*M0^2.

Also reported: the Sato-Tate constant bornWitness/dim, and what the transfer would
require of a normalisation.

Outputs: _out/307b_transfer_negative_verification.jsonl
"""

import json, os
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 30

OUT = "_out/307b_transfer_negative_verification.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try: return float(v)
    except Exception: return str(v)
def row(d):
    fh.write(json.dumps(_san(d)) + "\n"); fh.flush()

def make_window(L):
    def g(w):
        w = float(w)
        if abs(w) >= L: return 0.0
        return float(exp(1 - 1 / (1 - (w / L) ** 2)))
    return g
def integ(f, a, b): return numerical_integral(f, a, b, max_points=600)[0]
def M0(g, L): return integ(lambda w: g(w) * exp(-w / 2), -L, L)
def ghat(g, L, tau): return integ(lambda w: g(w) * cos(tau * w), -L, L)
def archK(t):
    return float(mp_digamma(mpc(0.25, float(t) / 2)).real) - float(log(pi))
def autocorr(g, L, t):
    lo, hi = max(-L, -L - t), min(L, L - t)
    return 0.0 if hi <= lo else integ(lambda w: g(w) * g(w + t), lo, hi)
def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0
def primeComb(x, g, L):
    return sum(vonmangoldt(n) / float(sqrt(n)) * autocorr(g, L, float(log(n)))
               for n in range(2, int(floor(x)) + 1) if vonmangoldt(n) != 0.0)

print("(a) tau-truncation sweep: does weilForm stabilise?")
print("    %-6s %-10s %-16s %-16s %-16s" % ("x", "TAUMAX", "arch", "weilForm", "d(weilForm)"))
stable = {}
for x in [2.0, 11.0]:
    L = float(log(x) / 2); g = make_window(L)
    pole = 2 * M0(g, L) ** 2; comb = 2 * primeComb(x, g, L)
    prev = None
    for TM in [60.0, 120.0, 300.0, 1000.0, 3000.0]:
        arch = (1 / float(pi)) * integ(lambda t: ghat(g, L, t) ** 2 * archK(t), 1e-9, TM)
        W = pole + arch - comb
        d = "-" if prev is None else RR(W - prev).str(digits=6)
        print("    %-6s %-10s %-16s %-16s %-16s" % (x, TM, RR(arch).str(digits=10),
              RR(W).str(digits=11), d))
        row({"part": "a", "x": x, "TAUMAX": TM, "arch": RR(arch).str(digits=15),
             "weilForm": RR(W).str(digits=15)})
        prev = W
    stable[x] = (pole, comb, prev, L, g)

print("\n(b) the floor: bornWitness >= 2*ghat(0)^2, against weilForm and the pole")
print("    %-6s %-16s %-16s %-16s %-14s %-14s" %
      ("x", "weilForm", "2*ghat(0)^2", "pole 2*M0^2", "floor/weilForm", "floor<=W ?"))
for x in [2.0, 11.0]:
    pole, comb, W, L, g = stable[x]
    g0 = ghat(g, L, 0.0)
    floor = 2 * g0 ** 2
    print("    %-6s %-16s %-16s %-16s %-14s %-14s" % (x,
          RR(W).str(digits=11), RR(floor).str(digits=11), RR(pole).str(digits=11),
          RR(floor / W).str(digits=9), bool(floor <= W)))
    row({"part": "b", "x": x, "weilForm": RR(W).str(digits=15),
         "photon_floor": RR(floor).str(digits=15), "pole": RR(pole).str(digits=15),
         "floor_over_weilForm": RR(floor / W).str(digits=15),
         "floor_le_weilForm": bool(floor <= W),
         "ghat0_le_M0": bool(g0 <= M0(g, L))})

print("\n(c) the Sato-Tate constant bornWitness/dim (should be level-independent)")
LEVELS = [167, 197, 263, 349, 401, 499, 601, 701]
for x in [2.0, 11.0]:
    pole, comb, W, L, g = stable[x]
    print("    x = %s" % x)
    vals = []
    for p in LEVELS:
        T2 = BrandtModule(p).hecke_matrix(2).change_ring(QQ)
        eigs = [CDF(r).real() for r, m in T2.charpoly().roots(CDF) for _ in range(m)]
        d = T2.nrows()
        B = 2 * sum(ghat(g, L, float(arccos(max(-1.0, min(1.0, t / (2 * float(sqrt(2)))))))) ** 2
                    for t in eigs)
        vals.append(B / d)
        print("      p=%-5d dim=%-4d B=%-14s B/dim=%-14s" % (p, d,
              RR(B).str(digits=9), RR(B / d).str(digits=11)))
        row({"part": "c", "x": x, "p": p, "dim": d, "B": RR(B).str(digits=15),
             "B_over_dim": RR(B / d).str(digits=15)})
    sp = max(vals) - min(vals)
    print("      spread of B/dim over 8 levels: %s  (mean %s)"
          % (RR(sp).str(digits=6), RR(sum(vals) / len(vals)).str(digits=11)))
    row({"part": "c_summary", "x": x, "spread": RR(sp).str(digits=15),
         "mean": RR(sum(vals) / len(vals)).str(digits=15)})

fh.close()
print("\nwrote", OUT)
