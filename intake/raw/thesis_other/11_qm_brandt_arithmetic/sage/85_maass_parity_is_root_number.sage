"""
85 -- Hartnoll-Yang's parity is the root number: checked on LMFDB level-1 Maass forms.

Their odd waveforms (Dirichlet on x = 0) have xi(s) = -xi(1-s) (their eq. 18). Here the
sign is read off the coefficients rather than assumed: for each form, the completed
  Lambda(s) = Gamma_R(s + d + ir) Gamma_R(s + d - ir) L(s),  d = parity in {0, 1},
is tested against Lambda(s) = eps Lambda(1 - s) for all four (d, eps) with Dokchitser's
functional-equation residual; the consistent pair is the one with residual at the
precision floor. Data: LMFDB rigorous Maass forms 1.1 (odd, r = 9.53369526135355755434423523592877032382125639510725198237579046413534899129834778176925550997525395)
and 1.3 (even, r = 13.77975135189073894424367328151771259715513256879348706925238822161445033353997009415783160955), 1000 coefficients each, saved in _out/85_lmfdb_*.

2026-09-04.
"""
import re, json, os
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))
def load(f):
    s = open(f).read()
    return [RealField(250)(v) for v in re.findall(r'(-?\d+\.\d+) \+- ', s)]
forms = [("1.1", "odd",  RealField(250)("9.53369526135355755434423523592877032382125639510725198237579046413534899129834778176925550997525395"), 1, load("_out/85_lmfdb_maass_1.1_coefficients.txt")),
         ("1.3", "even", RealField(250)("13.77975135189073894424367328151771259715513256879348706925238822161445033353997009415783160955"), 0, load("_out/85_lmfdb_maass_1.3_coefficients.txt"))]
PREC = 40
CC = ComplexField(PREC*4)
for label, par, r, d_true, an in forms:
    P("=== LMFDB Maass form %s (%s), r = %s, %d coefficients, %d digits ===" % (label, par, r.str(digits=15), len(an), PREC))
    table = {}
    for d in (0, 1):
        for eps in (1, -1):
            L = Dokchitser(conductor=1, gammaV=[CC(d, r), CC(d, -r)], weight=1, eps=eps, prec=PREC)
            L.init_coeffs([RealField(PREC*4)(a) for a in an])
            fe = abs(L.check_functional_equation())
            table[(d, eps)] = fe
            P("   parity d=%d  eps=%+d :  FE residual = %.3e" % (d, eps, fe))
    best = min(table, key=table.get)
    ratio = sorted(table.values())[1] / table[best]
    P("   consistent pair: d=%d, eps=%+d ; next-best residual is %.1e times larger" % (best[0], best[1], ratio))
    P("   expected from parity: d=%d, eps=%+d  ->  %s" % (d_true, (-1)**d_true, "AGREES" if best == (d_true, (-1)**d_true) else "DISAGREES"))
    Lok = Dokchitser(conductor=1, gammaV=[CC(best[0], r), CC(best[0], -r)], weight=1, eps=best[1], prec=PREC)
    Lok.init_coeffs([RealField(PREC*4)(a) for a in an])
    v = Lok(0.5)
    P("   L(1/2) with the consistent data = %s" % v)
    res[label] = dict(parity=par, r=str(r), residuals={"%d,%+d" % (int(k[0]), int(k[1])): float(v_) for k, v_ in table.items()},
                      best=[int(best[0]), int(best[1])], agrees=bool(best == (d_true, (-1)**d_true)), L_half=str(v))
    P()
P("parity = root number on both forms: %s" % all(v["agrees"] for v in res.values()))
open("_out/85_maass_parity_is_root_number.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("_out/85_maass_parity_is_root_number.json", "w"), indent=2)
print("wrote _out/85_maass_parity_is_root_number.{txt,json}")
