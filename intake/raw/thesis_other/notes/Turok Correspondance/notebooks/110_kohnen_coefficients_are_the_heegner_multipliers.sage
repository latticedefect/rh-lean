# 110_kohnen_coefficients_are_the_heegner_multipliers.sage  (2026-09-05)
# Gross-Kohnen-Zagier on the golden surface.  The Kohnen plus-space eigenform g of weight 3/2 at level 4*167 attached to
# f_6 is built in 110f from PARI's own Hecke matrices on the plus space (mfkohneneigenbasis's column is NOT an eigenform
# at this level -- 110d/110e record that; the level-44 control is exact).  c(n) = A(n) + y B(n), y^2 = y + 1, y = phi at
# the place where a_2 = 1/phi.  (a) Hecke eigen-relations T(p^2) for p = 3,5,7,11,13 on all n <= 1000;  (b) the ratios
# c(|D|)/c(20) at the 36 Heegner |D| < 200, exactly in Q(sqrt5), against receipt 109's multipliers;  (c) Kohnen-Zagier:
# sigma(c(|D|))^2 / (sqrt|D| L(f^sigma x chi_D, 1)) constant across D at each real place (109's central values).
import json, os, re
from collections import Counter
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
K.<y> = NumberField(x^2 - x - 1); r5 = 2*y - 1
raw = open(os.path.join(OUT, "110f_gp_raw.txt")).read()
def vec(tag):
    s = raw.split(tag, 1)[1].split("\n", 1)[0].strip().strip("[]"); return [QQ(t) for t in s.split(",")]
A = vec("COEFFS_A"); B = vec("COEFFS_B"); c = [A[i] + y*B[i] for i in range(len(A))]
a = {3: -y, 5: K(-1), 7: y - 3, 11: K(0), 13: -y - 2}
print("(a) Hecke eigen-relations on the Kohnen form (n up to 1000):")
for p in (3, 5, 7, 11, 13):
    fails = [n for n in range(1, 1000//(p*p)) if c[p*p*n] + kronecker(-n, p)*c[n] + (p*c[n//(p*p)] if n % (p*p) == 0 else 0) != a[p]*c[n]]
    print("   T(%d), a_%d = %s : %d checks, %d failures" % (p*p, p, a[p], 1000//(p*p)-1, len(fails)))
print("   plus-space support (n = 0,3 mod 4 only):", all(c[n] == 0 for n in range(1, 1000) if n % 4 in (1, 2)))
print("   first nonzero c(n):", [(int(n), str(c[n])) for n in range(1, 25) if c[n] != 0])
Ds = [15,20,23,35,39,40,43,51,52,55,59,67,68,71,79,83,91,95,103,104,111,119,120,123,131,136,139,143,148,151,155,159,163,164,184,187]
c0 = c[20]; print("\n(b) c(20) =", c0, "; ratios c(|D|)/c(20):")
units = {"1": K(1), "phi": y, "1/phi": 1/y, "phi^2": y^2, "1/phi^2": 1/y^2, "sqrt5": r5, "2": K(2)}
out = []
for d in Ds:
    r = c[d]/c0
    lab = "0" if c[d] == 0 else next(("%s%s" % ("-" if r == -v else "+", k) for k, v in units.items() if r == v or r == -v), "OTHER %s" % r)
    out.append((int(d), lab))
for i in range(0, len(out), 6): print("   ", out[i:i+6])
# (c) Kohnen-Zagier against receipt 109 (and 104) central values
R = RealField(60)
raw9 = open(os.path.join(OUT, "109_gp_raw.txt")).read()
emb = re.split(r"--- embedding \d", raw9)[1:]
LD = [{int(D): R(v.replace(" ", "")) for D, v in re.findall(r"D = (-\d+)\s+h = \d+\s+L\(f x chi_D, 1\) = (-?[0-9.]+(?: E-?\d+)?)", e)} for e in emb]
a2 = [R(x) for x in re.findall(r"a_2 = ([-0-9.E]+)", raw9)]
print("\n(c) Kohnen-Zagier: sigma(c(|D|))^2 / (sqrt|D| L(f^sigma x chi_D, 1)) across the Heegner D")
res = {}
for e in K.embeddings(R):
    yv = e(y); j9 = 0 if abs(a2[0] - (yv - 1)) < 1e-6 else 1
    vals = [(d, e(c[d])^2/(sqrt(R(d))*LD[j9][-d])) for d in Ds if -d in LD[j9] and c[d] != 0 and abs(LD[j9][-d]) > 1e-20]
    m = sum(v for _, v in vals)/len(vals); dev = max(abs(v - m) for _, v in vals)/m
    print("   place y = %.6f (109 embedding %d, a_2 = %.4f): %d D's, constant = %.12f, max rel dev %.2e" % (yv, j9+1, yv-1, len(vals), m, dev))
    res[str(yv.n(10))] = {"constant": str(m), "maxreldev": str(dev), "nD": len(vals)}
json.dump({"c20": str(c0), "ratios": out, "KZ": res, "c_0_to_400": [str(x) for x in c[:400]]}, open(os.path.join(OUT, "110_kohnen_coefficients_are_the_heegner_multipliers.json"), "w"), indent=1, default=int)

# ---- (d) every fundamental Heegner discriminant with |D| <= 1000, from the coefficients alone (GKZ): the multiplier set
print("\n(d) all fundamental Heegner D with |D| <= 1000 ((D/167) = 1, D < -4): c(|D|) classified")

Dall = [D for D in range(-5, -1001, -1) if is_fundamental_discriminant(D) and kronecker(D, 167) == 1]
cls = Counter(); others = []; torsion = []; rungs = Counter()
u = y
def unit_power(r):
    for k in range(-12, 13):
        if r == u^k or r == -u^k: return k
    return None
for D in Dall:
    d = -D; v = c[d]
    if v == 0: torsion.append(D); continue
    k = unit_power(v)
    if k is not None: cls["unit"] += 1; rungs[k] += 1; continue
    k5 = unit_power(v / r5)
    if k5 is not None: cls["sqrt5 x unit"] += 1; continue
    k2 = unit_power(v / 2)
    if k2 is not None: cls["2 x unit"] += 1; continue
    others.append((D, str(v), int(v.norm())))
print("   Heegner D count:", len(Dall), "; torsion (c = 0):", len(torsion), "; classes:", dict(cls))
print("   rung distribution of the unit cases (k with c = +-phi^k):", dict(sorted(rungs.items())))
print("   others (not unit, sqrt5*unit, 2*unit):", others)
print("   norms of all nonzero c(|D|):", sorted(Counter(int(c[-D].norm()) for D in Dall if c[-D] != 0).items()))
json.dump({"Heegner_D_le_1000": Dall, "torsion": torsion, "classes": dict(cls), "rungs": {int(k): int(v) for k, v in rungs.items()}, "others": others}, open(os.path.join(OUT, "110d_all_heegner_to_1000.json"), "w"), indent=1, default=int)

# ---- (e) the census to |D| <= 5000 from 110g (coefficients to n = 5000): torsion count, unit rungs, norm distribution
print("\n(e) census on every fundamental Heegner D with |D| <= 5000 (coefficients from 110g)")
raw5 = open(os.path.join(OUT, "110g_gp_raw.txt")).read()
def vec5(tag):
    s = raw5.split(tag, 1)[1].split("\n", 1)[0].strip().strip("[]"); return [QQ(t) for t in s.split(",")]
A5 = vec5("COEFFS_A"); B5 = vec5("COEFFS_B"); c5 = [A5[i] + y*B5[i] for i in range(len(A5))]
D5 = [D for D in range(-5, -5001, -1) if ZZ(D).is_fundamental_discriminant() and kronecker(D, 167) == 1]
def upow(r):
    for k in range(-20, 21):
        if r == y^k or r == -y^k: return k
tors5 = [D for D in D5 if c5[-D] == 0]
norms5 = Counter(int(c5[-D].norm()) for D in D5 if c5[-D] != 0)
rungs5 = Counter(upow(c5[-D]) for D in D5 if c5[-D] != 0 and upow(c5[-D]) is not None)
print("   Heegner D:", len(D5), "; torsion:", len(tors5), "(%.1f%%)" % (100.0*len(tors5)/len(D5)))
print("   unit cases:", sum(rungs5.values()), "; rungs:", dict(sorted(rungs5.items())))
print("   norm distribution:", sorted(norms5.items(), key=lambda t: (abs(t[0]), t[0])))
print("   prime support of the norms:", sorted(set(p for n_ in norms5 for p in ZZ(abs(n_)).prime_factors())))
print("   largest |norm|:", max(abs(n_) for n_ in norms5), "; c(4323) =", c5[4323])
print("   consistency with (d) at |D| <= 1000:", all(c5[n] == c[n] for n in range(min(len(c), 1001))))
json.dump({"count": len(D5), "torsion": [int(D) for D in tors5], "rungs": {str(k): int(v) for k, v in rungs5.items()},
           "norms": {str(k): int(v) for k, v in norms5.items()}}, open(os.path.join(OUT, "110g_census_to_5000.json"), "w"), indent=1)
