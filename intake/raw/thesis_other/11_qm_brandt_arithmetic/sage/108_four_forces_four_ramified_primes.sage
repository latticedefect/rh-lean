# 108_four_forces_four_ramified_primes.sage  (2026-09-05)
# The four force frequencies q = 2, 3, 5, 7 against the four rings the seam distinguishes at 167: the time cell's Z[i]
# (D = -4), the space cell's Z[omega] (D = -3), the third shed cell's Z[(1+sqrt-7)/2] (D = -7), and the golden field
# Q(sqrt5) (D = 5).  (a) ramified primes of the four rings; (b) self-loop counts B_q[v,v] of the CM cells at q = 2, 3, 5, 7
# (a ramified prime gives ONE loop, a split prime TWO, an inert prime none -- the ideals of norm q); (c) the golden
# newform's a_q at q = 2, 3, 5, 7: trace, norm, whether rational; (d) the alpha digit-row sectors of receipt 98.  Data.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
rings = {"time cell (D=-4)": -4, "space cell (D=-3)": -3, "D=-7 cell": -7, "golden field (D=5)": 5, "D=-8 cell (kept)": -8}
print("(a) ramified primes:", {k: [int(p) for p in ZZ(D).prime_factors()] for k, D in rings.items()})
rec["ramified"] = {k: [int(p) for p in ZZ(D).prime_factors()] for k, D in rings.items()}
Bm = BrandtModule(167)
cells = {0: "D=-4 (time)", 11: "D=-3 (space)", 12: "D=-7", 14: "D=-8"}       # receipt 86
Bq = {q: Bm.hecke_matrix(q) for q in (2, 3, 5, 7, 11, 13)}
print("(b) self-loops B_q[v,v] at the CM cells (Eichler-weighted Brandt entries):")
print("      cell        | q=2  q=3  q=5  q=7  q=11 q=13 | ramified | split among 2,3,5,7")
for v, lab in cells.items():
    D = int(lab.split()[0].split("=")[1])
    K = QuadraticField(D)
    split = [q for q in (2,3,5,7) if K.ideal(q).is_prime() is False and q not in ZZ(D).prime_factors()]
    inert = [q for q in (2,3,5,7) if K.ideal(q).is_prime()]
    row = [int(Bq[q][v,v]) for q in (2,3,5,7,11,13)]
    print("  %2d %-13s | %s | %s | split %s inert %s" % (v, lab, "  ".join("%3d" % x for x in row), ZZ(D).prime_factors(), split, inert))
    rec["loops_%d" % v] = {"D": D, "loops": row, "ramified": [int(p) for p in ZZ(D).prime_factors()], "split": split, "inert": inert}
# expectation: loops(q) = number of ideals of norm q up to sign in the maximal order, weighted by 2/|O^x| ... report the raw count of elements
print("    (raw count of elements of norm q in the maximal order, divided by |O^x|/2 -- the Brandt convention):")
for v, lab in cells.items():
    D = int(lab.split()[0].split("=")[1]); K = QuadraticField(D); O = K.maximal_order(); u = len(K.units()) if False else None
    cnt = []
    for q in (2,3,5,7):
        n = sum(1 for I in K.ideals_of_bdd_norm(q)[q] if I.is_principal()) if q in K.ideals_of_bdd_norm(q) else 0
        cnt.append(n)
    print("     cell %2d %-12s principal ideals of norm 2,3,5,7: %s" % (v, lab, cnt))
# (c) golden a_q
N = Newforms(Gamma0(167), 2, names='a'); f = [g for g in N if g.hecke_eigenvalue_field().degree() == 2][0]
K5 = f.hecke_eigenvalue_field()
print("(c) golden newform a_q at q = 2,3,5,7,11,13:")
for q in (2,3,5,7,11,13):
    a = f[q]; print("     q=%2d  a_q = %-10s trace %3d  norm %3d  rational: %s" % (q, a, a.trace(), a.norm(), a in QQ))
    rec["a_%d" % q] = {"a": str(a), "trace": int(a.trace()), "norm": int(a.norm()), "rational": bool(a in QQ)}
print("(d) alpha digit rows by corner (receipt 98): time corner {g(1), g(-1), Re g(i), Im g(i)} = gauge scalar + photon triple;")
print("    space corner {mod3_1, mod3_2} = colour pair; centre {g'(1), g'(-1)} = the (3,4,5) pair.")
print("(e) Weyl-Ricci at q = 2,3,5,7 (Ch6 6.2.2b): Weyl = q^2-3q+1 =", [q*q-3*q+1 for q in (2,3,5,7)], "; Ricci = Norm(a_q) =", [int(f[q].norm()) for q in (2,3,5,7)])
with open(os.path.join(OUT, "108_four_forces_four_ramified_primes.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
