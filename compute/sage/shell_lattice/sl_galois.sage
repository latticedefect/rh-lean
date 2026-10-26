# sl_galois.sage : is the table at level p' the image of the table at 5003 under one automorphism sigma_a of Q(zeta54), up to the sign (-1)^{[j,m both odd]}?
import json
Kc = CyclotomicField(54); z = Kc.gen()
def elt(s): return Kc(sage_eval(s, locals={"zeta54": z}))
def table(p):
    J = json.load(open("sl_%d.json" % p)); return {(r["j"], r["m"]): elt(r["exact"]) for r in J["coef_over_sqrt_p108"] if r["j"] <= 28 and r["m"] <= 28}
T0 = table(5003)
units = [a for a in range(1, 54) if gcd(a, 54) == 1]
res = {}
for p in [167, 1013, 10007, 20021, 29033, 29123, 29147, 29201, 29231, 29303, 50021, 100019]:
    T = table(p); found = []
    for a in units:
        sig = Kc.hom([z ** a])
        for eps in (1, -1):
            if all(T.get(k, Kc(0)) == (eps if (k[0] % 2 == 1 and k[1] % 2 == 1) else 1) * sig(T0.get(k, Kc(0))) for k in set(T) | set(T0)):
                found.append((a, eps))
    res[p] = found
    print(p, "p mod 108 =", p % 108, " (a, eps) with T_p = eps^{[j,m odd]} sigma_a(T_5003):", found)
json.dump({str(k): [[int(a), int(e)] for a, e in v] for k, v in res.items()}, open("galois.json", "w"))
