# ds_swapratio.sage : the swap ratio rho(j,m) = c_{m,j}/c_{j,m} (both nonzero) on j, m <= 100: is it rational and level-independent? (post-hoc, after P5)
import json
Kc = CyclotomicField(54); z = Kc.gen()
LEVELS = [167, 1013, 5003, 20021, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1889]
def table(p):
    J = json.load(open("sl_%d.json" % p)); return {(r["j"], r["m"]): Kc(sage_eval(r["exact"], locals={"zeta54": z})) for r in J["coef_over_sqrt_p108"]}
R = {}
for p in LEVELS:
    T = table(p)
    for (j, m), v in T.items():
        if j < m and (m, j) in T:
            R.setdefault((j, m), set()).add(T[(m, j)] / v)
rational = {k: list(v)[0] for k, v in R.items() if len(v) == 1 and list(v)[0] in QQ}
nonrat = {k: v for k, v in R.items() if not (len(v) == 1 and list(v)[0] in QQ)}
print("pairs j < m with both c_jm, c_mj nonzero:", len(R), "; ratio rational and the same at all 19 levels:", len(rational), "; otherwise:", len(nonrat))
print("rho(1, m) = c_{m,1}/c_{1,m}:", sorted([(k[1], str(v)) for k, v in rational.items() if k[0] == 1]))
print("rho values that occur:", sorted(set(str(v) for v in rational.values())))
print("examples not rational/level-independent:", list(nonrat.items())[:6])
# for m coprime to 6: rho(1, m) against (-2)^{#split primes dividing m to an odd power}-type guesses
def guess(m):
    g = 1
    for l, e in factor(m):
        if l % 3 == 1: g *= {1: -2, 2: 1}.get(e, None) if e <= 2 else 0
    return g
print("coprime to 6, rho(1,m) vs guess:", [(m, str(rational.get((1, m))), guess(m)) for m in range(2, 101) if gcd(m, 6) == 1 and (1, m) in rational])
json.dump({"%d,%d" % k: str(v) for k, v in rational.items()}, open("swapratio.json", "w"))
