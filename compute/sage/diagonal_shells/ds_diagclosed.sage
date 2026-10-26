# ds_diagclosed.sage : closed form of the nonzero diagonal: c_jj = lambda_j * sigma_a(c_11) with lambda_j rational, a in (Z/54)^x / {+-1}; same (lambda, a) at all 19 levels?
import json
Kc = CyclotomicField(54); z = Kc.gen()
LEVELS = [167, 1013, 5003, 20021, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1889]
D = [1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97]
units = [a for a in range(1, 27) if gcd(a, 54) == 1]
res = {}
for p in LEVELS:
    J = json.load(open("sl_%d.json" % p)); T = {(r["j"], r["m"]): Kc(sage_eval(r["exact"], locals={"zeta54": z})) for r in J["coef_over_sqrt_p108"]}
    c11 = T[(1, 1)]
    for j in D:
        sols = []
        for a in units:
            s = Kc.hom([z ** a])(c11); lam = T[(j, j)] / s
            if lam in QQ: sols.append((int(a), str(lam)))
        res.setdefault(j, []).append(tuple(sols))
out = {}
for j in D:
    same = len(set(res[j])) == 1
    out[j] = dict(solutions=res[j][0], same_at_all_levels=same)
    print("j=%3d  factor j = %-10s  c_jj = lambda * sigma_a(c11): %s   same at all 19 levels: %s" % (j, factor(j), res[j][0], same))
json.dump({str(k): v for k, v in out.items()}, open("diagclosed.json", "w"))
