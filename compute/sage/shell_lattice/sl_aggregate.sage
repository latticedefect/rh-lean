# sl_aggregate.sage : exact checks across the 13 levels (sl_<p>.json) -- closed forms, support, classes, p mod 108 law
import json
LEV = [167, 1013, 5003, 10007, 20021, 29033, 29123, 29147, 29201, 29231, 29303, 50021, 100019]
Kc = CyclotomicField(54); z = Kc.gen()
def elt(s): return Kc(sage_eval(s, locals={"zeta54": z}))
def bsol(p):
    bs = [b for b in range(54) if (b * b + p) % 27 == 0 and b % 2 == ((p - 1) // 2) % 2]
    return bs
vals = {}
for f in [BinaryQF([1, 0, 27]), BinaryQF([4, 2, 7]), BinaryQF([4, -2, 7])]:
    for n in range(0, 200): 
        if f.solve_integer(n) is not None or n == 0: vals.setdefault(str(f), set()).add(n)
allv = set().union(*vals.values())
print("values <= 60 of disc -108 forms:", sorted(v for v in allv if v <= 60))
print("3 represented by a disc -108 form:", 3 in allv, "; 5 | n to odd power occurs:", any(valuation(n, 5) % 2 == 1 for n in allv if n > 0))
res = []
for p in LEV:
    J = json.load(open("sl_%d.json" % p))
    T = {(r["j"], r["m"]): r["exact"] for r in J["coef_over_sqrt_p108"]}
    bs = bsol(p); b = bs[0]
    c11, c14, c41 = elt(T[(1, 1)]), elt(T.get((1, 4), "0")), elt(T.get((4, 1), "0"))
    cf11 = z ** b + z ** (-b); cf11 = 2 * cf11            # 4 cos(pi b/27)
    cf14 = 4 * (z ** (2 * b) + z ** (-2 * b))               # 8 cos(2 pi b/27)
    ok = (c11 == cf11, c14 == cf14, c41 == -cf14 / 2)
    sup = sorted(T); js = sorted(set(j for j, m in sup)); ms = sorted(set(m for j, m in sup))
    jm_max = J["coef_over_sqrt_p108"][-1]["j"]
    zero_mode = all(elt(v) == 0 for v in J["zero_mode"].values())
    # forms of the two planes per pair
    cls = []
    for P in J["pairs"]:
        Gp = matrix(QQ, [[QQ(x) for x in r] for r in P["Gplus"]]); Gm = matrix(QQ, [[QQ(x) for x in r] for r in P["Gminus"]]) * 108 / p
        Gd = 27 * Gp.inverse()
        f = lambda G: BinaryQF([G[0, 0], 2 * G[0, 1], G[1, 1]]).reduced_form()
        cls.append((P["ia"], P["ib"], str(f(Gp)), str(f(Gm)), str(f(Gd))))
    row = dict(p=p, p27=p % 27, p4=p % 4, p108=p % 108, b=bs, closed_forms_c11_c14_c41=ok, js=[j for j in js if j <= 40], ms=[m for m in ms if m <= 40],
               j_in_values=all(j in allv for j in js if j < 200), m_in_values=all(m in allv for m in ms if m < 200), no_3=all(j != 3 and m != 3 for j, m in sup),
               zero_modes_vanish=zero_mode, checks=J["checks"], classes=cls)
    res.append(row)
    print(p, "mod27", p % 27, "mod4", p % 4, "b", bs, "closed forms (c11, c14, c41):", ok, "zero modes 0:", zero_mode, "j,m values of disc -108 forms:",
          row["j_in_values"], row["m_in_values"], "no 3:", row["no_3"])
print("pair (ia,ib): K-plane form | J-plane form (units p/108) | dual K-plane form, at 5003:")
for c in res[2]["classes"]: print("   ", c)
# same p mod 108 => identical tables?  (no two levels share p mod 108 here; compare sign rule instead)
json.dump(res, open("aggregate.json", "w"), indent=1, default=str)
