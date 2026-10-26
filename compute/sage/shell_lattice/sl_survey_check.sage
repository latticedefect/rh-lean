# sl_survey_check.sage : the closed forms c11 = 4cos(pi b/27), c14 = 8cos(2 pi b/27), c41 = -4cos(2 pi b/27) (units sqrt(p/108)),
# b^2 = -p mod 27, b = (p-1)/2 mod 2, tested exactly on every surveyed prime (none of them used to find the forms except the 13 levels)
import json
Kc = CyclotomicField(54); z = Kc.gen()
def elt(s): return Kc(sage_eval(s, locals={"zeta54": z}))
rows = [json.loads(l) for f in ["survey_a.jsonl", "survey_b.jsonl"] for l in open(f) if l.strip()]
n = 0; bad = []; chk = 0; bym = {}
for r in rows:
    p = r["p"]; chk += all(r["checks"].values())
    b = [b for b in range(54) if (b * b + p) % 27 == 0 and b % 2 == ((p - 1) // 2) % 2][0]
    ok = elt(r["e11"]) == 2 * (z ** b + z ** -b) and elt(r["e14"]) == 4 * (z ** (2 * b) + z ** (-2 * b)) and elt(r["e41"]) == -2 * (z ** (2 * b) + z ** (-2 * b))
    n += 1
    if not ok: bad.append(p)
    bym.setdefault(p % 108, set()).add((round(r["c11"], 9), round(r["c14"], 9), round(r["c41"], 9)))
print("primes surveyed: %d (%d..%d); lattice checks (theta split, K-part = 6 theta_eta, j integral) all true at %d" % (n, min(r["p"] for r in rows), max(r["p"] for r in rows), chk))
print("closed forms hold exactly at %d / %d; failures: %s" % (n - len(bad), n, bad))
print("residues p mod 108 seen: %d; each gives a single (c11, c14, c41): %s" % (len(bym), all(len(v) == 1 for v in bym.values())))
json.dump(dict(n=int(n), failures=[int(x) for x in bad], residues=int(len(bym)), single_valued=all(len(v) == 1 for v in bym.values())), open("survey_check.json", "w"))
