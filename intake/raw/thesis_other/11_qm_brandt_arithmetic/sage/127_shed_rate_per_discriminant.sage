# 127_shed_rate_per_discriminant.sage  (2026-09-05)
# Swing B: for each class-number-one CM discriminant D, over the 76 primes: how often the CM cell is PRESENT on B_2(p) (j_D mod p
# supersingular), how often it is SHED by the exact-map surgery (receipt 123c), and the rate shed/present.  Also the same by the
# splitting of 2 in the order (degree-2 endomorphism <-> self-loop in the 2-isogeny graph), and by j = 0 / 1728 (extra automorphisms).
import json, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
rows = [json.loads(l)["row"] for l in open(os.path.join(OUT, "123c_cm_identification_of_exact_shed.jsonl"))]
latest = {}
for r in rows: latest[r["p"]] = r    # last row per prime = current shed set
present = Counter(); shed = Counter()
for p, r in latest.items():
    for D in r["cm_present"]: present[int(D)] += 1
    for D in r["shed_D"]: shed[int(D)] += 1
def two_split(D):
    K = QuadraticField(D if D % 4 == 1 else D); f = 1
    Dk = K.discriminant(); f = ZZ(sqrt(D // Dk)) if D != Dk else 1
    return {1: "split", -1: "inert", 0: "ramified"}[kronecker(Dk, 2)], int(f)
print("%6s %8s %5s %7s %10s %5s" % ("D", "present", "shed", "rate", "2 in K_D", "cond"))
tab = {}
for D in sorted(present, reverse=True):
    sp, f = two_split(D); rate = shed[D]/present[D] if present[D] else float('nan')
    tab[D] = dict(present=present[D], shed=shed[D], rate=rate, two=sp, conductor=f)
    print("%6d %8d %5d %7.3f %10s %5d %s" % (D, present[D], shed[D], rate, sp, f, "<- force ring" if D in (-3, -4, -7) else ""))
force = sum(shed[D] for D in (-3, -4, -7)); tot = sum(shed.values())
print("\nforce-ring cells (-3,-4,-7) shed: %d of %d = %.3f ; their presence share: %.3f" % (force, tot, force/tot, sum(present[D] for D in (-3, -4, -7))/sum(present.values())))
by2 = {}
for D in present:
    sp, f = two_split(D); by2.setdefault(sp, [0, 0]); by2[sp][0] += present[D]; by2[sp][1] += shed[D]
print("by the splitting of 2 in K_D: " + " ; ".join("%s: shed %d / present %d = %.3f" % (k, v[1], v[0], v[1]/v[0]) for k, v in by2.items()))
json.dump(dict(table={str(D): v for D, v in tab.items()}, force_share=force/tot, by2=by2), open(os.path.join(OUT, "127_shed_rate_per_discriminant.json"), "w"), indent=1, default=int)
