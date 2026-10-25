#!/usr/bin/env sage
# 053b: selectivity control for the ch8 cross-level alpha identity.
# The identity reads sigma_2(p) + sigma_2(q) = 137 - L8 + N+ = 103 with
# sigma_2(p) = Tr(B_2(p)^2). QUESTION (registered): over all prime level
# pairs in [50, 400], which pairs sum to 103? Unique-(167,197) => the
# identity is selective; many pairs => vocabulary-density bin.
import json, os
vals = {}
for p in prime_range(50, 401):
    try:
        T2 = BrandtModule(p).hecke_matrix(2)
        vals[int(p)] = int((T2*T2).trace())
    except Exception as e:
        print("skip %d: %s" % (p, e))
print("sigma_2 ledger over %d prime levels in [50, 400]:" % len(vals))
print("   range: min %d  max %d" % (min(vals.values()), max(vals.values())))
print("   sigma_2(167) = %d, sigma_2(197) = %d" % (vals[167], vals[197]))
hits = []
ps = sorted(vals)
for i, p in enumerate(ps):
    for q in ps[i+1:]:
        if vals[p] + vals[q] == 103:
            hits.append((p, q))
print("\npairs with sigma_2(p) + sigma_2(q) = 103:")
for (p, q) in hits:
    tag = "  <-- THE FRAMEWORK PAIR" if (p, q) == (167, 197) else ""
    print("   (%d, %d): %d + %d%s" % (p, q, vals[p], vals[q], tag))
print("\ntotal: %d pairs in range; framework pair %s" %
      (len(hits), "IS in the list" if (167, 197) in hits else "MISSING (BUG)"))
json.dump({"vals": vals, "hits": [list(h) for h in hits]},
          open(os.path.join("_out", "053b_identity_selectivity.json"), "w"))
