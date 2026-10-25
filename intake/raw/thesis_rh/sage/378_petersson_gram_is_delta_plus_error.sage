"""
Is the Petersson Gram delta + small error at 167? 2026-09-21.
Gram(m,n) = Tr(T_m T_n) / massTerm,  massTerm = (p-1)/12.
September21PeterssonIsEichler proves Gram = Tr(T_m T_n) for unit weights on a
joint eigenbasis; BrandtEichlerTrace gives Tr = sum_d d(mass + class).
This measures how close the normalized Gram is to the identity.
"""
import json
p = 167
B = BrandtModule(p)
mass = (p - 1) / 12
idx = [2,3,5,7,11,13]
T = {m: B.hecke_matrix(m) for m in idx}
rows = []
print("mass (p-1)/12 =", mass, "= %.6f" % float(mass))
print()
print("normalized Gram  Tr(T_m T_n)/mass   (delta would be 1 on diag, 0 off)")
hdr = "     " + "".join("%10d" % n for n in idx)
print(hdr)
for m in idx:
    line = "%4d " % m
    for n in idx:
        g = (T[m]*T[n]).trace() / mass
        line += "%10.4f" % float(g)
        rows.append(dict(m=int(m), n=int(n), gram=float(g)))
    print(line)
offmax = max(abs(r["gram"]) for r in rows if r["m"] != r["n"])
digmin = min(r["gram"] for r in rows if r["m"] == r["n"])
digmax = max(r["gram"] for r in rows if r["m"] == r["n"])
print()
print("diagonal range  [%.4f, %.4f]   (m*(p-1)/12 normalized => expect ~ m)" % (digmin, digmax))
print("max |off-diagonal| = %.4f" % offmax)
print("diag/offdiag ratio at best = %.4f" % (digmin/offmax if offmax else float('inf')))
json.dump(dict(p=int(p), mass=float(mass), rows=rows,
               off_max=float(offmax), diag_min=float(digmin)),
          open("sage/_out/378_petersson_gram_is_delta_plus_error.json","w"), indent=1)
print("WROTE sage/_out/378_petersson_gram_is_delta_plus_error.json")
