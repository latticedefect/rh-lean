# ga_orbits5003.sage -- part (c3) at p = 5003: Hecke orbits (exact factorisation of charpoly(T_2) over Q from the integer
# Brandt matrix), their W signs and eta masses (float projectors), quadratic factors and whether Q(sqrt5) occurs.
import json, time
import numpy as np
t0 = time.time()
lev = np.load("../exp_hecke_generator/level_5003.npz"); dh = np.load("ga_dh_5003.npz")
H = int(lev["H"]); u = lev["u"]
B2 = matrix(ZZ, [[int(round(v)) for v in row] for row in lev["B2"]])
assert np.max(np.abs(np.array(B2.numpy(dtype=float)) - lev["B2"])) == 0
cp = B2.charpoly(); fac = cp.factor()
print("charpoly(T2) factored in %.1fs; squarefree: %s; degrees: %s" % (time.time() - t0, all(e == 1 for g, e in fac), sorted([g.degree() for g, e in fac])), flush=True)
wf = dh["wf"]; eps = dh["epsf"]; lam2 = dh["lam2"]
out = []
used = np.zeros(len(lam2), bool)
for g, e in fac:
    rts = [complex(r) for r in g.change_ring(CDF).roots(multiplicities=False)] if g.degree() > 1 else [float(-g[0])]
    idx = []
    for r in rts:
        j = int(np.argmin(np.abs(lam2 - r.real) + 1e9 * used)); used[j] = True; idx.append(j)
    sg = sorted(set(np.sign(eps[idx]).astype(int).tolist()))
    disc = g.discriminant()
    K = NumberField(g, 'a') if g.degree() > 1 else None
    quad = [str(L[0].polynomial()) for L in K.subfields(2)] if (K is not None and g.degree() <= 12) else ("skipped (deg>12)" if K is not None else [])
    has_sqrt5 = None
    if K is not None and g.degree() <= 12:
        has_sqrt5 = any(NumberField(L[0].polynomial(), 'b').discriminant().squarefree_part() == 5 for L in K.subfields(2))
    rec = dict(deg=int(g.degree()), poly=str(g) if g.degree() <= 6 else "deg %d" % g.degree(), W=sg, mass_eta=float(wf[idx].sum()),
               min_w=float(wf[idx].min()), quad_subfields=quad, has_sqrt5=has_sqrt5,
               disc_sqfree=int(disc.squarefree_part()) if g.degree() == 2 else None)
    out.append(rec)
    print(rec, flush=True)
mW = {1: sum(r["mass_eta"] for r in out if r["W"] == [1]), -1: sum(r["mass_eta"] for r in out if r["W"] == [-1])}
print("eta mass by W:", mW)
print("orbits carrying the W=-1 half:", sorted([(r["deg"], round(r["mass_eta"], 6)) for r in out if r["W"] == [-1]], key=lambda t: -t[1])[:10])
print("orbits with sqrt5:", [(r["deg"], r["W"], r["mass_eta"]) for r in out if r["has_sqrt5"]])
small = np.where(wf < 1e-10)[0]
print("forms with w_f < 1e-10:", [(int(j), float(wf[j]), float(np.sign(eps[j])), float(lam2[j])) for j in small])
json.dump(dict(orbits=out, mass_by_W={str(k): v for k, v in mW.items()}, small=[int(j) for j in small], seconds=time.time() - t0),
          open("ga_orbits5003.json", "w"), indent=1, default=str)
