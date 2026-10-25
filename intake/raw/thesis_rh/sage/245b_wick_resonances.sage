"""
245b_wick_resonances.sage (2026-08-31) — corrects 245's .real flattening.
The COMPLEX Wick-rotated resonances across the four forces q=2,3,5,7 at
level 167: u=(lambda +/- sqrt(lambda^2-4q))/(2q) = e^{+-i theta}/sqrt(q).
Two primes: p (level) sets count=genus; q sets circle radius 1/sqrt(q).
"""
import numpy as np, cmath, json
phi=(1+np.sqrt(5))/2; p=167; res={"p":p,"forces":[]}
for q in [2,3,5,7]:
    B=BrandtModule(p).hecke_matrix(q)
    ev=sorted(np.linalg.eigvals(np.array(matrix(RDF,B).numpy(),dtype=float)).real)
    cusp=[l for l in ev if abs(l-(q+1))>1e-6]
    us=[(l+cmath.sqrt(l*l-4*q))/(2*q) for l in cusp]
    allc=all((l*l-4*q)<1e-9 for l in cusp)
    dev=max(abs(abs(u)-1/np.sqrt(q)) for u in us)
    res["forces"].append({"q":q,"photon":q+1,"n_cusp":len(cusp),
        "all_complex_wick":bool(allc),"radius":1/np.sqrt(q),"max_dev":float(dev)})
    print("q=%d photon=%d #cusp=%d allWick=%s |u|=1/sqrt%d dev=%.2e"%(q,q+1,len(cusp),allc,q,dev))
json.dump(res,open("sage/_out/245b_wick_resonances.json","w"),indent=1)
print("245b DONE")
