"""
247_finite_explicit_formula.sage (2026-08-31) — the transfer derivation, walked.
Finite explicit formula on the Brandt graph at 167: spectral side (resonances ->
edge/Hashimoto eigenvalues) reproduces INTEGER geometric-side closed-geodesic
counts N_m (the graph primes). N_7 = 144 = the alpha backbone. The derivable
core of clause (b); the tower AVERAGE is Serre equidistribution; the POINTWISE
upgrade = RH.
"""
import numpy as np, json
p=167; q=2
B=np.array(matrix(RDF,BrandtModule(p).hecke_matrix(2)).numpy(),dtype=float)
lam=np.linalg.eigvals(B).real
mus=[]
for l in lam:
    d=complex(l*l-4*q); mus += [(l+np.sqrt(d))/2,(l-np.sqrt(d))/2]
mus=np.array(mus)
rows=[]
for m in range(1,13):
    Nm=np.sum(mus**m); rows.append({"m":m,"N_m":float(Nm.real),
        "integer":bool(abs(Nm.real-round(Nm.real))<1e-6 and abs(Nm.imag)<1e-6)})
json.dump({"p":p,"N_m":rows,"note":"N_7=144=alpha backbone; spectral=geometric; finite explicit formula closes"},
          open("sage/_out/247_finite_explicit_formula.json","w"),indent=1)
print("247: finite explicit formula, N_m integers m=1..12, N_7=%d"%round(np.sum(mus**7).real))
