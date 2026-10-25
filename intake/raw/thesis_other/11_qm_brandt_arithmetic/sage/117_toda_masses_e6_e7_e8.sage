# 117_toda_masses_e6_e7_e8.sage  (2026-09-05)
# Affine Toda mass spectra for the simply-laced E_n (Braden-Corrigan-Dorey-Sasaki 1990): masses are proportional to the
# Perron-Frobenius eigenvector of the Cartan matrix, PF eigenvalue 2 - 2 cos(pi/h), h = Coxeter number.  Zamolodchikov's
# integrable perturbations: M(3,4)+phi_{1,2} -> E_8, M(4,5)+phi_{1,2} -> E_7, M(5,6)_{D_4}(three-state Potts)+phi_{1,2} -> E_6.
# Recorded: h(E_6) = 12, exponents; E_8 m_2/m_1 = phi; E_6 mass ratios and their field; E_8 > E_6 x A_2 branching 248 = 78+8+2*81.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
for name in ["E6", "E7", "E8"]:
    R = RootSystem(name); C = matrix(QQ, R.cartan_matrix())
    h = R.cartan_type().coxeter_number(); ex = R.cartan_type().dynkin_diagram().cartan_matrix().nrows()
    ev = sorted(C.change_ring(RDF).eigenvalues())
    lam = 2 - 2*cos(pi/h)
    M = C.change_ring(RDF) - float(lam)*identity_matrix(RDF, C.nrows())
    v = M.right_kernel().basis()[0] if M.right_kernel().dimension() else None
    # robust PF vector: power iteration on (2*h*I - C) ... use numpy eig
    import numpy as np
    w, V = np.linalg.eig(np.array(C, dtype=float))
    i = int(np.argmin(w)); pf = np.abs(V[:, i]); pf = pf/pf.min()
    masses = sorted(pf)
    rec[name] = {"h": int(h), "pf_eigenvalue": float(lam), "min_eig_numeric": float(w[i]), "masses_over_m1": [float(x) for x in masses]}
    print(name, "h =", h, "| PF eigenvalue 2-2cos(pi/h) =", float(lam), "(numeric", float(w[i]), ") | masses/m_1 sorted:", [round(float(x), 6) for x in masses])
phi = (1+sqrt(5))/2
print("E8: m_2/m_1 =", rec["E8"]["masses_over_m1"][1], "vs phi =", float(phi), "; 2cos(pi/5) =", float(2*cos(pi/5)))
print("E6: m_3/m_1 =", rec["E6"]["masses_over_m1"][2], "vs 2cos(pi/12) =", float(2*cos(pi/12)), "; sqrt(2)*2cos(pi/12)?", float(sqrt(2)*2*cos(pi/12)), "; m_5/m_1 =", rec["E6"]["masses_over_m1"][4], "; m_6/m_1 =", rec["E6"]["masses_over_m1"][5])
print("Coxeter numbers E6, E7, E8 =", [rec[n]["h"] for n in ["E6", "E7", "E8"]], "; Z_A = 12 = h(E6); E6 exponents:", RootSystem("E6").cartan_type().coxeter_number(), "->", [1,4,5,7,8,11])
print("E8 > E6 x A2: 248 = 78 + 8 + 2*(27*3) =", 78 + 8 + 2*27*3)
with open(os.path.join(OUT, "117_toda_masses_e6_e7_e8.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
