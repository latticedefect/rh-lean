"""
100_km_log_potential_closed_form_check.sage
Numerical check of ClassicalRH.KestenMcKay.km_log_potential_formula (Lean axiom,
lean_rh_final/ClassicalRH/KestenMcKay.lean). Compares the discrete quadrature of
  integral_{-2sqrt(q)}^{2sqrt(q)} log|2cos(theta) - x/sqrt(q)| * kmDensity(q,x) dx
against the claimed closed form
  pi*(q-1)*(log(q) - (1/2)*log(q^2 - 2*q*cos(2*theta) + 1))
where kmDensity(q,x) = (q+1)*sqrt(4q-x^2)/((q+1)^2-x^2) on [-2sqrt(q), 2sqrt(q)].
Midpoint rule, N=200000 subintervals, per (q, theta) cell. Raw data only.
"""

import json

def km_density(q, x):
    if 4*q - x^2 >= 0 and (q+1)^2 - x^2 > 0:
        return (q+1)*sqrt(4*q - x^2) / ((q+1)^2 - x^2)
    return 0

def lhs_numeric(qv, thetav, N=200000):
    qv = RDF(qv); thetav = RDF(thetav)
    a = -2*sqrt(qv); b = 2*sqrt(qv)
    h = (b - a) / N
    total = RDF(0)
    for i in range(N):
        x = a + (i + 0.5) * h
        val = abs(2*cos(thetav) - x/sqrt(qv))
        if val < 1e-12:
            continue
        total += log(val) * km_density(qv, x) * h
    return total

def rhs_formula(qv, thetav):
    qv = RDF(qv); thetav = RDF(thetav)
    return pi.n() * (qv - 1) * (log(qv) - 0.5*log(qv^2 - 2*qv*cos(2*thetav) + 1))

qs = [2, 3, 5, 7.5]
thetas = [0.3, 0.7, 1.0, 1.3, 2.0, 2.5]

rows = []
for qv in qs:
    for thetav in thetas:
        L = float(lhs_numeric(qv, thetav))
        R = float(rhs_formula(qv, thetav))
        rows.append({"q": float(qv), "theta": float(thetav), "lhs": L, "rhs": R, "diff": L - R})
        print(f"q={qv:5} theta={thetav:5}  LHS={L:12.6f}  RHS={R:12.6f}  diff={L-R:10.6f}")

with open("_out/100_km_log_potential_closed_form_check.json", "w") as f:
    json.dump(rows, f, indent=2)
