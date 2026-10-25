# Narrow, reproducible audit of the proposed higher-dimensional orbit-radius bridge.
# Assigned square arithmetic is kept separate from geodesic-equation tests.

import json
from pathlib import Path

claims = [
    {"id": "OB-01", "claim": "4D extremal Kerr: r_ph,retro/M=4 and r_ISCO,retro/M=9.",
     "conventions": "D=4, G=c=M=1, Boyer-Lindquist r, equatorial, a=M.",
     "test": "Evaluate the BPT closed forms exactly."},
    {"id": "OB-02", "claim": "D=8 equal-spin photon radius is (S+1)^2=16 for S=3.",
     "conventions": "Asymptotically flat even-D Myers-Perry (Myers 2011 arXiv:1111.1903, eqs. 11-13); a_i=a; psi=-phi_i relative to that source, so the squared one-form is (dt-a*dpsi)^2; collective Hopf-fibre dpsi_i=dpsi, fixed direction cosines, alpha=0; a=1; extremal r_h/a=1/sqrt(5); Pi=(r^2+a^2)^3; Pi-mu*r=0.",
     "test": "Impose N=g_tt+2g_tpsi Omega+g_psipsi Omega^2=0 and dN/dr=0; test 16 in a, r_h, and mu^(1/5) units; locate the exterior root."},
    {"id": "OB-03", "claim": "D=8 equal-spin timelike ISCO radius is (2S+1)^2=49.",
     "conventions": "Needs a timelike sector, conserved momenta, and radial plus angular Hessian stability.",
     "test": "DEFERRED: outside this narrow photon-orbit audit."},
]

print("ORBITAL BRIDGE SOL AUDIT — 2026-09-09")
print("Claims and assumptions registered before results:")
for c in claims:
    print("[%s] CLAIM: %s" % (c["id"], c["claim"]))
    print("  conventions: %s" % c["conventions"])
    print("  test: %s" % c["test"])
print("\nRESULTS")

# OB-01: exact four-dimensional control.
M = QQ(1); z1 = QQ(1); z2 = QQ(2)
r_ph_4d = 2*M*(1 + 1)
r_isco_4d = M*(3 + z2 + sqrt((3-z1)*(3+z1+2*z2)))
photon_poly_4d = r_ph_4d^2 - 3*M*r_ph_4d - 2*M*sqrt(M*r_ph_4d)
isco_poly_4d = r_isco_4d^2 - 6*M*r_isco_4d - 8*M*sqrt(M*r_isco_4d) - 3*M^2
ob01_pass = bool(r_ph_4d == 4 and r_isco_4d == 9 and
                 photon_poly_4d == 0 and isco_poly_4d == 0)
assert ob01_pass
print("[OB-01] %s: r_ph,retro/M=%s; r_ISCO,retro/M=%s" %
      ("PASS" if ob01_pass else "FAIL", r_ph_4d, r_isco_4d))
print("  BPT retrograde photon polynomial residual: %s" % photon_poly_4d)
print("  BPT retrograde marginal-stability polynomial residual: %s" % isco_poly_4d)

# OB-02.  In this collective equal-spin sector sum(mu_i^2)=1 and
# H=mu*r/(Pi*F)=mu/[r(r^2+a^2)^2].  Then
# g_tt=-1+H, g_tpsi=-aH, g_psipsi=r^2+a^2+a^2H.
# Equal spins make F independent of the direction cosines on alpha=0;
# the angular metric is U(3)-invariant and its Hopf fibres are geodesics.
# Reflection alpha -> -alpha makes alpha=0 stationary.  Thus the restriction
# is a consistent geodesic sector, while stability transverse to it is not tested.
# Source arXiv:1111.1903 writes dt+sum(a_i mu_i^2 dphi_i); psi=-phi_i
# gives the sign convention above and Omega_psi=-Omega_phi.
a8 = RR(1)
rh = 1/sqrt(RR(5))
mu8 = (rh^2 + a8^2)^3/rh

def H8(r): return mu8/(r*(r^2+a8^2)^2)
def dH8(r): return -H8(r)*(5*r^2+a8^2)/(r*(r^2+a8^2))
def q_abs(r): return sqrt(-dH8(r)/(2*r))
def omega_from_q(q): return q/(1+a8*q)
def null_residual(r, omega):
    return -1 + omega^2*(r^2+a8^2) + H8(r)*(1-a8*omega)^2
def radial_residual(r, omega):
    return 2*r*omega^2 + dH8(r)*(1-a8*omega)^2
def branch_at_r(r, sign):
    omega = omega_from_q(sign*q_abs(r))
    return omega, null_residual(r, omega), radial_residual(r, omega)

candidate_radii = {
    "r_over_a_eq_16": RR(16)*a8,
    "r_over_rh_eq_16": RR(16)*rh,
    "r_over_mu_pow_1_5_eq_16": RR(16)*mu8^(RR(1)/5),
}
candidate_results = {}
for label, radius in candidate_radii.items():
    branches = []
    for sign in (1, -1):
        omega, nres, rres = branch_at_r(radius, sign)
        branches.append({"sign_q": int(sign), "omega": float(omega),
                         "null_residual": float(nres), "radial_residual": float(rres)})
    candidate_results[label] = {"r_over_a": float(radius/a8), "branches": branches}

def exterior_branch_equation(r): return branch_at_r(r, -1)[1]
r_null = find_root(exterior_branch_equation, RR(1.0), RR(3.0))
omega_null, nres_null, rres_null = branch_at_r(r_null, -1)
tolerance = RR(1e-10)
ob02_pass = any(any(abs(b["null_residual"]) < tolerance and
                        abs(b["radial_residual"]) < tolerance for b in item["branches"])
                for item in candidate_results.values())
assert not ob02_pass
assert r_null > rh
assert abs(nres_null) < tolerance and abs(rres_null) < tolerance

def shown(x): return RR(x).str(digits=13)

print("[OB-02] %s: claim r=16 under the three registered normalisations." %
      ("PASS" if ob02_pass else "FAIL"))
print("  a=1, r_h/a=%s, mu/a^5=%s" % (shown(rh), shown(mu8)))
for label, item in candidate_results.items():
    vals = [abs(b["null_residual"]) for b in item["branches"]]
    print("  %s: r/a=%s; min |N| after dN/dr=0: %s" %
          (label, shown(item["r_over_a"]), shown(min(vals))))
print("  exterior root: r/a=%s, r/r_h=%s, Omega*a=%s" %
      (shown(r_null/a8), shown(r_null/rh), shown(omega_null*a8)))
print("  branch: q=Omega_psi/(1-a*Omega_psi)<0; in source phi coordinates Omega_phi*a=%s" %
      shown(-omega_null*a8))
print("  root residuals: N=%s, dN/dr=%s" % (shown(nres_null), shown(rres_null)))
print("[OB-03] INCONCLUSIVE/DEFERRED: no timelike ISCO or full angular-stability test.")

results = {
    "audit_date": "2026-09-09", "claims_registered_before_results": claims,
    "OB-01": {"outcome": "pass" if ob01_pass else "fail",
              "r_ph_retro_over_M": int(r_ph_4d), "r_isco_retro_over_M": int(r_isco_4d),
              "photon_polynomial_residual": int(photon_poly_4d),
              "marginal_stability_polynomial_residual": int(isco_poly_4d),
              "meaning": "4D control only; does not validate D=8 squares."},
    "OB-02": {"outcome_for_claim_r_eq_16": "pass" if ob02_pass else "fail",
              "a": float(a8), "r_h_over_a": float(rh), "mu_over_a5": float(mu8),
              "candidate_tests": candidate_results,
              "computed_exterior_root": {"r_over_a": float(r_null/a8),
                 "r_over_r_h": float(r_null/rh),
                 "r_over_mu_pow_1_5": float(r_null/mu8^(RR(1)/5)),
                 "omega_times_a": float(omega_null*a8),
                 "source_phi_omega_times_a": float(-omega_null*a8),
                 "branch": "q=Omega_psi/(1-a*Omega_psi)<0; psi=-phi_source",
                 "null_residual": float(nres_null), "radial_residual": float(rres_null)},
              "scope": "collective Hopf-fibre null sector; angular perturbations not tested"},
    "OB-03": {"outcome": "inconclusive_deferred",
              "reason": "needs timelike conserved-momentum solution and radial/angular stability Hessian"},
}
out_path = Path(__file__).resolve().parent / "_out" / "orbital_bridge_sol_audit_2026_09_09.json"
out_path.parent.mkdir(parents=True, exist_ok=True)
with out_path.open("w", encoding="utf-8") as fh:
    json.dump(results, fh, indent=int(2), sort_keys=True)
    fh.write("\n")
print("JSON: %s" % out_path)
