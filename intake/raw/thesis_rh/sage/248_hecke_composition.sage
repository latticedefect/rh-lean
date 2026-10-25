## 248_hecke_composition.sage
## Brandt/Hecke matrices at level 167, Hecke composition identities.
## Verifies fact hh (proof.md 2026-08-31hh): T2*T3=T6, T2^2=T4+2I, and the
## cascade pairing traces (CascadeHecke.lean axioms cascade_pairing_22/16).
## Extracts explicit integer matrices for the Lean kernel port. Date 2026-08-31.

import json

B = BrandtModule(167)
ms = [1, 2, 3, 4, 5, 6, 7, 9, 10, 15]
M = {m: B.hecke_matrix(m) for m in ms}
I15 = identity_matrix(ZZ, 15)

# Hardcoded B167 from ClassicalRH/BrandtData.lean (hecke_matrix(2)) for basis check.
B167_lean = matrix(ZZ, [
  [1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],
  [0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
  [0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
  [0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
  [0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],
  [0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],
  [0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],
  [0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],
  [0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]])

checks = {}
checks["basis_match_hecke2_eq_lean_B167"] = bool(M[2] == B167_lean)
# Coprime multiplicativity T_m T_n = T_{mn} (gcd(m,n)=1):
checks["T2_T3_eq_T6"]   = bool(M[2]*M[3] == M[6])
checks["T3_T2_eq_T6"]   = bool(M[3]*M[2] == M[6])
checks["T2_T5_eq_T10"]  = bool(M[2]*M[5] == M[10])
checks["T3_T5_eq_T15"]  = bool(M[3]*M[5] == M[15])
# T_{p^2} recursion (weight 2): T_p^2 = T_{p^2} + p*I:
checks["T2sq_eq_T4_plus_2I"] = bool(M[2]^2 == M[4] + 2*I15)
checks["T3sq_eq_T9_plus_3I"] = bool(M[3]^2 == M[9] + 3*I15)
# Commutativity [T_m,T_n]=0:
checks["comm_T2_T3"] = bool(M[2]*M[3] == M[3]*M[2])
checks["comm_T2_T5"] = bool(M[2]*M[5] == M[5]*M[2])
checks["comm_T2_T7"] = bool(M[2]*M[7] == M[7]*M[2])
checks["comm_T3_T5"] = bool(M[3]*M[5] == M[5]*M[3])
# Cascade pairing traces (CascadeHecke.lean cascade_pairing_22 / _16):
tr = lambda X: int((X).trace())
checks["tr_T2_T7"] = tr(M[2]*M[7])
checks["tr_T3_T5"] = tr(M[3]*M[5])
checks["tr_T2_T5"] = tr(M[2]*M[5])
checks["tr_T3_T7"] = tr(M[3]*M[7])
# Row sums (q+1-regularity) and traces of the base matrices:
checks["rowsum_T2"] = [int(sum(M[2][i])) for i in range(15)]
checks["rowsum_T3"] = [int(sum(M[3][i])) for i in range(15)]
checks["tr_T2"] = tr(M[2]); checks["tr_T3"] = tr(M[3]); checks["tr_T5"] = tr(M[5])
checks["tr_T7"] = tr(M[7])

def to_ll(X):
    return [[int(X[i][j]) for j in range(15)] for i in range(15)]

out = {
  "level": 167,
  "matrices": {str(m): to_ll(M[m]) for m in ms},
  "checks": checks,
}
with open("_out/248_hecke_composition.json", "w") as f:
    json.dump(out, f, indent=1, default=lambda o: int(o))

for k, v in checks.items():
    print(k, "=", v)
