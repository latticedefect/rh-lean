"""Metric-corrected level-167 photon flow and Hopf-horizontal covariance.

This checks the fixed-generator spectral filter used by RicciClip after
Eichler normalization. It does not identify that filter with the nonlinear
Ollivier-Ricci edge flow or Chern-Ricci flow on elliptic bundles.
"""

from sage.all import *
from pathlib import Path
import json

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "366_ricci_hopf_photon_projector_167.json"

module = BrandtModule(167)
N = module.dimension()
assert N == 15
B = matrix(QQ, module.hecke_matrix(2))
w = vector(QQ, module.monodromy_weights())
D = diagonal_matrix(QQ, w)
I = identity_matrix(QQ, N)
one = vector(QQ, [1]*N)

# This is RicciClip's fixed real operator 3D-BD.
H = (3*I-B)*D
u = D.inverse()*one
assert H == H.transpose() and H.rank() == N-1 and H*u == 0
assert all(lam >= 0 for lam in H.eigenvalues(AA))
P_old = u.column()*u.row()/u.dot_product(u)

# Eichler-normalized coordinates put the photon at D^(-1/2) 1.
R = AA
rootD = diagonal_matrix(R, [R(x).sqrt() for x in w])
Hh = rootD.inverse()*matrix(R,H)*rootD.inverse()
v = rootD*vector(R,u)
assert Hh == Hh.transpose() and Hh.rank() == N-1 and Hh*v == 0
assert all(lam >= 0 for lam in Hh.eigenvalues(R))
P_ph = v.column()*v.row()/v.dot_product(v)
P_hor = identity_matrix(R,N)-P_ph
assert P_ph*P_ph == P_ph and P_hor*P_hor == P_hor
assert Hh*P_ph == 0 and P_hor*v == 0
assert matrix(R,P_old) != P_ph

# The photon-complement form is exactly weighted class covariance.
rho = vector(R, [a*a for a in v])
mass = sum(rho)
C = mass*diagonal_matrix(R,rho)-rho.column()*rho.row()
assert C == mass*diagonal_matrix(R,v)*P_hor*diagonal_matrix(R,v)
assert C*vector(R,[1]*N) == 0

# An explicit stable step of the normalized fixed-generator filter.
step = R(1)/4
nonzero_eigenvalues = [lam for lam in Hh.eigenvalues(R) if lam != 0]
assert len(nonzero_eigenvalues) == N-1
assert all(abs(1-step*lam) < 1 for lam in nonzero_eigenvalues)
# Spectral theorem: (I-step*Hh)^k -> P_ph, hence its complement -> P_hor.

payload = {
    "level": int(167),
    "dimension": int(N),
    "weights": [int(x) for x in w],
    "fixed_operator": "H=(3I-B2)D",
    "rank_H": int(H.rank()),
    "old_photon": "D^-1 1",
    "normalized_operator": "Hh=D^-1/2 H D^-1/2",
    "normalized_photon": "D^-1/2 1",
    "rank_Hh": int(Hh.rank()),
    "flow_step": str(step),
    "all_nonzero_multipliers_abs_lt_one": True,
    "old_projector_00": str(P_old[0,0]),
    "normalized_projector_00": str(P_ph[0,0]),
    "projectors_differ": True,
    "hopf_horizontal_covariance": "C=m diag(v) (I-Pph) diag(v)=m diag(rho)-rho rho^T",
    "covariance_kills_constants": True,
    "status": "exact finite fixed-generator identity; no nonlinear geometric Ricci or cofinal transfer",
}
out.write_text(json.dumps(payload,indent=2,default=str)+"\n")
print(json.dumps(payload,indent=2,default=str))
