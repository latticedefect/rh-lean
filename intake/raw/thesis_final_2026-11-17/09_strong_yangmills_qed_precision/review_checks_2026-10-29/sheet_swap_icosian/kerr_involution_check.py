"""The lifted sheet swap with q = p is an involution of the octonions (2026-10-30).

phi(a + b l) = p a p* + (p b p*) l, p = pi'/sqrt(167) (the Cayley-Dickson lift of `cayley_dickson_lift.py` with q = p).
Since p^2 = -1, phi^2 = 1. Checks registered before running:
 I1  phi^2 = identity on O.
 I2  the fixed space of phi is 4-dimensional, closed under multiplication and contains 1 (a quaternion subalgebra);
     the (-1)-space is 4-dimensional.
 I3  the [111] axis e = (i + j + k)/sqrt3 lies in the (-1)-space.
"""
import json
import numpy as np

ns = {}
exec(open('cayley_dickson_lift.py').read().split("R = {")[0], ns)
qmul, qc, omul, p = ns['qmul'], ns['qc'], ns['omul'], ns['p']


def phi(x):
    return np.concatenate([qmul(qmul(p, x[:4]), qc(p)), qmul(qmul(p, x[4:]), qc(p))])


E = np.eye(8)
M = np.array([phi(E[i]) for i in range(8)]).T
w, V = np.linalg.eigh((M + M.T) / 2)
fixed = V[:, np.isclose(w, 1)]
P = fixed @ fixed.T
basis = [fixed[:, i] for i in range(fixed.shape[1])]
e = np.array([0, 1, 1, 1, 0, 0, 0, 0]) / 3 ** .5
R = {
    'I1_phi_squared_is_identity': bool(np.allclose(M @ M, np.eye(8))),
    'I2_dim_fixed': int(fixed.shape[1]),
    'I2_dim_minus_one': int(np.sum(np.isclose(w, -1))),
    'I2_fixed_is_subalgebra': bool(all(np.allclose(P @ omul(a, b), omul(a, b)) for a in basis for b in basis)),
    'I2_fixed_contains_1': bool(np.allclose(P @ E[0], E[0])),
    'I3_e_in_minus_one_space': bool(np.allclose(M @ e, -e)),
}
json.dump(R, open('kerr_involution_check.json', 'w'), indent=1)
print(json.dumps(R, indent=1))
