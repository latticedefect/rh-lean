"""The sheet swap W lifted through Cayley-Dickson to an octonion automorphism (2026-10-30).

O = H + H l with (a + b l)(c + d l) = (ac - conj(d) b) + (d a + b conj(c)) l. On H, W is conjugation by
p = pi'/sqrt(167), pi' the Frobenius of `sheet_swap_icosian.sage` (real embedding). Lift: phi(a + b l) = p a p* + (q b p*) l.

Checks registered before running:
 C1  phi is an algebra automorphism of O, for q = p and for a random unit q (max error on 200 random pairs < 1e-12).
 C2  phi(e) = -e for the [111] axis e = (i + j + k)/sqrt3.
 C3  On the colour space (imaginary octonions orthogonal to e, complex structure J = left multiplication by e),
     phi anticommutes with J: it is antilinear, exchanging the triplet and the antitriplet.
"""
import json
import numpy as np


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return np.array([a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2,
                     a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2])


def qc(x):
    return np.array([x[0], -x[1], -x[2], -x[3]])


def omul(x, y):
    a, b, c, d = x[:4], x[4:], y[:4], y[4:]
    return np.concatenate([qmul(a, c) - qmul(qc(d), b), qmul(d, a) + qmul(b, qc(c))])


s5 = 5 ** .5
pi_ = np.array([0, (31 - 5*s5)/4, -(31 + 5*s5)/4, 5*s5/2])
p = pi_ / np.linalg.norm(pi_)
rng = np.random.default_rng(0)
R = {'pi_norm_sq': float(pi_ @ pi_)}
e = np.array([0, 1, 1, 1, 0, 0, 0, 0]) / 3 ** .5
perp = []
for v in np.eye(8)[1:]:
    w = v - (v @ e) * e
    for u in perp:
        w = w - (w @ u) * u
    if np.linalg.norm(w) > 1e-9:
        perp.append(w / np.linalg.norm(w))
for label, q in (('q_equals_p', p), ('q_random', (lambda v: v / np.linalg.norm(v))(rng.normal(size=4)))):
    def phi(x, q=q):
        return np.concatenate([qmul(qmul(p, x[:4]), qc(p)), qmul(qmul(q, x[4:]), qc(p))])
    pairs = rng.normal(size=(200, 2, 8))
    R[label] = {
        'C1_automorphism_max_error': float(max(np.abs(phi(omul(x, y)) - omul(phi(x), phi(y))).max() for x, y in pairs)),
        'C2_phi_e_plus_e': float(np.abs(phi(e) + e).max()),
        'C3_anticommutator_with_J': float(max(np.abs(phi(omul(e, v)) + omul(e, phi(v))).max() for v in perp)),
        'C3_commutator_with_J': float(max(np.abs(phi(omul(e, v)) - omul(e, phi(v))).max() for v in perp)),
    }
json.dump(R, open('cayley_dickson_lift.json', 'w'), indent=1, sort_keys=True)
print(json.dumps(R, indent=1, sort_keys=True))
