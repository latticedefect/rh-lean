"""178: extends 174's s-grid further negative to test whether the symmetry
defect R(s) := I(s) + (s+1)J(s) (I = int (Dpsi_ij*psi_kl + psi_ij*Dpsi_kl) u^s
du, J = int psi_ij*psi_kl u^s du, D f := u f' + f/2) vanishes as s -> -infinity
(the large-|s| regime, parallel to PaymentRegimes.lean's Regime I large-L).
174's own grid (s in [-2, 0.5]) showed R/J - 1 shrinking toward s = -2, not yet
confirmed as a genuine limit -> 0. Numbers only."""

import json
import mpmath as mp

mp.mp.dps = 20

SHIFTS = [mp.mpf(1)/5, mp.mpf(2)/5, mp.mpf(1)/3, mp.mpf(1)/7, mp.mpf(3)/7]
PAIRS = [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)]


def _N(u):
    return int(4 + 5 / float(u) ** 0.5)


def theta(a, u):
    u = mp.mpf(u)
    N = _N(u)
    return sum(mp.e ** (-mp.pi * (n + a) ** 2 * u) for n in range(-N, N + 1))


def dtheta(a, u):
    u = mp.mpf(u)
    N = _N(u)
    return sum(-mp.pi * (n + a) ** 2 * mp.e ** (-mp.pi * (n + a) ** 2 * u) for n in range(-N, N + 1))


def psi(i, j, u):
    return theta(SHIFTS[i], u) - theta(SHIFTS[j], u)


def Dpsi(i, j, u):
    u = mp.mpf(u)
    d = dtheta(SHIFTS[i], u) - dtheta(SHIFTS[j], u)
    return u * d + psi(i, j, u) / 2


SGRID_EXTENDED = [-2.0, -3.0, -4.0, -5.0, -7.0, -10.0, -15.0, -20.0]

rows = []
for (pi_, pj_) in [(0, 1), (2, 3)]:
    (i1, j1), (i2, j2) = PAIRS[pi_], PAIRS[pj_]
    for s in SGRID_EXTENDED:
        I = mp.quad(lambda u: (Dpsi(i1, j1, u) * psi(i2, j2, u)
                                + psi(i1, j1, u) * Dpsi(i2, j2, u)) * mp.mpf(u) ** s,
                    [1e-8, 0.1, 1, 5, 30])
        J = mp.quad(lambda u: psi(i1, j1, u) * psi(i2, j2, u) * mp.mpf(u) ** s,
                    [1e-8, 0.1, 1, 5, 30])
        R = I + (s + 1) * J
        ratio = float(R / J) if J != 0 else None
        rows.append(dict(pair=f"{pi_}{pj_}", s=s, R=float(R), J=float(J),
                          ratio=ratio, ratio_minus_1=(ratio - 1 if ratio is not None else None)))
        print(f"pair({pi_},{pj_}) s={s:6.1f}  R/J-1={ratio - 1:+.6e}" if ratio is not None else "J=0")

with open("_out/178_boundary_deficiency_extended.json", "w") as f:
    json.dump(dict(script="178_boundary_deficiency_extended", rows=rows), f, indent=1)
print("done")
