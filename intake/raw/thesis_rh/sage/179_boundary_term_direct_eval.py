"""179: direct pointwise evaluation of the boundary integrand u^(s+1)*psi_ij(u)*
psi_kl(u) at extreme u (both u -> 0 and u -> infinity), independent of the slow
R(s)/J(s) quadrature in 174/178. Checks the hand-derived integration-by-parts
identity R(s) = [u^(s+1)*psi_ij*psi_kl]_boundary + J(s) (from D f := u f' + f/2,
IBP on I(s) = int (D psi_ij)*psi_kl + psi_ij*(D psi_kl) u^s du) by looking at
whether this integrand itself vanishes at both endpoints, independent of R/J's
ratio. Numbers only."""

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


def psi(i, j, u):
    return theta(SHIFTS[i], u) - theta(SHIFTS[j], u)


def boundary_integrand(i1, j1, i2, j2, s, u):
    return float(mp.mpf(u) ** (s + 1) * psi(i1, j1, u) * psi(i2, j2, u))


S_VALUES = [-2.0]
U_VALUES = [1e-6, 1e-4, 1e-2, 0.1, 1.0, 10.0, 100.0, 1000.0]

rows = []
for s in S_VALUES:
    for (pi_, pj_) in [(0, 1), (2, 3)]:
        (i1, j1), (i2, j2) = PAIRS[pi_], PAIRS[pj_]
        for u in U_VALUES:
            bt = boundary_integrand(i1, j1, i2, j2, s, u)
            rows.append(dict(pair=f"{pi_}{pj_}", s=s, u=u, boundary_integrand=bt))
            print(f"pair({pi_},{pj_}) s={s} u={u:>10.1e}: u^(s+1)*psi_ij*psi_kl = {bt:+.6e}")

with open("_out/179_boundary_term_direct_eval.json", "w") as f:
    json.dump(dict(script="179_boundary_term_direct_eval", rows=rows), f, indent=1)
print("done")
