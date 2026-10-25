"""174: boundary term + deficiency data for the symmetric-operator route
(task #12). Registered 2026-07-05. Sector: dressed theta differences
psi_{a,b}(u) = theta_a(u) - theta_b(u), theta_a(u) = sum_{n in Z}
exp(-pi (n+a)^2 u) (psi(0)=0 dressing kills the u^{-1/2} pole).
Operator D = u d/du + 1/2. Observables: (i) Poisson gate; (ii) symmetry
defect of iD under trial measures u^s du, s-grid, zero-crossing; (iii)
deficiency candidates u^{-1/2 +- i}: mu-norms on (0,1] and [1,inf) per s;
(iv) fold pairing at u=1. Numbers only."""

import json, math
import numpy as np
import mpmath as mp

mp.mp.dps = 15

SHIFTS = [mp.mpf(1)/5, mp.mpf(2)/5, mp.mpf(1)/3, mp.mpf(1)/7, mp.mpf(3)/7]
PAIRS = [(0,1),(0,2),(1,3),(2,4),(3,4)]

def _N(u):
    return int(4 + 5/float(u)**0.5)

def theta(a, u):
    u = mp.mpf(u)
    N = _N(u)
    return sum(mp.e**(-mp.pi*(n+a)**2*u) for n in range(-N, N+1))

def dtheta(a, u):
    u = mp.mpf(u)
    N = _N(u)
    return sum(-mp.pi*(n+a)**2*mp.e**(-mp.pi*(n+a)**2*u) for n in range(-N, N+1))

def theta_hat(a, u):
    u = mp.mpf(u)
    N = _N(1/u)
    return (1/mp.sqrt(u))*sum(mp.cos(2*mp.pi*m*a)*mp.e**(-mp.pi*m*m/u) for m in range(-N, N+1))

# gate: Poisson at u = 0.3, 1.0 for two shifts
gate_dev = 0.0
for a in [SHIFTS[0], SHIFTS[2]]:
    for u in [0.3, 1.0]:
        d = abs(theta(a,u) - theta_hat(a,u))/abs(theta(a,u))
        gate_dev = max(gate_dev, float(d))
print(f"GATE Poisson rel dev = {gate_dev:.2e}  ({'PASS' if gate_dev < 1e-12 else 'FAIL'})")

def psi(i, j, u):
    return theta(SHIFTS[i], u) - theta(SHIFTS[j], u)

def Dpsi(i, j, u):
    u = mp.mpf(u)
    d = dtheta(SHIFTS[i], u) - dtheta(SHIFTS[j], u)
    return u*d + psi(i,j,u)/2

# (ii) symmetry defect of iD under u^s du:
# defect_ij(s) = int [ (D psi_ij) psi_kl + psi_ij (D psi_kl) + (s+? ...) ] -- computed
# directly as I(s) = int (Dpsi_ij * psi_kl + psi_ij * Dpsi_kl) u^s du; for iD symmetric
# in L2(u^s du) need I(s) = -(s+1)*int psi_ij psi_kl u^s du + boundary(=0 here).
# We REPORT R(s) = I(s) + (s+1)*J(s) (J = overlap): R = 0 <=> symmetric (boundary dead).
sgrid = [-2.0, -1.5, -1.0, -0.5, 0.0, 0.5]
rows = []
for (pi_, pj_) in [(0,1),(2,3)]:
    (i1,j1),(i2,j2) = PAIRS[pi_], PAIRS[pj_]
    for s in sgrid:
        I = mp.quad(lambda u: (Dpsi(i1,j1,u)*psi(i2,j2,u) + psi(i1,j1,u)*Dpsi(i2,j2,u))*mp.mpf(u)**s, [1e-6, 0.1, 1, 5, 30])
        J = mp.quad(lambda u: psi(i1,j1,u)*psi(i2,j2,u)*mp.mpf(u)**s, [1e-6, 0.1, 1, 5, 30])
        R = float(I + (s+1)*J)
        rows.append(dict(pair=f"{pi_}{pj_}", s=s, R=R, J=float(J)))
        print(f"pair({pi_},{pj_}) s={s:5.2f}  R={R:+.3e}  overlap J={float(J):+.4e}  R/J={R/float(J):+.3f}" if J!=0 else "J=0")

# (iii) deficiency candidates u^{-1/2±i}: |u^{-1/2±i}|^2 = u^{-1}; mu-norm^2 on (0,1] and [1,T]:
for s in sgrid:
    lo = "div" if s <= 0 else f"{1.0/s:.3f}"
    hi = "div" if s >= 0 else f"{-1.0/s:.3f}"
    print(f"s={s:5.2f}: ||u^(-1/2±i)||²(0,1] = {'DIVERGES' if s<=0 else 'finite'} ; [1,∞) = {'DIVERGES' if s>=0 else 'finite'}")

# (iv) fold pairing at u=1: S-move residual for the dressed pair
fold = []
for (i,j) in PAIRS[:3]:
    v1 = float(psi(i,j,1.0))
    smove = float(theta_hat(SHIFTS[i],1.0) - theta_hat(SHIFTS[j],1.0))
    fold.append(dict(pair=f"{i}{j}", psi_at_1=v1, smove_at_1=smove, dev=abs(v1-smove)))
    print(f"fold pair({i},{j}): psi(1)={v1:+.6e}  S-move={smove:+.6e}  dev={abs(v1-smove):.2e}")

with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/174_boundary_deficiency.json", "w") as f:
    json.dump(dict(script="174_boundary_deficiency", gate_dev=gate_dev, defect_rows=rows, fold=fold), f, indent=1)
print("done")
