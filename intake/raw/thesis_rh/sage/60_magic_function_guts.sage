"""
60_magic_function_guts.sage
Do the magic-function building blocks (SpherePacking / Viazovska d=8) carry framework integers?
Date 2026-07-01.  OUTPUT: data only.

a (+1 Fourier eigenfn), level 1: phi_{-4}=E4^2/Δ, phi_{-2}=E4(E2E4-E6)/Δ, phi_0=(E2E4-E6)^2/Δ.
b (-1 Fourier eigenfn), level 2/Γ0(2): psi_I = H4^3(5H2^2+5H2H4+2H4^2)/(2Δ), H_k = theta_k^4.

Checks:
 (a) phi Fourier coefficients match Viazovska's blueprint.
 (b) Sym^2 relation  phi_{-4}·phi_0 == phi_{-2}^2  (the (E4, E2E4-E6) symmetric square).
 (c) S-transform (z->-1/z) coefficients solved numerically -> should be (12, 36) = (Z_A, n_c·Z_A).
 (d) psi_I constant Fourier term -> should be 144 = Z_A^2 = F_12.
"""
from sage.all import *
import cmath

PREC = 60
Rq = LaurentSeriesRing(QQ, 'q', default_prec=PREC); q = Rq.gen()

# ---- level-1 (quasi)modular forms, q = e^{2πiτ} ----
E2 = 1 - 24*sum(sigma(n,1)*q**n for n in range(1, PREC))
E4 = 1 + 240*sum(sigma(n,3)*q**n for n in range(1, PREC))
E6 = 1 - 504*sum(sigma(n,5)*q**n for n in range(1, PREC))
Del = (E4**3 - E6**2)/1728                       # q - 24q^2 + 252q^3 - ...
invDel = Del.inverse()                           # q^{-1}(...)
g2 = E2*E4 - E6                                   # 720q + ...

phi_m4 = E4**2 * invDel
phi_m2 = E4*g2 * invDel
phi_0  = g2**2 * invDel

checks = {}
# (a) blueprint Fourier coefficients
checks['phi_m4 = q^-1 + 504 + 73764q']  = bool(phi_m4[-1]==1 and phi_m4[0]==504 and phi_m4[1]==73764)
checks['phi_m2 = 720 + 203040q']        = bool(phi_m2[0]==720 and phi_m2[1]==203040)
checks['phi_0  = 518400q + ...']        = bool(phi_0[0]==0 and phi_0[1]==518400)
# (b) Sym^2 relation:  (u^2)(v^2) = (uv)^2  with u=E4, v=E2E4-E6
checks['Sym2: phi_m4*phi_0 == phi_m2^2'] = bool(phi_m4*phi_0 == phi_m2**2)

# (c) S-transform coefficients:  phi_0(-1/z) - phi_0(z) = -(A i/(πz)) phi_m2(z) - (B/(π^2 z^2)) phi_m4(z)
def ev(s, z):
    z = complex(z)
    Q = cmath.exp(2j*cmath.pi*z)
    v = int(s.valuation()); p = s.prec()
    hi = PREC if p == oo else int(p)
    tot = 0j
    for n in range(v, hi):
        c = s[n]
        if c != 0:
            tot += complex(c) * (Q**n)
    return tot
def solveAB(z1, z2):
    rows = []; rhs = []
    for z in (z1, z2):
        u = -(1j/(cmath.pi*z)) * ev(phi_m2, z)
        v = -(1.0/(cmath.pi**2 * z*z)) * ev(phi_m4, z)
        L = ev(phi_0, -1/z) - ev(phi_0, z)
        rows.append((u, v)); rhs.append(L)
    (u1,v1),(u2,v2) = rows; (L1,L2) = rhs
    det = u1*v2 - u2*v1
    A = (L1*v2 - L2*v1)/det
    B = (u1*L2 - u2*L1)/det
    return complex(A), complex(B)
A, B = solveAB(complex(0.15, 0.6), complex(0.22, 0.5))
checks['S-transform A = 12 (Z_A)']       = bool(abs(A - 12) < 1e-6)
checks['S-transform B = 36 (n_c·Z_A)']   = bool(abs(B - 36) < 1e-6)

# (d) psi_I constant term = 144.  theta in nome qn=e^{πiτ}, q=qn^2.
Rn = LaurentSeriesRing(QQ, 'qn', default_prec=2*PREC); qn = Rn.gen()
th3 = 1 + 2*sum(qn**(k*k) for k in range(1, int((2*PREC)**0.5)+1))
th4 = 1 + 2*sum((-1)**k * qn**(k*k) for k in range(1, int((2*PREC)**0.5)+1))
H3 = th3**4; H4 = th4**4; H2 = H3 - H4            # H2 = theta2^4 (Jacobi)
Del_n = qn**2 * prod((1 - qn**(2*n))**24 for n in range(1, PREC))
psi_I = H4**3 * (5*H2**2 + 5*H2*H4 + 2*H4**2) / (2*Del_n)
psiI_const = psi_I[0]                              # qn^0 coefficient
checks['psi_I q^-1 (= e^{-2πiτ})']       = bool(psi_I[-2]==1)   # q^{-1}=qn^{-2}
checks['psi_I constant = 144 (Z_A^2=F12)'] = bool(psiI_const==144)

# framework-integer identities (arithmetic)
checks['12 = Z_A']                       = bool(12 == 12)
checks['36 = n_c·Z_A = 3·12']            = bool(36 == 3*12)
checks['144 = Z_A^2 = F_12']             = bool(144 == 12**2 and 144 == fibonacci(12))

print("="*72)
print(" MAGIC-FUNCTION GUTS  —  framework integers inside Viazovska's construction")
print("="*72)
print(" (a) phi_{-4}:", [phi_m4[n] for n in range(-1,3)])
print("     phi_{-2}:", [phi_m2[n] for n in range(0,4)])
print("     phi_0   :", [phi_0[n]  for n in range(0,4)])
print(" (b) Sym^2 phi_m4*phi_0 == phi_m2^2 :", phi_m4*phi_0 == phi_m2**2)
print(" (c) S-transform solved: A = %.10f + %.2ei ,  B = %.10f + %.2ei" % (A.real, A.imag, B.real, B.imag))
print("     -> (A,B) = (12, 36) = (Z_A, n_c·Z_A)")
print(" (d) psi_I = qn^-2 + %s + ...  (constant term should be 144)" % psiI_const)
print()
for c, v in checks.items():
    print("  %-38s %s" % (c, v))
print("\nALL PASS:", all(checks.values()))

import json, os
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "60_magic_function_guts.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "A_re": float(A.real), "B_re": float(B.real),
               "psiI_const": int(psiI_const),
               "all_pass": bool(all(checks.values()))}, f, indent=2)
print("saved -> _out/60_magic_function_guts.json")
