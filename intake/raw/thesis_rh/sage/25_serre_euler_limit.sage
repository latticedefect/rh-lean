#!/usr/bin/env sage
# 25_serre_euler_limit.sage   --  DATA ONLY (no conclusions in this file)
#
# Honest test of the Euler-limit mechanism as the paper states it (sec 1, sec 7.4,
# KestenMcKay.lean): as the level p grows, the per-level normalized cuspidal
# log-determinant
#       L_p(theta) = (1/(H-1)) * sum_{j cuspidal} log|2 cos(theta) - lambda_j/sqrt(q)|
# is claimed (via Serre 1997 vertical equidistribution + dominated convergence) to
# converge to the Kesten-McKay log-potential
#       Phi_KM(theta) = integral log|2 cos(theta) - x/sqrt(q)| rho_KM(x) dx.
#
# This script computes BOTH sides directly from the Brandt spectra and reports the
# difference as p grows, at several theta -- including theta where the integrand
# changes sign and where it is large. It pre-loads no conclusion: it just measures
# whether the limit holds, and to what value, and the sign of the limit.
#
# Notation: q = 2 (the 2-isogeny graph); cuspidal eigenvalues from
# BrandtModule(p).hecke_matrix(2) with the Eisenstein eigenvalue q+1 removed.
#
# Run:  sage 25_serre_euler_limit.sage

import numpy as np
from scipy import integrate

q = 2.0
sq = np.sqrt(q)

# ---- Kesten-McKay density on [-2 sqrt q, 2 sqrt q], normalized to total mass 1 ----
def rho_KM(x):
    # (q+1) sqrt(4q - x^2) / (2 pi ((q+1)^2 - x^2)),  the normalized KM density
    val = np.where(4*q - x**2 > 0,
                   (q+1)*np.sqrt(np.maximum(4*q - x**2, 0.0)) / (2*np.pi*((q+1)**2 - x**2)),
                   0.0)
    return val

def Phi_KM(theta):
    # integral_{-2 sqrt q}^{2 sqrt q} log|2 cos theta - x/sqrt q| rho_KM(x) dx
    def integrand(x):
        return np.log(abs(2*np.cos(theta) - x/sq)) * rho_KM(x)
    # integrable log singularity at x = 2 sqrt q cos theta; use quad with points
    xs = 2*sq*np.cos(theta)
    val, _ = integrate.quad(integrand, -2*sq, 2*sq, points=[xs], limit=200)
    return val

# also report the "corrected closed form" from the paper (sec 11.4) for comparison,
# UNnormalized convention Phi_paper(theta) = pi (q-1)[log q - 1/2 log(q^2 - 2q cos2th + 1)]
def Phi_paper(theta):
    return np.pi*(q-1)*(np.log(q) - 0.5*np.log(q**2 - 2*q*np.cos(2*theta) + 1))

# ---- per-level cuspidal log-determinant average ----
def L_p(p, theta):
    B = BrandtModule(p).hecke_matrix(q).change_ring(QQ)
    evs = sorted([float(e) for e in B.eigenvalues()], reverse=True)
    cusp = evs[1:]                       # drop the Eisenstein eigenvalue q+1
    H1 = len(cusp)
    s = sum(np.log(abs(2*np.cos(theta) - lam/sq)) for lam in cusp)
    return s / H1

print("="*78)
print(" HONEST TEST: does the per-level cuspidal log-potential -> Kesten-McKay limit?")
print("="*78)
print(f"  q = {q},  comparing L_p(theta) (Brandt) vs Phi_KM(theta) (normalized KM integral)")

thetas = {
    "theta=0.30 (near Eisenstein angle 0)": 0.30,
    "theta=pi/4 (mid)": np.pi/4,
    "theta=pi/3 (cuspidal angle, q->1 limit)": np.pi/3,
    "theta=pi/2 (crossover)": np.pi/2,
}

# a tower of primes (levels). H(p) ~ p/12, so larger p = better equidistribution.
plist = [101, 503, 1009, 2003, 5003, 9973]

for label, th in thetas.items():
    print(f"\n--- {label} ---")
    phi_km = Phi_KM(th)
    phi_pa = Phi_paper(th)
    print(f"  Phi_KM (normalized integral)   = {phi_km:+.6f}")
    print(f"  Phi_paper (sec 11.4 closed fm) = {phi_pa:+.6f}   (ratio Phi_paper/Phi_KM = "
          f"{(phi_pa/phi_km if abs(phi_km)>1e-9 else float('nan')):.4f})")
    print(f"  {'p':>6} {'H-1':>6} {'L_p(theta)':>14} {'L_p - Phi_KM':>14}")
    for p in plist:
        Lp = L_p(p, th)
        print(f"  {p:>6} {BrandtModule(p).dimension()-1:>6} {Lp:>14.6f} {Lp-phi_km:>14.6f}")
