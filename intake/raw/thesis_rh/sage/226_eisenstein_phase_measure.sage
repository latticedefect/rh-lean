"""
226_eisenstein_phase_measure.sage (2026-08-31)

Registered instrument 226 (proof.md entry precedes this run): the phase
measure d(r) = (1/2pi) Re[-phi'/phi(1/2+ir)] of phi(s) = xi(2s-1)/xi(2s).
Gates: |phi|=1 on the line; Lorentzian-comb reconstruction from 400 cached
zeros vs direct evaluation. Data: d(r) on (0.1, 60], zero/arch split,
cosh-window pairings vs 225 analytics.
"""
import json, os
import numpy as np
from math import log as mlog, pi as MPI, sinh, cosh
from mpmath import mp, mpc, mpf, zeta, digamma, fabs, gamma as mgamma, pi as mppi, power, exp as mexp
mp.dps = 25
os.makedirs("_out", exist_ok=True)
gam = np.array(json.load(open("_out/74_zeta_zeros.json"))["gammas"])[:400]
def xilog(z):
    # xi'/xi(z) = 1/z + 1/(z-1) - log(pi)/2 + psi(z/2)/2 + zeta'/zeta(z)
    zp = zeta(z, derivative=1)/zeta(z)
    return 1/z + 1/(z-1) - mpf(0.5)*mp.log(mppi) + mpf(0.5)*digamma(z/2) + zp
def phi_abs(r):
    z1 = mpc(0, 2*r); z2 = mpc(1, 2*r)
    xi = lambda z: mpf(0.5)*z*(z-1)*power(mppi, -z/2)*mgamma(z/2)*zeta(z)
    return float(fabs(xi(z1)/xi(z2)))
def d_direct(r):
    v = 2*(xilog(mpc(1, 2*r)) - xilog(mpc(0, 2*r)))
    return float(v.real)/(2*MPI)
# gate G1
g1 = {("%.1f" % r): phi_abs(r) for r in [3.7, 14.1, 33.3, 55.5]}
print("G1 |phi(1/2+ir)|:", g1, flush=True)
# grid
rs = np.arange(0.1, 60.001, 0.05)
print("computing d(r) direct on", len(rs), "points ...", flush=True)
dd = np.array([d_direct(float(r)) for r in rs])
# reconstruction: width-1/4 Lorentzians at gamma/2 (both signs of gamma) + smooth part
# zero part from  2*[sum over rho of (1/(z2-rho) - 1/(z1-rho))]/(2pi), rho=1/2+i*gam
def recon(r):
    z1 = complex(0, 2*r); z2 = complex(1, 2*r)
    s = 0.0
    for gv in gam:
        for sg in (1, -1):
            rho = complex(0.5, sg*gv)
            s += (1.0/(z2-rho)).real - (1.0/(z1-rho)).real
    return 2.0*s/(2*MPI)
def smooth_part(r):
    # everything except the zero sum: poles + pi + digamma pieces of both xilog's
    z1 = mpc(0, 2*r); z2 = mpc(1, 2*r)
    f = lambda z: 1/z + 1/(z-1) - mpf(0.5)*mp.log(mppi) + mpf(0.5)*digamma(z/2)
    v = 2*(f(z2) - f(z1))
    return float(v.real)/(2*MPI)
print("reconstructing ...", flush=True)
zero_rec = np.array([recon(float(r)) for r in rs])
smooth = np.array([smooth_part(float(r)) for r in rs])
resid = dd - (zero_rec + smooth)
print("G2 recon: max|resid| = %.3e  mean|resid| = %.3e (400-zero truncation)" %
      (np.max(np.abs(resid)), np.mean(np.abs(resid))), flush=True)
# windows: cosh carrier, ghat closed form (as 225)
def ghat(tau, L):
    a = 0.5
    num = a*sinh(a*L/2.0)*np.cos(tau*L/2.0) + tau*cosh(a*L/2.0)*np.sin(tau*L/2.0)
    return 2.0*num/(a*a + tau*tau)
out = {"G1": g1, "recon_max_resid": float(np.max(np.abs(resid))),
       "grid": {"r0": float(0.1), "r1": float(60.0), "dr": float(0.05)}, "windows": {}}
for L in [4.0, 6.0]:
    gh2 = np.array([ghat(2*r, L)**2 for r in rs])   # zeros live at gamma; pairing in gamma-coords: r = gamma/2
    w_zero  = float(np.trapz(gh2*zero_rec, rs))
    w_smooth= float(np.trapz(gh2*smooth, rs))
    w_tot   = float(np.trapz(gh2*dd, rs))
    neg_mask = dd < 0
    w_neg = float(np.trapz((gh2*dd)[neg_mask], rs[neg_mask])) if np.any(neg_mask) else 0.0
    # direct zero side for comparison: 2*sum ghat(gamma)^2 over gammas <= 120
    zs = 2.0*float(sum(ghat(gv, L)**2 for gv in gam if gv <= 2*rs[-1]))
    out["windows"]["L%.0f" % L] = {"pair_zero_part": w_zero, "pair_smooth": w_smooth,
        "pair_total": w_tot, "pair_negative_region": w_neg,
        "direct_zero_side_2sum": zs, "frac_r_negative": float(np.mean(neg_mask))}
    print("L=%.0f  pair(zero)=%.5f pair(smooth)=%.5f pair(total)=%.5f  2*sum ghat(g)^2=%.5f  neg-mass=%.3e  frac(d<0)=%.3f" %
          (L, w_zero, w_smooth, w_tot, zs, w_neg, float(np.mean(neg_mask))), flush=True)
np.savetxt("_out/226_phase_density.txt",
           np.column_stack([rs, dd, zero_rec, smooth]),
           header="r  d_direct  zero_recon(400)  smooth_part")
json.dump(out, open("_out/226_eisenstein_phase_measure.json", "w"), indent=1)
print("226 DONE", flush=True)
