# fl_law.py -- the derived front law in closed form, per level, against the measured Lambda+ fronts and the record's formulas.
# rho(t) = 2|C| |K_{it}(2X)| / (|Phi(1+it)| phi'(t))  (first-order displacement of a Lambda+ zero at height t, D1 + D2);
# rho_G(t): the same with the uniform asymptotic |K_{it}(2X)| e^{pi t/2} ~ sqrt(pi/2) (4X^2 - t^2)^{-1/4} e^{-2X G(t/2X)},
# G(u) = sqrt(1-u^2) - u arccos u, |Gamma(1+it)| = sqrt(pi t/sinh(pi t)); rho_typ: rho_G with |L(eta,1+it)| -> 1.
# Front t_*(delta) = first t with rho >= delta (continuous envelope). -> law.json, law.log
import sys, json, math; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp
from scipy.interpolate import CubicSpline
from scipy.special import loggamma
import fl_common as F
LEV = (5003, 10007, 20021, 50021, 100019)
out = {}; log = open("law.log", "w")
def say(s): print(s); log.write(s + "\n")
L = F.leta(); tt = L["t"]; L1 = L["L1"]
for p in LEV:
    M = json.load(open("main_%d.json" % p)); C = M["C"]; X = M["X"]; twoX = 2 * X
    tg = np.arange(0.05, 40.3, 0.05)
    _, Ph = F.phi_line(p)
    ph = np.unwrap(np.angle(Ph * np.exp(-np.real(loggamma(1 + 1j * tt)))))
    vel = CubicSpline(tt, ph)(tg, 1)
    absPhi = CubicSpline(tt, np.abs(Ph) * np.exp(-np.real(loggamma(1 + 1j * tt))))(tg) * np.exp(np.real(loggamma(1 + 1j * tg)))
    absL = CubicSpline(tt, np.abs(L1))(tg)
    with mp.workdps(30):
        K = np.array([float(abs(mp.besselk(mp.mpc(0, t), twoX))) for t in tg])
    rho = 2 * abs(C) * K / (absPhi * vel)
    u = np.minimum(tg / twoX, 1 - 1e-12)
    G = np.sqrt(1 - u * u) - u * np.arccos(u)
    gam = np.sqrt(np.pi * tg / np.sinh(np.pi * tg))
    Kas = np.sqrt(np.pi / 2) * (twoX ** 2 - tg ** 2) ** -0.25 * np.exp(-twoX * G - np.pi * tg / 2)
    denom_typ = 6 * gam * (math.sqrt(p) / (2 * math.pi))
    rhoG = np.where(tg < twoX * 0.98, 2 * abs(C) * Kas / (denom_typ * absL * vel), np.nan)
    rhoT = np.where(tg < twoX * 0.98, 2 * abs(C) * Kas / (denom_typ * 1.0 * np.log(math.sqrt(p) * tg / (2 * math.pi) + math.e)), np.nan)
    rec = dict(C=C, X=X, twoX=twoX, reg=8 * math.sqrt(p) / 108)
    for dl in (1e-8, 1e-6, 1e-4, 1e-3):
        def first(r):
            b = np.nonzero(np.nan_to_num(r, nan=-1) >= dl)[0]; return float(tg[b[0]]) if len(b) else None
        meas = M["sectors"]["plus"]["fronts"]["%g" % dl]["measured"]
        rec["%g" % dl] = dict(measured=meas, envelope=first(rho), uniform=first(rhoG), typical=first(rhoT))
        say("p=%6d delta=%g: measured Lambda+ front %s | envelope (exact K) %s | uniform asymptotic %s | |L|->1 %s | 2X %.2f | 8sqrt(p)/108 %.2f"
            % (p, dl, meas, first(rho), first(rhoG), first(rhoT), twoX, rec["reg"]))
    # saturation level just above 2X and the maximum of rho
    m = (tg > twoX) & (tg < twoX + 4)
    rec["rho_max_below_2X"] = float(np.max(rho[tg < twoX])); rec["rho_median_2X_2X+4"] = float(np.median(rho[m])) if m.any() else None
    say("p=%6d: max rho below 2X %.2e; median rho on (2X, 2X+4) %s" % (p, rec["rho_max_below_2X"], ("%.2e" % rec["rho_median_2X_2X+4"]) if m.any() else "-"))
    out[p] = rec
json.dump(out, open("law.json", "w"), indent=1)
