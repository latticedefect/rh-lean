# Parts A and C. Usage: python3 le_gauss.py p  -> gauss_<p>.json, prints the tables.
# A: zero counts N(T) (strip 0<Re s<2 from ../forward_zeros/zeros_<p>.json; zeros with Re s < -0.98 from dual_<p>.json)
#    against N_sm(T; C) = (1/pi)[T log(sqrt C/2pi) + Im log Gamma(1+iT)]  (Gamma(s) = Gamma_C up to 2(2pi)^-s, centre 1),
#    and C_eff(T) solving N(T) = N_sm(T; C_eff).
# C: Gaussian h(t) = exp(-t^2/2 s^2), centre c, H(s) = h((s-c)/i). Zero side sum_rho H(rho) over the found zeros;
#    prime side A_S + C_S + A_D + I_3 (derivation in RESULTS.md):
#      A_S = (1/2pi) int h [log X + Re psi(c + i t)],  A_D = (1/2pi) int h [log X + Re psi(2 - c + i t)],  X = sqrt p/2pi
#      C_S = -(1/2pi) sum_{n<=NMAX} c_S(n) n^-c hhat(log n),  hhat(x) = s sqrt(2pi) e^{-s^2 x^2/2}
#      I_3 = (1/2 pi i) int_{Re w = 3} H(2-w) P_D'/P_D(w) dw,  P_D'/P_D = -Lambda_S'/Lambda_S(2-w) - log X - psi(w) (QR)
#    which equals the sum over zeros with Re rho > -1. I_3 = -log N0 hhat(0)/2pi + J (J: the remainder R of P_D).
import sys, os, math, json, time
from le_common import *
from scipy.special import digamma, loggamma
p = int(sys.argv[1]); T0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - T0), *a, flush=True)
d = load(p, "eta"); S = d["S"]; D = d["D"]; N = d["N"]; NMAX = d["NMAX"]; n0 = int(np.nonzero(D)[0][0])
X = math.sqrt(p) / (2 * math.pi); LX = math.log(X)
strip, far, triv = zeros_level(p)
allz = strip + far
out = dict(p=p, N=N, N0=n0, n_strip=len(strip), far=[[z.real, z.imag] for z in far])
log("zeros: strip list %d (Re in [%.3f, %.3f]), Re s < -0.98: %d %s" % (len(strip), min(z.real for z in strip), max(z.real for z in strip), len(far), ["%.4f%+.4fi" % (z.real, z.imag) for z in far]))
# ---- A
def Nsm(T, C): return (T * math.log(math.sqrt(C) / (2 * math.pi)) + loggamma(1 + 1j * T).imag) / math.pi
def Ceff(T, n): return (2 * math.pi) ** 2 * math.exp(2 * (math.pi * n - loggamma(1 + 1j * T).imag) / T)
rowsA = []
for T in (10, 20, 30, 40):
    ns = sum(1 for z in strip if 0 < z.real < 2 and 0 < z.imag <= T)
    na = sum(1 for z in allz if 0 < z.imag <= T)
    nt = sum(1 for z in triv if 0 < z.real < 2 and 0 < z.imag <= T)
    r = dict(T=T, eta_strip=ns, eta_all=na, triv=nt, sm108=Nsm(T, 108), smpN0=Nsm(T, p / n0), smp=Nsm(T, p),
             Ceff_eta_strip=Ceff(T, ns), Ceff_eta_all=Ceff(T, na), Ceff_triv=Ceff(T, nt))
    rowsA.append(r)
    log("A T=%d: eta strip %d, eta all found %d, triv %d | N_sm(108) %.2f, N_sm(p/N0) %.2f, N_sm(p) %.2f | C_eff eta strip %.1f, eta all %.1f, triv %.0f (p = %d)"
        % (T, ns, na, nt, r["sm108"], r["smpN0"], r["smp"], r["Ceff_eta_strip"], r["Ceff_eta_all"], r["Ceff_triv"], p))
out["A"] = rowsA
# ---- C
cS = logderiv_coeffs(S)                       # = Lambda_eta(n) for n < N (checked below)
ae = a_eta(NMAX); cE = logderiv_coeffs(ae)    # L(eta)'s own von Mangoldt coefficients, all n <= NMAX
win_dev = float(np.max(np.abs(cS[1:N] - cE[1:N])))
log("c_S = Lambda_eta on the window n < N: max |diff| = %.1e; first n with c_S != Lambda_eta: %s" % (
    win_dev, int(np.nonzero(np.abs(cS - cE) > 1e-9)[0][0]) if np.any(np.abs(cS - cE) > 1e-9) else None))
out["cS_window_dev"] = win_dev
ns = np.arange(1, NMAX + 1); lns = np.log(ns)
QRS = {}
def qr(t):
    k = min(int(abs(t) // 10), 4)
    if k not in QRS: QRS[k] = QR(d, band_alpha(10.0 * (k + 1)), tmax=10.0 * (k + 1) + 2)
    return QRS[k]
def PDlogd(w):           # P_D'/P_D(w), Re w = 3, via Lambda_S at 2 - w
    s = 2 - w; o = np.zeros(len(w), complex)
    for i, ss in enumerate(s):
        sc = ss if ss.imag >= 0 else ss.conjugate()
        L0, L1 = qr(sc.imag).lam_d([sc]); v = L1[0] / L0[0]
        if ss.imag < 0: v = v.conjugate()
        o[i] = -v
    return o - LX - digamma(w)
Zeta = lfun_zeros_eta()
res = []
for c in (0.5, 1.0):
    for sg in (0.25, 0.5, 1.0):
        H = lambda s: np.exp((s - c) ** 2 / (2 * sg * sg))
        h = lambda t: np.exp(-t * t / (2 * sg * sg))
        hhat = lambda x: sg * math.sqrt(2 * math.pi) * np.exp(-sg * sg * x * x / 2)
        tt = np.linspace(-14 * sg, 14 * sg, 40001); dt = tt[1] - tt[0]
        A_S = float(np.sum(h(tt) * (LX + digamma(c + 1j * tt).real)) * dt / (2 * math.pi))
        A_D = float(np.sum(h(tt) * (LX + digamma(2 - c + 1j * tt).real)) * dt / (2 * math.pi))
        termS = cS[1:] * ns ** (-c) * hhat(lns) / (2 * math.pi)
        C_S = -float(np.sum(termS)); tailS = float(np.sum(np.abs(termS[NMAX // 2:])))
        # I_3 on Re w = 3: |H(2 - w)| = exp(((1 + c)^2 - tau^2)/2 sg^2)
        tm = math.sqrt((0.99 + c) ** 2 + 2 * sg * sg * 40)
        tau = np.linspace(-tm, tm, 4001); w = 2.99 + 1j * tau
        G = PDlogd(w); integrand = H(2 - w) * G
        I3 = float((np.sum(integrand) * (tau[1] - tau[0]) / (2 * math.pi)).real)
        lead = -math.log(n0) * hhat(0) / (2 * math.pi); J = I3 - lead
        Zin = float(sum(2 * H(z).real for z in strip if z.real > -0.99))
        Zfar = float(sum(2 * H(z).real for z in far if z.real <= -0.99))
        prime = A_S + C_S + A_D + I3
        # L(eta) own explicit formula (centre 1/2 only)
        arch108 = float(np.sum(h(tt) * (math.log(108 / (4 * math.pi ** 2)) + 2 * digamma(0.5 + 1j * tt).real)) * dt / (2 * math.pi))
        termE = cE[1:] * ns ** (-c) * hhat(lns) / (2 * math.pi); combE1 = float(np.sum(termE))
        Zeta_side = float(2 * np.sum(h(Zeta))) if c == 0.5 else float("nan")
        gcorr = float(np.sum(h(tt) * (digamma(2 - c + 1j * tt).real - digamma(c + 1j * tt).real)) * dt / (2 * math.pi)) if c == 0.5 else float("nan")
        r = dict(c=c, sigma=sg, zero_side_inner=Zin, zero_side_far=Zfar, A_S=A_S, A_D=A_D, arch_p=A_S + A_D, C_S=C_S, tail_S=tailS,
                 I3=I3, lead=lead, J=J, prime_side=prime, residual=Zin - prime, combD_rem=-(J + Zfar), comb_S=-C_S,
                 comb_eta_1sided=combE1, arch108=arch108, gamma_corr=gcorr,
                 archp_minus_lead_minus_arch108=(A_S + A_D + lead - arch108),
                 Leta_zero_side=Zeta_side, Leta_prime_side=arch108 - 2 * combE1,
                 level_minus_Leta_zero_side=(Zin + Zfar - Zeta_side))
        res.append(r)
        log("C c=%.1f sigma=%.2f: zero side (Re rho>-1) %.6f | prime side %.6f [A_S %.4f A_D %.4f C_S %.4f (tail %.1e) I3 %.4f = lead %.4f + J %.4f] | residual %.2e | far-zero part %.3e"
            % (c, sg, Zin, prime, A_S, A_D, C_S, tailS, I3, lead, J, Zin - prime, Zfar))
        if c == 0.5:
            log("     arch_p - comb_D^lead - arch_108 = %.5f (Gamma corr %.5f + log(p/108N0) hhat0/2pi %.5f); comb_S %.5f vs comb_eta(1-sided) %.5f, 2-sided %.5f; comb_D^rem %.5f; "
                "L(eta): zeros %.6f vs arch108 - 2comb %.6f; level zero side - L(eta) zero side %.4f"
                % (A_S + A_D + lead - arch108, gcorr, math.log(p / (108 * n0)) * hhat(0) / (2 * math.pi), -C_S, combE1, 2 * combE1, -(J + Zfar), Zeta_side, arch108 - 2 * combE1, Zin + Zfar - Zeta_side))
out["C"] = res
json.dump(out, open("gauss_%d.json" % p, "w"), indent=1)
log("done")
