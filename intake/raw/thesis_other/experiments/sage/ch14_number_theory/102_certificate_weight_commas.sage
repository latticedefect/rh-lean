#!/usr/bin/env sage
# =============================================================================
# 102 (task #2, directly-RH): THE CERTIFICATE-WEIGHT COMMA OPERATOR — 101-B
# upgraded from census weights to the certificate's own: per-comma Thm-15.7
# finite-Lambda envelope min(1, 1/(Lambda^2 delta T_min)) with the ladder
# floor T_min = prod p^{max(-e_p,0)}, Liouville signs, at a Lambda-ladder,
# with per-parity-stratum readouts (task #3's question folded in).
#
# WHAT THIS TESTS (Conjecture Lambda's dangerous half, certificate-grade):
#   K(S, Lambda) = SUM_commas lambda(n) * min(1, 1/(Lambda^2 delta T_min))
#                  * C_sym(delta)
#   on the windowed class. Readouts:
#   (a) ||K_signed||/||K_unsigned|| per (S, Lambda) vs 1/sqrt(N_eff)
#       (N_eff = envelope-weighted population) — the cancellation at
#       certificate weights;
#   (b) PER-PARITY-STRATUM ratios (omega = sum|e| even vs odd) — if 101-B's
#       2.7x mid-station was stratum imbalance, the strata are clean and the
#       mix explains it (task #3's measurement);
#   (c) the operator telescope: ||K_signed(Lambda)|| collapse rate at fixed
#       S vs the proven per-comma Lambda^{-2} envelope — FASTER = sign-
#       cancellation bonus (the certificate's extra margin), EQUAL =
#       envelope-dominated, SLOWER = impossible (kill/bug);
#   (d) cross-check vs 091-W's scalar E-product collapse (x11 per two
#       octaves ~ Lambda^{-1.73}).
# REGISTERED BRANCHES: lattice/RH-grade (sub-sqrt(N) signed ratios at every
# (S, Lambda), strata clean); persistence (a ratio floor above sqrt(N) that
# does not improve with N or Lambda) = the anti-RH direction with a number.
# Honest scope: |S| <= 4, exponent caps disclosed, one class; weights are
# the Thm-15.7 ENVELOPE (upper bounds, not exact residuals — certificate-
# grade means the certificate's own bounding function, disclosed); 032
# standing: consistency, never proof.
# =============================================================================
import numpy as np, json, os, functools
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("102: THE CERTIFICATE-WEIGHT COMMA OPERATOR (task #2, directly-RH)")
print("="*74)

KTRIG = 8
lam2 = 6.5; ell = float(np.log(np.sqrt(lam2)))
NM = 2*KTRIG + 1
NY = 8192
y = np.linspace(-ell, ell, NY, endpoint=False); dy = y[1] - y[0]

def modes_on(yv):
    t = yv/ell
    bu = np.where(np.abs(t) < 1.0,
                  np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*yv/ell))
        out.append(bu*np.sin(k*np.pi*yv/ell))
    return np.array(out)

Mo = modes_on(y)*np.exp(0.5*y)
F = np.fft.rfft(Mo, 2*NY, axis=1)
NX = NY; xs = np.arange(NX)*dy
CS = np.zeros((NM, NM, NX))
for i in range(NM):
    Ci = np.fft.irfft(np.conj(F[i:i+1, :])*F, 2*NY, axis=1)[:, :NX]*dy
    CS[i, :, :] = Ci
CS = CS + np.transpose(CS, (1, 0, 2))

def comma_set(primes, emax):
    logs = np.array([float(np.log(p)) for p in primes])
    rng = [np.arange(-emax, emax+1) for _ in primes]
    mesh = np.meshgrid(*rng, indexing='ij')
    E = np.stack([m.ravel() for m in mesh], axis=0)      # (np, Ncand)
    nz = np.sum(E != 0, axis=0)
    d = np.abs(logs @ E)
    keep = (nz >= 2) & (d < xs[-1]) & (d > 1e-12)
    E = E[:, keep]; d = d[keep]
    absE = np.abs(E)
    sgn = (-1.0)**np.sum(absE, axis=0)                   # Liouville lambda(n)
    par = (np.sum(absE, axis=0) % 2).astype(int)         # 0 even, 1 odd
    Tmin = np.prod(np.array([float(p) for p in primes])[:, None]
                   ** np.maximum(-E, 0), axis=0)
    return d, sgn, par, Tmin

def build_K(d, w, idx_sel):
    idx = np.minimum((d[idx_sel]/dy).astype(int), NX-2)
    rho = np.zeros(NX)
    np.add.at(rho, idx, w[idx_sel])
    K = np.tensordot(CS, rho, axes=([2], [0]))
    return (K + K.T)/2

LADDER = [8.0, 16.0, 32.0, 64.0]
SETS = [((2, 3), 24), ((2, 3, 5), 13), ((2, 3, 5, 7), 8)]
res = {}
print("\n  S            Lam   N_eff    ||sgn||/||uns||  1/sqrt(Neff)"
      "   r_even    r_odd     ||K_sgn||")
for primes, emax in SETS:
    d, sgn, par, Tmin = comma_set(primes, emax)
    N = len(d)
    norms = []
    for Lam in LADDER:
        env = np.minimum(1.0, 1.0/(Lam*Lam*d*Tmin))
        Neff = float(np.sum(env)**2/np.sum(env*env))     # participation
        allsel = np.ones(N, dtype=bool)
        Ks = build_K(d, sgn*env, allsel)
        Ku = build_K(d, env, allsel)
        ratio = float(np.linalg.norm(Ks)/max(np.linalg.norm(Ku), 1e-300))
        rstr = []
        for pv in [0, 1]:
            sel = (par == pv)
            Kse = build_K(d, sgn*env, sel); Kue = build_K(d, env, sel)
            rstr.append(float(np.linalg.norm(Kse) /
                              max(np.linalg.norm(Kue), 1e-300)))
        norms.append(float(np.linalg.norm(Ks)))
        res["%s_L%g" % (str(primes), Lam)] = dict(
            N=int(N), Neff=Neff, ratio=ratio, r_even=rstr[0], r_odd=rstr[1],
            norm_sgn=norms[-1])
        print("  %-12s %4g  %7.1f     %.5f         %.5f      %.5f   %.5f"
              "   %.3e" % (str(primes), Lam, Neff, ratio,
                           1.0/np.sqrt(Neff), rstr[0], rstr[1], norms[-1]))
    # (c) the operator telescope rate at fixed S
    lr = np.polyfit(np.log(LADDER), np.log(norms), 1)[0]
    res["%s_telescope" % str(primes)] = float(lr)
    print("    -> telescope rate ||K_sgn(Lam)|| ~ Lam^%.2f  (envelope -2;"
          " 091-W scalar ~ -1.73)" % lr)

print("""
[READ THE DATA] (a) the signed/unsigned ratios at certificate weights
per (S, Lambda) vs 1/sqrt(N_eff); (b) the parity strata separately —
if both strata are clean and the mixed ratio sits between them, 101-B's
mid-station excess was composition, not structure (task #3's answer in
the data); (c) the telescope rate vs the proven envelope -2: faster =
the signs add margin ON TOP of the proven per-comma protection —
the certificate's bonus, measured.""")

json.dump(res, open(os.path.join(OUT, "102_certificate_commas.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/102_certificate_commas.json]")
