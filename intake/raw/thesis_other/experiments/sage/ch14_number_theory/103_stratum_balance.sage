#!/usr/bin/env sage
# =============================================================================
# 103 (task #3): THE STRATUM-BALANCE DECOMPOSITION — the signed comma
# operator's ratio decomposed EXACTLY into (stratum mass imbalance) x (shape
# decorrelation); the census-derived prediction tested against 101-B's
# anomalous mid-station.
#
# THE IDENTITY (exact, since the Liouville sign IS the parity stratum):
#   K_sgn = K_e - K_o,  K_uns = K_e + K_o,
#   r^2 = (a^2 - 2abc + b^2)/(a^2 + 2abc + b^2),
#   a = ||K_e||, b = ||K_o||, c = cos(K_e, K_o).
# REGISTERED: (i) the identity closes (rail); (ii) a/b tracks the stratum
# WEIGHTED-COUNT balance W_e/W_o (pure slab-census — the 091-derived
# geometry) within the shape tolerance; (iii) 101-B's 2.7x mid-station
# ({2,3,5}@16) traces to (a/b, c) — i.e. composition, not structure. If the
# measured r needs more than (a, b, c) — impossible (exact identity); the
# question is only whether a/b is CENSUS (geometry) or shape-anomalous.
# =============================================================================
import numpy as np, json, os, functools
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")
print("="*74)
print("103: THE STRATUM BALANCE — composition vs structure, decided")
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

def commas(primes, emax):
    logs = np.array([float(np.log(p)) for p in primes])
    mesh = np.meshgrid(*[np.arange(-emax, emax+1)]*len(primes), indexing='ij')
    E = np.stack([m.ravel() for m in mesh], axis=0)
    nz = np.sum(E != 0, axis=0)
    d = np.abs(logs @ E)
    keep = (nz >= 2) & (d < xs[-1]) & (d > 1e-12)
    E = E[:, keep]; d = d[keep]
    par = (np.sum(np.abs(E), axis=0) % 2).astype(int)
    Tmin = np.prod(np.array([float(p) for p in primes])[:, None]
                   ** np.maximum(-E, 0), axis=0)
    return d, par, Tmin

def K_of(d, w, sel):
    idx = np.minimum((d[sel]/dy).astype(int), NX-2)
    rho = np.zeros(NX); np.add.at(rho, idx, w[sel])
    K = np.tensordot(CS, rho, axes=([2], [0]))
    return (K + K.T)/2

def station(primes, emax, mode, Lam=32.0):
    d, par, Tmin = commas(primes, emax)
    w = np.ones(len(d)) if mode == "census" \
        else np.minimum(1.0, 1.0/(Lam*Lam*d*Tmin))
    Ke = K_of(d, w, par == 0); Ko = K_of(d, w, par == 1)
    a = np.linalg.norm(Ke); b = np.linalg.norm(Ko)
    c = float(np.sum(Ke*Ko)/(a*b))
    r_meas = np.linalg.norm(Ke - Ko)/np.linalg.norm(Ke + Ko)
    r_id = np.sqrt((a*a - 2*a*b*c + b*b)/(a*a + 2*a*b*c + b*b))
    We = float(np.sum(w[par == 0])); Wo = float(np.sum(w[par == 1]))
    # census-predicted ratio: assume a/b = We/Wo, same c
    q = We/Wo
    r_cen = np.sqrt((q*q - 2*q*c + 1)/(q*q + 2*q*c + 1))
    return dict(N=int(len(d)), We=We, Wo=Wo, ab=float(a/b), WeWo=q,
                c=c, r_meas=float(r_meas), r_id=float(r_id),
                r_census=float(r_cen))

print("\n mode     S            a/b     We/Wo    cos     r_meas    r_id"
      "      r_census")
res = {}
for mode, sets in [("census", [((2, 3), 40), ((2, 3, 5), 16),
                               ((2, 3, 5, 7), 9)]),
                   ("envel.", [((2, 3), 24), ((2, 3, 5), 13),
                               ((2, 3, 5, 7), 8)])]:
    for primes, emax in sets:
        s = station(primes, emax, "census" if mode == "census" else "env")
        res["%s_%s" % (mode, str(primes))] = s
        print(" %-7s %-12s %.4f  %.4f   %.5f  %.5f   %.5f   %.5f"
              % (mode, str(primes), s['ab'], s['WeWo'], s['c'],
                 s['r_meas'], s['r_id'], s['r_census']))
print("""
[READ] r_id must equal r_meas (exact identity — the rail). The verdict
column is r_census vs r_meas: if the census-balance (We/Wo from pure
slab geometry, 091-derived) reproduces the measured ratio through the
same shape-cosine, the 2.7x mid-station was COMPOSITION — derived
geometry, subtractable; any residual gap = shape-anomaly (structure),
localize in delta-bands.""")
json.dump(res, open(os.path.join(OUT, "103_stratum_balance.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/103_stratum_balance.json]")
