"""
309c: does receipt 309's negative eigenvalue survive a quadrature audit?  2026-09-11

309 gave lam_min(A) < 0 at x = 2, i.e. a genuine window with weilForm < 0 -- which would
refute RH, so it is treated as my error.  309b was killed: it nested numerical_integral
inside an outer numerical_integral with an mpmath call per evaluation (the "quad inside
every term" design error already registered against script 94 in proof.md).

Here everything is precomputed grids, and the decisive diagnostic is PARSEVAL:

    (1/pi) int_0^inf ghat(tau)^2 dtau  ==  int g(w)^2 dw     (exact, for even g)

If Parseval fails on the basis functions, the tau-quadrature/truncation is the bug and
309's negative is an artifact.  If Parseval holds to high precision, the negative is
something else and must be chased further.

Also: A_00 against receipt 307's independently computed bump value 0.0033219973 at x = 2,
and a TAUMAX sweep of lam_min with k(tau) interpolated from a precomputed grid.

Outputs: _out/309c_parseval_and_form_validation.jsonl
"""

import json, os, sys
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 20

OUT = "_out/309c_parseval_and_form_validation.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple, np.ndarray)): return [_san(y) for y in list(v)]
    if isinstance(v, (bool, np.bool_)): return bool(v)
    if isinstance(v, np.integer): return int(v)
    if isinstance(v, np.floating): return float(v)
    if isinstance(v, (int, float, str)) or v is None: return v
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()
def say(s): print(s, flush=True)

LOGPI = float(np.log(np.pi))

# --- k(tau) on a precomputed grid: dense near 0, log-spaced far out, then interpolate
say("building k(tau) reference grid ...")
kg = np.concatenate([np.linspace(1e-9, 50.0, 1200), np.geomspace(50.0, 2.0e5, 1400)[1:]])
kv_ref = np.array([float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI for t in kg])
say("  %d nodes; k(0)=%.6f  k(50)=%.6f  k(2e5)=%.6f" % (len(kg), kv_ref[0],
    np.interp(50.0, kg, kv_ref), kv_ref[-1]))
def kfun(t): return np.interp(t, kg, kv_ref)

def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0

x = 2.0
L = float(np.log(x) / 2)
N = 6
say("\nx = %s   L = %.8f   N = %d   basis peaks at j*pi/L = j*%.4f" % (x, L, N, np.pi / L))

# --- w grid (Simpson) at a resolution different from 309's 3001
NW = 8001
w = np.linspace(-L, L, NW)
hw = w[1] - w[0]
sw = np.ones(NW); sw[1:-1:2] = 4.0; sw[2:-1:2] = 2.0; sw *= hw / 3.0   # Simpson weights
with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
    r = (w / L) ** 2
    b = np.where(r < 1.0, np.exp(1.0 - 1.0 / np.maximum(1.0 - r, 1e-300)), 0.0)
b[0] = 0.0; b[-1] = 0.0
PHI = np.array([b * np.cos(j * np.pi * w / L) for j in range(N)])
m = PHI @ (np.exp(-w / 2) * sw)

# --- tau grid: composite, out to 2e5, Simpson on each piece
TG = np.linspace(1e-9, 600.0, 60001)
_ht = TG[1] - TG[0]
dT = np.ones(len(TG)); dT[1:-1:2] = 4.0; dT[2:-1:2] = 2.0; dT *= _ht / 3.0
KT = kfun(TG)
say("tau grid: %d nodes to %.1f (Parseval below validates this truncation)" % (len(TG), TG[-1]))
PHIw = PHI.T * sw[:, None]                             # (NW, N)
PH = np.empty((len(TG), N))
CH = 4000
for a in range(0, len(TG), CH):
    bnd = min(a + CH, len(TG))
    PH[a:bnd] = np.cos(np.outer(TG[a:bnd], w)) @ PHIw
say("phihat computed (chunked).")

# ------------------------------------------------------ PARSEVAL, the decisive check
say("\nPARSEVAL:  (1/pi) int_0^inf ghat^2 dtau   vs   int g^2 dw")
say("   %-4s %-22s %-22s %-14s" % ("j", "(1/pi) int ghat^2", "int phi_j^2", "rel err"))
ok = True
for j in range(N):
    lhs = float(np.sum(PH[:, j] ** 2 * dT) / np.pi)
    rhs = float(np.sum(PHI[j] ** 2 * sw))
    rel = abs(lhs - rhs) / abs(rhs)
    ok = ok and rel < 1e-6
    say("   %-4d %-22.14f %-22.14f %-14.3e" % (j, lhs, rhs, rel))
    row({"part": "parseval", "x": x, "j": j, "lhs": lhs, "rhs": rhs, "rel_err": rel})
say("   Parseval holds to <1e-6 for all basis functions: %s" % ok)
row({"part": "parseval_summary", "all_ok": bool(ok)})

# ------------------------------------------------------------- A, and the TAUMAX sweep
P = np.zeros((N, N))
for n in range(2, int(np.floor(x)) + 1):
    lam = vonmangoldt(n)
    if lam == 0.0: continue
    t = float(np.log(n))
    SH = np.array([np.interp(w + t, w, PHI[i], left=0.0, right=0.0) for i in range(N)])
    P += (lam / np.sqrt(n)) * (PHI @ (SH.T * sw[:, None]))
P = 0.5 * (P + P.T)

say("\nTAUMAX sweep of the K block and lam_min(A):")
say("   %-11s %-20s %-20s %-16s %-7s" % ("TAUMAX", "K_00", "A_00", "lam_min(A)", "n_neg"))
store = {}
for TM in [100.0, 200.0, 400.0, 600.0]:
    idx = int(np.searchsorted(TG, TM))
    if idx % 2 == 0: idx -= 1          # Simpson needs an odd node count
    dTs = np.ones(idx); dTs[1:-1:2] = 4.0; dTs[2:-1:2] = 2.0; dTs *= _ht / 3.0
    Wt = KT[:idx] * dTs / np.pi
    K = (PH[:idx] * Wt[:, None]).T @ PH[:idx]
    A = 2 * np.outer(m, m) + K - 2 * P
    A = 0.5 * (A + A.T)
    ev, V = np.linalg.eigh(A)
    store[TM] = (A, ev, V, K)
    say("   %-11.1e %-20.12f %-20.12f %-16.8e %-7d"
        % (TM, K[0, 0], A[0, 0], ev[0], int((ev < 0).sum())))
    row({"part": "taumax", "TAUMAX": TM, "K00": float(K[0,0]), "A00": float(A[0,0]),
         "lam_min": float(ev[0]), "n_neg": int((ev < 0).sum()),
         "eigs": [float(e) for e in ev]})

A, ev, V, K = store[600.0]
say("\nA_00 = %.12f      receipt 307 bump weilForm at x=2 = 0.0033219973" % A[0, 0])
say("rel err vs 307: %.3e" % (abs(A[0,0] - 0.0033219973) / 0.0033219973))
row({"part": "A00_check", "A00": float(A[0,0]), "ref_307": 0.0033219973,
     "rel_err": abs(float(A[0,0]) - 0.0033219973) / 0.0033219973})

c = V[:, 0]
say("\nlam_min eigenvector c = %s" % np.array2string(c, precision=6))
say("  W(c) = c^T A c = %.10e" % float(c @ A @ c))
say("  term split on c:  pole = %.10f   arch = %.10f   -2*comb = %.10f"
    % (2 * float(c @ np.outer(m, m) @ c), float(c @ K @ c), -2 * float(c @ P @ c)))
row({"part": "eigvec", "c": [float(z) for z in c], "W": float(c @ A @ c),
     "pole": 2 * float(c @ np.outer(m, m) @ c), "arch": float(c @ K @ c),
     "comb": -2 * float(c @ P @ c)})

# the tail mass the truncation would have dropped
for TT in [100.0, 200.0, 400.0]:
    tail = float(np.sum((PH[TG > TT][:, 0] ** 2) * (KT * dT / np.pi)[TG > TT]))
    tailN = float(np.sum((PH[TG > TT][:, N-1] ** 2) * (KT * dT / np.pi)[TG > TT]))
    say("arch tail beyond tau=%.0f :  phi_0 %.4e   phi_%d %.4e   (K_00=%.8f)"
        % (TT, tail, N-1, tailN, K[0,0]))
    row({"part": "tail", "beyond": TT, "tail_phi0": tail, "tail_phiN": tailN})
fh.close()
say("\nwrote " + OUT)
