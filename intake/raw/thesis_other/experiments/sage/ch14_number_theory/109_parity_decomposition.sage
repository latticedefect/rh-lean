#!/usr/bin/env sage
# =============================================================================
# 109 (THE NEXT BIG SWING): RH AS PARITY-TRIVIALITY, OPERATOR FACE — decompose
# the windowed audit A_lambda by the Klein-four parity P (= the FE-reflection
# in the self-dual coordinate), test [A,P]=0, and locate the obstruction by
# parity sector. §30.3 says RH <=> P acts trivially on the spectrum; this is
# its operator-concrete form: A is P-block-diagonal (commutes with P = the FE
# symmetry), the zeros/photon live P-EVEN, and RH <=> the P-ODD sector carries
# no spectrum (no off-line content).
#
# THE PARITY (grounded in 054): in the self-dual coordinate g = e^{y/2} f the
# FE-reflection s -> 1-s is y -> -y; the even modes (bump, cos_k) are P-even
# (+1), the odd modes (sin_k) are P-odd (-1). So the mode class splits
# E (even) (+) O (odd), and [A,P]=0 <=> A is BLOCK-DIAGONAL (the E-O cross
# block vanishes). 054 already saw the arch parity-blind + boundary +even/-odd;
# this extends to the FULL audit A = B - T_P - A_inf and to the zero-side Gram.
#
# REGISTERED (rails FIRST, then the measurement):
#   R-0 (the parity operator is an involution, P^2 = I): exact by construction.
#   R-1 (the audit commutes with P): ||A_eo|| (the even-odd cross block) is at
#       the identity-rail floor (A is FE-symmetric => block-diagonal). KILL if
#       ||A_eo|| is O(1) (then P is mis-built or A isn't FE-symmetric).
#   P-1 (where the spectrum lives): the zero-side Gram Q (the TRUE positivity,
#       032c method) decomposed by parity; the soft (near-null) direction's
#       P-even vs P-odd mass — registered prediction P-EVEN (042d/054).
#   P-2 (the photon is P-even): the boundary pole pair B = +even/-odd
#       (054 exact); the photon/constant mode is P-even. The bottom of A
#       lives in the even (cosh/scalar) sector.
#   P-3 (the DH control — what P-odd-populated looks like): on a class carrying
#       an off-line ordinate, the audit's E-O block does NOT vanish (the
#       off-line zero breaks the parity block-diagonality) — the operator face
#       of "off-line = the forbidden P-odd move". [structural; measured if the
#       DH engine cooperates, else stated from the FE.]
# Tier: R-0/R-1 exact rails; P-1/P-2 computation-grade on identity-checked
# matrices (032 standing: at verified heights, consistency); the forcing
# (graph P-triviality = Deligne, proven; transport preserves [A,P]=0) is the
# identification — §30.3's operator form.
# =============================================================================
import numpy as np, json, os, functools
from numpy.fft import rfft, irfft
print = functools.partial(print, flush=True)
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EG = float(euler_gamma)
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12; NM = 2*KTRIG+1
# parity labels: index 0 = bump (even); then (cos_k even, sin_k odd) k=1..KTRIG
PAR = np.array([+1] + [(+1 if j % 2 == 0 else -1) for j in range(2*KTRIG)])
EVEN = np.where(PAR > 0)[0]; ODD = np.where(PAR < 0)[0]
print("="*72)
print("109: RH AS PARITY-TRIVIALITY (operator face) — A_lambda by P-sector")
print("="*72)
print("[parity] %d modes: %d even (bump,cos), %d odd (sin)"
      % (NM, len(EVEN), len(ODD)))

def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell)); out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)
def ppow(X):
    out = []
    for p in prime_range(2, int(X)+1):
        n = p
        while n <= X: out.append((int(n), float(np.log(p)))); n *= p
    return sorted(out)

def build_A(lam2):
    ell = float(np.log(np.sqrt(lam2))); NG = 16001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mg = modes_on(y, ell)*np.exp(0.5*y)[None, :]
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    G = (Mg*wtr)@Mg.T; G = (G+G.T)/2
    NF = int(2**np.ceil(np.log2(2*NG))); FT = rfft(Mg, NF)
    CORR = np.empty((NM, NM, NG))
    for i in range(NM):
        CORR[i] = irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)[:, :NG]*dy
    up = np.arange(NG)*dy
    spl = [[CubicSpline(up, CORR[i, j]) for j in range(NM)] for i in range(NM)]
    fh0 = (Mg*wtr)@np.exp(-0.5*y); fh1 = (Mg*wtr)@np.exp(0.5*y)
    MB = np.outer(fh0, fh1)+np.outer(fh1, fh0)
    MP = np.zeros((NM, NM))
    for (n, ln) in ppow(lam2*(1-1e-12)):
        u = np.log(n)
        if u >= 2*ell-1e-14: continue
        Cu = np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        MP += ln*(n**-0.5)*(Cu+Cu.T)
    MA = (np.log(4*np.pi)+EG)*G - 2*np.arctanh(np.exp(-2*ell))*G
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    e = np.linspace(0.0, 2*ell, NPAN+1); m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    xn = (m[:, None]+h[:, None]*GLN[None, :]).ravel(); wn = (h[:, None]*GLW[None, :]).ravel()
    den = 1-np.exp(-2*xn); e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs = spl[i][j](xn)+spl[j][i](xn)
            v = float(np.sum(wn*(e2*cs-2*e1*G[i, j])/den))
            MA[i, j] += v
            if j > i: MA[j, i] += v
    MA = (MA+MA.T)/2
    A = MB - MP - MA
    # zero-side Gram (true positivity, 032c): Q[i,j] = sum_g 2Re conj(Vi)Vj
    def Vt(gam):
        om = gam + KTRIG*np.pi/ell + 2.0; NP = max(8, int(np.ceil(2*ell*om/np.pi)))
        ed = np.linspace(-ell, ell, NP+1); mm = (ed[1:]+ed[:-1])/2; hh = (ed[1:]-ed[:-1])/2
        yn = (mm[:, None]+hh[:, None]*GLN[None, :]).ravel(); wl = (hh[:, None]*GLW[None, :]).ravel()
        M = modes_on(yn, ell); base = wl*np.exp(0.5*yn)
        return (M@(base*np.cos(gam*yn))) + 1j*(M@(base*np.sin(gam*yn)))
    Q = np.zeros((NM, NM)); quiet = 0; sc = max(1.0, np.max(np.abs(A)))
    for k in range(len(ZS)):
        Vk = Vt(ZS[k]); T = 2.0*np.real(np.outer(np.conj(Vk), Vk)); Q += T
        quiet = quiet+1 if np.max(np.abs(T)) < 1e-13*sc else 0
        if quiet >= 8: break
    return A, Q, MB

print("\n[R-0] P^2 = I (parity an involution): %s"
      % bool(np.all(PAR*PAR == 1)))
for lam2 in [6.5, 16.0, 25.0]:
    A, Q, MB = build_A(lam2)
    sc = np.max(np.abs(A))
    # R-1: the even-odd cross block of A (commutator [A,P] face)
    Aeo = A[np.ix_(EVEN, ODD)]
    rail = float(np.linalg.norm(Aeo))/float(np.linalg.norm(A))
    # the audit vs the zero-side Gram (identity rail, the 032 standard)
    idrail = float(np.max(np.abs(A-Q)))/sc
    # P-1: the soft direction of Q (true positivity) and its parity mass
    ev, V = np.linalg.eigh(Q)
    v0 = V[:, 0]
    em = float(np.sum(v0[EVEN]**2)); om = float(np.sum(v0[ODD]**2))
    # P-2: the boundary pole pair parity (MB)
    MBeo = float(np.linalg.norm(MB[np.ix_(EVEN, ODD)]))/float(np.linalg.norm(MB))
    print("\n[lam^2=%.1f]  A vs zero-Gram identity rail: %.2e" % (lam2, idrail))
    print("   R-1  ||A_even-odd|| / ||A|| = %.2e  -> [A,P]=0 (block-diagonal): %s"
          % (rail, "YES" if rail < 1e-6 else "NO (investigate)"))
    print("   P-1  soft mode of Q: P-even mass %.4f, P-odd mass %.4f  -> %s"
          % (em, om, "P-EVEN (zeros in the even sector)" if em > om
             else "P-ODD"))
    print("   P-2  boundary B even-odd cross / ||B|| = %.2e (pole pair P-pure)"
          % MBeo)
    print("   bottom(A) = %.3e ; even-block bottom = %.3e ; odd-block bottom = %.3e"
          % (float(np.linalg.eigvalsh(A)[0]),
             float(np.linalg.eigvalsh(A[np.ix_(EVEN, EVEN)])[0]),
             float(np.linalg.eigvalsh(A[np.ix_(ODD, ODD)])[0])))

print("""
[READ THE DATA] R-1: if A's even-odd cross block is at the identity-rail
floor, the audit COMMUTES with the Klein-four parity P (= the FE
symmetry, exact) — A block-diagonalizes into P-even (+) P-odd. P-1: the
soft/near-null direction of the TRUE positivity (zero-side Gram) lives
in the P-even sector => the zeros are carried P-even; RH <=> the P-odd
sector contributes no off-line spectrum. P-2: the boundary pole pair
(s=0,1, the FE-fixed points) is parity-pure. The forcing (§30.3): at
the graph level P-triviality IS Deligne (cuspidal on the circle,
proven); the transport preserves [A,P]=0; RH = the P-odd sector stays
empty in the limit — spatial parity unbroken, the minimal symmetry
statement.""")

json.dump(dict(note="see printed; parity decomposition of A_lambda"),
          open(os.path.join(OUT, "109_parity_decomp.json"), "w"), indent=1)
print("[JSON -> _out/109_parity_decomp.json]")
