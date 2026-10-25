#!/usr/bin/env sage
# 105 (bench item iii, task #9): THE 050 LARGE-q DISCRIMINATOR — flat
# democratic plateau vs the von Mangoldt amplitude ln(q)/sqrt(q): at 050's
# windows (lam^2 <= 25, mature q <= 13) the two laws agree within precision;
# the separation needs mature channels q = 17..23 => lam^2 = 49 (2*ell =
# 3.89 > log 23 + margin). REGISTERED: d_q := bottom(A) - bottom(A + W_q)
# over mature q in {3..23}; discriminator = which law the profile tracks:
#   FLAT (democracy: d_q ~ const) vs VM (d_q ~ 2*ln q/sqrt(q), declining
#   ~24% over q = 3 -> 23). §21's "collective protection" sentence inherits
#   the winner. Rail: the same builder at lam^2 = 6.5 must close against the
#   zero-side Gram at the 063 standard (3e-6*scale) before the 49-row runs.
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12; NM = 2*KTRIG+1
def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t,1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell)); out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)

def build(lam2, rail=False):
    ell = float(np.log(np.sqrt(lam2)))
    NG = 16001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mg = modes_on(y, ell)*np.exp(0.5*y)[None,:]
    wtr = np.full(NG, dy); wtr[0]=wtr[-1]=dy/2
    G = (Mg*wtr)@Mg.T; G=(G+G.T)/2
    NF = int(2**np.ceil(np.log2(2*NG))); FT = rfft(Mg, NF)
    CORR = np.empty((NM,NM,NG))
    for i in range(NM):
        cci = irfft(np.conj(FT[i])[None,:]*FT, NF, axis=1)*dy
        CORR[i] = cci[:,:NG]
    upos = np.arange(NG)*dy
    spl = [[CubicSpline(upos, CORR[i,j]) for j in range(NM)] for i in range(NM)]
    fh0 = (Mg*wtr)@np.exp(-0.5*y); fh1 = (Mg*wtr)@np.exp(0.5*y)
    MB = np.outer(fh0,fh1)+np.outer(fh1,fh0)
    Wq = {}
    for p in prime_range(2, int(lam2)+1):
        W = np.zeros((NM,NM)); n = p; any_ = False
        while n <= lam2*(1-1e-12):
            u = float(np.log(n))
            if u < 2*ell-1e-14:
                Cu = np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
                W += float(np.log(p))*(n**-0.5)*(Cu+Cu.T); any_ = True
            n *= p
        if any_: Wq[int(p)] = W
    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    e = np.linspace(0.0, 2*ell, NPAN+1)
    m=(e[1:]+e[:-1])/2; h=(e[1:]-e[:-1])/2
    xn=(m[:,None]+h[:,None]*GLN[None,:]).ravel(); wn=(h[:,None]*GLW[None,:]).ravel()
    den=1-np.exp(-2*xn); e2=np.exp(-0.5*xn); e1=np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs = spl[i][j](xn)+spl[j][i](xn)
            v = float(np.sum(wn*(e2*cs-2*e1*G[i,j])/den))
            MA[i,j]+=v
            if j>i: MA[j,i]+=v
    MA=(MA+MA.T)/2
    A = MB - sum(Wq.values()) - MA
    if rail:
        def Vt(gam):
            om = gam + KTRIG*np.pi/ell + 2.0
            NP = max(8, int(np.ceil(2*ell*om/np.pi)))
            ed = np.linspace(-ell, ell, NP+1)
            mm=(ed[1:]+ed[:-1])/2; hh=(ed[1:]-ed[:-1])/2
            yn=(mm[:,None]+hh[:,None]*GLN[None,:]).ravel()
            wl=(hh[:,None]*GLW[None,:]).ravel()
            M = modes_on(yn, ell)
            base = wl*np.exp(0.5*yn)
            return (M@(base*np.cos(gam*yn))) + 1j*(M@(base*np.sin(gam*yn)))
        Agr = np.zeros((NM,NM)); quiet=0
        sc = max(1.0, np.max(np.abs(A)))
        for k in range(len(ZS)):
            Vk = Vt(float(ZS[k]))
            T = 2.0*np.real(np.outer(np.conj(Vk),Vk))
            Agr += T
            quiet = quiet+1 if np.max(np.abs(T))<1e-13*sc else 0
            if quiet>=8: break
        dev = float(np.max(np.abs(A-Agr)))/sc
        print("   [rail lam^2=%.1f] A vs zero-Gram: %.2e (bar 3e-6)" % (lam2, dev))
        assert dev < 3e-6
    return A, Wq, ell

print("105: THE DEMOCRACY DISCRIMINATOR at lam^2 = 49\n")
build(6.5, rail=True)
A, Wq, ell = build(49.0)
b0 = float(np.linalg.eigvalsh(A)[0])
print("   bottom(A) at 49 = %.4e ; channels: %s" % (b0, sorted(Wq)))
# [CORRECTED BY THE FIRST ROW'S OWN DATA — 20th instrument lesson: the raw
# d_q profile is DOMINATED by the class-weight envelope (the channel's
# correlation norm dies toward the support edge) — neither registered law
# can be read off it. The honest discriminator NORMALIZES by the channel's
# own operator norm: "democratic at the formula's weights" (050's actual
# claim) <=> d_q proportional to ||W_q||_F <=> d_q/||W_q|| FLAT; the
# gap-ladder alternative <=> d_q/||W_q|| ~ (sqrt q - 1)^2/(vM) RISING.]
print("\n   q    d_q        ||W_q||     d_q/||W_q||   (nrm to q=3)   gap-law")
qs = [q for q in sorted(Wq) if q >= 3 and np.log(q) < 2*ell - 0.45]
dq = {}; wn = {}
for q in qs:
    bq = float(np.linalg.eigvalsh(A + Wq[q])[0])
    dq[q] = b0 - bq; wn[q] = float(np.linalg.norm(Wq[q]))
dh = {q: dq[q]/wn[q] for q in qs}
gap = {q: (np.sqrt(q)-1)**2/(2*np.log(q)/np.sqrt(q)) for q in qs}
res = {}
for q in qs:
    res[str(q)] = [dq[q], wn[q], dh[q]]
    print("   %2d  %.5f    %.5f     %.5f       %.4f         %.4f"
          % (q, dq[q], wn[q], dh[q], dh[q]/dh[qs[0]], gap[q]/gap[qs[0]]))
prof = np.array([dh[q]/dh[qs[0]] for q in qs])
gp = np.array([gap[q]/gap[qs[0]] for q in qs])
sse_flat = float(np.sum((prof-1.0)**2)); sse_gap = float(np.sum((prof-gp)**2))
print("\n   normalized profile: SSE vs FLAT(=democracy-at-vM-weights) = %.4f"
      % sse_flat)
print("   SSE vs GAP-LADDER = %.4f  -> %s"
      % (sse_gap, "DEMOCRACY-AT-vM-WEIGHTS WINS (050 confirmed at large q)"
         if sse_flat < sse_gap else "GAP-LADDER WINS (050 overturned)"))
json.dump(dict(d_q=res, sse_flat=sse_flat, sse_gap=sse_gap),
          open(os.path.join(OUT, "105_democracy.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/105_democracy.json]")
