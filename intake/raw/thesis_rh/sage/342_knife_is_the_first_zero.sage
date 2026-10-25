"""
342_knife_is_the_first_zero.sage -- 2026-09-11

THE SWING.  Weil's explicit formula on a window, in the kernel's normalisation, says
      W^L(g) = sum over all nontrivial zeros rho of L of  ghat(Im rho)^2      (if GRH(L)),
where the LHS is the pole/arch/prime expression 340-341 computed WITHOUT any zeros.
So the residual "the pole pays everything" (340) IS the window's Fourier mass on the zeros.

Prediction registered BEFORE the run:
  P1  Z_zeta(N) := 2 sum_{n<=N} ghat(gamma_n)^2  ->  W^zeta (340) as N grows, at every L,
      to < 1% by N = 200.  An independent reproduction of 340 from Odlyzko-type zero data.
      FALSIFIER: a mismatch -- either 340 or the normalisation here is wrong.
  P2  Z_f(N) with the zeros of L(f_6, s) (PARI lfunzeros, both embeddings) -> W^{f_6} (341).
  P3  THE KNIFE IS THE FIRST ZERO.  The first zero carries most of W at small L, and the
      ratio  W^zeta / W^{f_6}  is explained by  ghat(14.13)^2 / ghat(2.69)^2 :  zeta is a knife
      because its first zero sits far out where the window's transform has decayed; the
      golden form is fat because its first zero is at 2.69 where ghat is still large.
      Record  W^zeta/(2 M_0^2)  against  ghat(gamma_1)^2 / ghat(0)^2  -- if these track, the
      certified knife law is the Fourier decay of the window class at gamma_1.
"""

import json, os, math, re
import numpy as np
from mpmath import mp, zetazero

mp.dps = 20
OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "342_knife_is_the_first_zero"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def rowj(tag, **kw):
    d = {"tag": tag}
    for k, v in kw.items():
        if isinstance(v, bool) or v is None:
            d[k] = v
        elif isinstance(v, (int, np.integer)):
            d[k] = int(v)
        elif isinstance(v, (float, np.floating)):
            d[k] = float(v)
        elif isinstance(v, (list, tuple)):
            d[k] = [float(x) for x in v]
        else:
            d[k] = str(v)
    JSONL.write(json.dumps(d) + "\n")
    JSONL.flush()

PIf = float(pi)

def delta_of(L):
    return min(L / 4.0, 0.15)

def g_np(w, L, delta):
    rIn = L / 2 - delta
    rOut = L / 2
    a = np.abs(w)
    out = np.cosh(w / 2)
    tap = np.ones_like(w)
    mid = (a > rIn) & (a < rOut)
    tap[a >= rOut] = 0.0
    tap[mid] = np.cos(PIf / 2 * (a[mid] - rIn) / delta) ** 2
    return out * tap

def ghat_at(taus, L):
    delta = delta_of(L)
    hw = 2e-4
    w = np.arange(-L / 2, L / 2 + hw, hw)
    gw = g_np(w, L, delta)
    taus = np.asarray(taus, dtype=float)
    out = np.empty_like(taus)
    CH = 2000
    for i in range(0, len(taus), CH):
        tt = taus[i:i + CH]
        out[i:i + CH] = (np.cos(np.outer(tt, w)) * gw).sum(axis=1) * hw
    return out, float(np.trapezoid(gw * np.exp(-w / 2), dx=hw))

# ---- zeros
NZ = 200
say("computing %d Riemann zeros ..." % NZ)
GZ = np.array([float(zetazero(n).imag) for n in range(1, NZ + 1)])
say("gamma_1..5 = %s   gamma_%d = %.4f" % ([round(g, 4) for g in GZ[:5]], NZ, GZ[-1]))

gp.eval("default(realprecision, 25); default(parisize, 600000000);")
gp.eval("mf = mfinit([167, 2], 0); E = mfeigenbasis(mf); LL = lfunmf(mf, E[1]);")
FZ = []
for k in (1, 2):
    zs = gp.eval("lfunzeros(LL[%d], 60)" % k)
    FZ.append(np.array([float(v) for v in re.findall(r"[-+]?\d+\.\d+(?:[eE][-+]?\d+)?", zs)]))
    say("f_6 embedding %d: %d zeros to T=60, first five %s" % (k, len(FZ[-1]), [round(v, 4) for v in FZ[-1][:5]]))

W340 = {json.loads(l)["L"]: json.loads(l) for l in open(os.path.join(OUT, "340_weil_form_payment_structure.jsonl"))}
W341 = {}
for l in open(os.path.join(OUT, "341_golden_weil_form_fat_knife.jsonl")):
    r = json.loads(l)
    if r.get("form") == "f6":
        W341[(float(r["L"]), int(r["embedding"]))] = float(r["W_f"])

say("")
say("=" * 100)
say("(P1)(P3) zeta:  W^zeta (340, no zeros used)  vs  Z(N) = 2 sum_{n<=N} ghat(gamma_n)^2")
say("=" * 100)
say("%-4s %11s | %11s %11s %11s %11s %11s | %9s %9s | %11s %11s"
    % ("L", "W (340)", "Z(1)", "Z(3)", "Z(10)", "Z(50)", "Z(200)", "Z200/W", "Z1/W", "W/2M0^2", "g^(g1)^2/g^(0)^2"))
for Lf in [2.0, 4.0, 6.0, 8.0, 10.0]:
    L = float(Lf)
    gz, M0 = ghat_at(np.concatenate([[0.0], GZ]), L)
    g0 = gz[0]
    gzz = gz[1:]
    cum = 2 * np.cumsum(gzz ** 2)
    W = W340[Lf]["W"]
    say("%-4.1f %11.5g | %11.5g %11.5g %11.5g %11.5g %11.5g | %9.5f %9.5f | %11.3e %11.3e"
        % (L, W, cum[0], cum[2], cum[9], cum[49], cum[199], cum[199] / W, cum[0] / W,
           W / (2 * M0 ** 2), gzz[0] ** 2 / g0 ** 2))
    rowj("zeta", L=L, W_340=W, Z1=cum[0], Z3=cum[2], Z10=cum[9], Z50=cum[49], Z200=cum[199],
         Z200_over_W=cum[199] / W, first_zero_fraction=cum[0] / W,
         knife_W_over_pole=W / (2 * M0 ** 2), fourier_ratio_g1=gzz[0] ** 2 / g0 ** 2,
         ghat0=g0, ghat_gamma1=gzz[0])

say("")
say("=" * 100)
say("(P2)(P3) golden f_6:  W^{f_6} (341, no zeros used)  vs  Z_f(N) = 2 sum ghat(rho_f)^2")
say("=" * 100)
say("f_6 has eps = -1: a forced simple zero at the CENTRE t = 0 (L'(f,1) != 0, receipt 332), which")
say("lfunzeros omits.  Its term is ghat(0)^2, counted once.  Zc := Z(all<60) + ghat(0)^2.")
say("%-4s %3s %11s | %11s %11s %11s | %9s %9s | %9s"
    % ("L", "emb", "W (341)", "Z(all<60)", "ghat(0)^2", "Zc", "Zc/W", "central/W", "Zall/W"))
for Lf in [2.0, 4.0, 6.0, 8.0, 10.0]:
    L = float(Lf)
    for k in (1, 2):
        zs = FZ[k - 1]
        gz, M0 = ghat_at(np.concatenate([[0.0], zs]), L)
        g0 = gz[0]
        gzz = gz[1:]
        cum = 2 * np.cumsum(gzz ** 2)
        W = W341[(float(L), int(k))]
        central = g0 ** 2
        Zc = cum[-1] + central
        say("%-4.1f %3d %11.5g | %11.5g %11.5g %11.5g | %9.5f %9.5f | %9.5f"
            % (L, k, W, cum[-1], central, Zc, Zc / W, central / W, cum[-1] / W))
        rowj("f6", L=L, embedding=k, W_341=W, Zall=cum[-1], central=central, Zc=Zc,
             n_zeros=len(zs), Zc_over_W=Zc / W, central_fraction=central / W,
             Zall_over_W=cum[-1] / W, first_zero=zs[0])

say("")
say("=" * 100)
say("CONTROL 67a (eps = +1, no forced central zero): W^{67a} (341) vs Z = 2 sum ghat(rho)^2")
say("=" * 100)
gp.eval("mf67 = mfinit([67, 2], 0); E67 = mfeigenbasis(mf67); i67 = 0; for(j=1, #E67, if(poldegree(mfparams(E67[j])[4]) == 1, i67 = j)); L67 = lfunmf(mf67, E67[i67]);")
z67 = np.array([float(v) for v in re.findall(r"[-+]?\d+\.\d+(?:[eE][-+]?\d+)?", gp.eval("lfunzeros(L67, 60)"))])
say("67a: %d zeros to T=60, first five %s   L(67a,1) central value nonzero (rank 0)" % (len(z67), [round(v, 4) for v in z67[:5]]))
W67 = {}
for l in open(os.path.join(OUT, "341_golden_weil_form_fat_knife.jsonl")):
    r = json.loads(l)
    if r.get("form") == "67a":
        W67[float(r["L"])] = float(r["W_f"])
say("%-4s %11s | %11s %11s %9s" % ("L", "W (341)", "Z(all<60)", "ghat(0)^2", "Zall/W"))
for Lf in [2.0, 4.0, 6.0, 8.0, 10.0]:
    L = float(Lf)
    gz, _ = ghat_at(np.concatenate([[0.0], z67]), L)
    cum = 2 * np.sum(gz[1:] ** 2)
    say("%-4.1f %11.5g | %11.5g %11.5g %9.5f" % (L, W67[L], cum, gz[0] ** 2, cum / W67[L]))
    rowj("c67a", L=L, W_341=W67[L], Zall=cum, ghat0_sq=gz[0] ** 2, Zall_over_W=cum / W67[L])

say("")
say("=" * 100)
say("(P3) THE GAP: first zero of zeta = %.4f ; first zeros of L(f_6) = %.4f, %.4f" % (GZ[0], FZ[0][0], FZ[1][0]))
say("=" * 100)
say("%-4s %14s %14s %14s %14s" % ("L", "ghat(14.13)^2", "ghat(2.69)^2", "ratio", "W^zeta/W^f6(s1)"))
for Lf in [2.0, 4.0, 6.0, 8.0, 10.0]:
    L = float(Lf)
    gz, _ = ghat_at([GZ[0], FZ[0][0]], L)
    r = gz[0] ** 2 / gz[1] ** 2
    say("%-4.1f %14.5g %14.5g %14.3e %14.3e" % (L, gz[0] ** 2, gz[1] ** 2, r, W340[L]["W"] / W341[(float(L), 1)]))
    rowj("gap", L=L, ghat_zeta1_sq=gz[0] ** 2, ghat_f1_sq=gz[1] ** 2, fourier_ratio=r,
         W_ratio=W340[L]["W"] / W341[(float(L), 1)])
say("")
say("done")
JSONL.close()
LOG.close()
