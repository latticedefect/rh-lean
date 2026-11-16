"""ward_completion post-hoc (after the run): W = 2·photonK + far tail, and the pairing on a photon-free window.
Usage: sage -python wc_posthoc.py <outdir>"""
import sys, json, math
import numpy as np
out = sys.argv[1]
def W(x, t):
    L = math.log(x); return 2*math.sqrt(x)*(0.5*np.cos(t*L) + t*np.sin(t*L))/(0.25 + t*t)
def photonK(L, t):
    F = lambda a: (np.exp(a*L)*(a*np.cos(t*L) + t*np.sin(t*L)) - a)/(a*a + t*t)
    return F(0.5) + F(-0.5)
def tail(L, t):  # ∫_L^∞ e^{-v/2} cos(τv) dv
    return math.exp(-L/2)*(0.5*np.cos(t*L) - t*np.sin(t*L))/(0.25 + t*t)
res = {}
tt = np.linspace(0.001, 200, 200001)
res['identity_max_err'] = {str(x): float(np.max(np.abs(W(x, tt) - 2*photonK(math.log(x), tt) - 2*tail(math.log(x), tt)))) for x in (3, 7, 10)}
# photon-free even window: g = a - beta*b on |w| <= L/2, a = cos^2(pi w/L), b = cos^2(2 pi w/L)... use b = cos^4(pi w/L)
tq = 0.0005*np.arange(1, 4000001)
pf = {}
for x in (3, 7):
    L = math.log(x); a = L/2
    w = np.linspace(-a, a, 200001)
    ga = np.cos(np.pi*w/L)**2; gb = np.cos(np.pi*w/L)**6
    Ma = np.trapezoid(ga*np.cosh(w/2), w); Mb = np.trapezoid(gb*np.cosh(w/2), w)
    g = ga - (Ma/Mb)*gb
    pm = float(np.trapezoid(g*np.exp(-w/2), w))
    # cos transform by quadrature on a coarser tau grid is too slow; use the autocorrelation route:
    # (1/pi)∫0^∞ ĝ² K = (1/2)∫ A(u) Kcheck(u) du; for K = W, Kcheck(u) = 2 e^{-u/2}·1[u >= -L] evenised -> e^{-|u|/2}... compute directly:
    dw = w[1]-w[0]
    A = np.correlate(g, g, mode='full')*dw          # A(u), u on grid of step dw over [-L, L]
    u = (np.arange(A.size) - (g.size-1))*dw
    # W(τ) = 2∫_{-L}^{∞} e^{-v/2} cos(τv) dv, so (1/π)∫_0^∞ ĝ(τ)² W(τ) dτ = ∫ A(u) e^{-u/2} 1[u ≥ -L] du (even A), and
    # the photonK part alone gives ∫_{-L}^{L} A(u) cosh(u/2) du
    pair_W = float(np.trapezoid(A*np.exp(-u/2), u))
    pair_W_abs = float(np.trapezoid(np.abs(A)*np.exp(-u/2), u))
    # the same for the pole-moment window of the run's C2 (cos^2), as a check of this route against C2's number
    Aa = np.correlate(ga, ga, mode='full')*dw
    pair_C2 = float(np.trapezoid(Aa*np.exp(-u/2), u))
    pf[str(x)] = {'poleMoment': pm, 'pairing_W_photonfree': pair_W, 'abs': pair_W_abs, 'ratio': abs(pair_W)/pair_W_abs,
                  'pairing_W_cos2_this_route': pair_C2, 'poleMoment_cos2_sq': float(np.trapezoid(ga*np.exp(-w/2), w)*np.trapezoid(ga*np.exp(w/2), w))}
res['photonfree'] = pf
json.dump(res, open(out + '/posthoc.json', 'w'), indent=1)
print(json.dumps(res, indent=1))
