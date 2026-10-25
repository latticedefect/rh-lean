"""175: the psi-room gate. Registered 2026-07-05 (proof.md). For the
sharp model (PaymentFG) and the tapered real margin: room(L) = RHS -
LHS_with_psi_replaced_by_x; absorb(L) = (psi(x)-x)/2 contribution;
compare room vs x, sqrt(x), sqrt(x)*log(x). Numbers only."""
import math, json
import numpy as np

def sieve_lambda(N):
    lam = np.zeros(N+1); comp = np.zeros(N+1, bool)
    for p in range(2, N+1):
        if not comp[p]:
            lp = math.log(p); pk = p
            while pk <= N: lam[pk] = lp; pk *= p
            comp[p*p::p] = True
    return lam

rows = []
for L in [4.0, 6.0, 8.0, 10.0, 12.0, 14.0]:
    x = math.exp(L); N = int(x)
    lam = sieve_lambda(N)
    ns = np.nonzero(lam)[0]
    S0 = float(lam[ns].sum())                      # psi(x)
    S1 = float((lam[ns]/ns).sum())                 # sum Lambda/n
    Sh = float((lam[ns]/np.sqrt(ns)).sum())        # sum Lambda/sqrt n
    # sharp model (ProbeSign's reduction): LHS = e^{L/2}/2*S1 + Sh/2 + S0/2 + S1/2 (from tooth_le)
    ehalf = math.exp(L/2)
    LHS_true = 0.5*ehalf*S1 + 0.5*Sh + 0.5*S0 + 0.5*S1
    LHS_pnt  = 0.5*ehalf*S1 + 0.5*Sh + 0.5*x  + 0.5*S1   # psi -> x exactly
    RHS = 4*(math.sinh(L/2) + L/2)*(0.5*math.cosh(L/2) + 0.5)
    room_pnt = RHS - LHS_pnt          # slack left if psi were exactly x
    absorb   = 0.5*(S0 - x)           # what the true psi error adds/removes
    margin   = RHS - LHS_true
    rows.append(dict(L=L, room_pnt=room_pnt, absorb=absorb, margin=margin,
                     room_over_x=room_pnt/x, room_over_sqx=room_pnt/math.sqrt(x),
                     room_over_sqxlog=room_pnt/(math.sqrt(x)*L)))
    print(f"L={L:5.1f} room_pnt={room_pnt:12.2f} absorb={absorb:10.2f} margin={margin:10.2f} "
          f"room/x={room_pnt/x:+.5f} room/sqrtx={room_pnt/math.sqrt(x):+.3f} room/(sqrtx*L)={room_pnt/(math.sqrt(x)*L):+.4f}")
json.dump(dict(script="175_psi_room_gate", rows=rows),
          open("_out/175_psi_room_gate.json","w"), indent=1)
print("done")
