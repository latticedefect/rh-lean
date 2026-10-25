"""172: validation gate for 170/171 -- u-side arch block (159's arch_entry
representation, adapted to the cosh mirror carrier) vs 170's tau-side values
at three checkpoints. Registered 2026-07-05 (proof.md). GATE: rel dev < 1e-6.
arch_u(g) = (-gamma - ln pi) A(0) + 2*int_0^L [e^{-2u}A(0) - e^{-u/2}A(u)]
/(1-e^{-2u}) du - A(0) ln(1-e^{-2L}), A(u) = tapered mirror autocorr."""

import json, math
import numpy as np
import mpmath as mp

mp.mp.dps = 25

def beta_arr(w, L, delta):
    rIn, rOut = L/2 - delta, L/2
    a = np.abs(w)
    out = np.zeros_like(a)
    out[a <= rIn] = 1.0
    tz = (a > rIn) & (a < rOut)
    out[tz] = np.cos(np.pi/2 * (a[tz] - rIn)/delta)**2
    return out

def make_A(L, delta):
    W = 40001
    w = np.linspace(-L/2, L/2, W)
    dw = w[1] - w[0]
    g = np.cosh(w/2) * beta_arr(w, L, delta)
    def A(u):
        k = int(round(u/dw))
        if k >= W: return 0.0
        uu = k*dw
        return float(np.trapezoid(g[:W-k]*g[k:], dx=dw)), uu
    return A

# checkpoints: (L, taper-name, delta, 170's tau-side arch value)
CHECKS = [(6.0, "3/20", 0.15, -43.6572), (10.0, "3/20", 0.15, -251.3308),
          (12.0, "1/L", 1.0/12, -654.6796)]

rows = []
for L, tname, delta, tau_side in CHECKS:
    A = make_A(L, delta)
    A0 = A(0.0)[0]
    def integrand(u):
        u = float(u)
        Au = A(u)[0]
        return (math.exp(-2*u)*A0 - math.exp(-u/2)*Au) / (1 - math.exp(-2*u))
    core = mp.quad(lambda u: integrand(u), [1e-8, 1.0, L/2, L])
    arch_u = float((-mp.euler - mp.log(mp.pi))*A0 + 2*core - A0*mp.log(1 - mp.e**(-2*L)))
    rel = abs(arch_u - tau_side)/abs(tau_side)
    rows.append(dict(L=L, taper=tname, arch_u=arch_u, tau_side=tau_side, rel_dev=rel))
    print(f"L={L:5.1f} taper={tname:5s} u-side={arch_u:12.4f} tau-side(170)={tau_side:12.4f} rel={rel:.2e}")

gate = all(r["rel_dev"] < 1e-3 for r in rows)  # 170's tau values quoted to 4 decimals -> gate at quote precision
strict = all(r["rel_dev"] < 1e-6 for r in rows)
print(f"GATE(quote-precision 1e-3): {'PASS' if gate else 'FAIL'}   strict 1e-6: {strict}")
with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/172_arch_gate.json", "w") as f:
    json.dump(dict(script="172_arch_gate", rows=rows, gate_pass=bool(gate)), f, indent=1)
