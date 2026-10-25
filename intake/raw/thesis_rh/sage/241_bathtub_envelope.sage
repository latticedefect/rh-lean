"""
241_bathtub_envelope.sage (2026-08-31)

Numeric companion to lean_rh_final/RiemannHypothesis/TheSwingBathtub.lean.
Computes archKernel(tau) = Re psi(1/4 + i*tau/2) - log(pi) and its
antiderivative K(tau) = int_0^tau archKernel, via mpmath.digamma and
mpmath.quad (no dependence on the Lean proof, which is existential and
computes no numeral). Compares two threshold constructions:

  (a) TheSwing.exists_stability_region's two-point floor: pick tau1 with
      archKernel(tau1) = 1 (smallest such point), C = -archKernel(0),
      c = archKernel(tau1), theta = c*pi/(tau1*(C+c)), X0 = exp(theta).
  (b) TheSwingBathtub's exact-envelope threshold: tau_K = the root of
      K(tau) past its minimum, X1 = exp(pi/tau_K).

Also checks K(pi/log(2)) directly (the value the envelope would need
at x = 2), to confirm the exact-envelope technique cannot itself reach
the prime threshold.
"""
import json, os
import mpmath as mp
mp.mp.dps = 30
os.makedirs("_out", exist_ok=True)


def archKernel(tau):
    z = mp.mpc(mp.mpf('0.25'), tau / 2)
    return mp.re(mp.digamma(z)) - mp.log(mp.pi)


def K(tau):
    if tau == 0:
        return mp.mpf(0)
    return mp.quad(archKernel, [0, tau])


# (a) current TheSwing two-point floor, best-case tau1 (archKernel(tau1)=1 exactly)
tau1_min = mp.findroot(lambda t: archKernel(t) - 1, 8)
C = -archKernel(0)
c = archKernel(tau1_min)
theta = c * mp.pi / (tau1_min * (C + c))
X0 = mp.e ** theta

# (b) bathtub envelope: root of K past its minimum (minimum is at the root
# of archKernel itself, tau0)
tau0 = mp.findroot(archKernel, 3)
tau_K = mp.findroot(K, 25)
X1 = mp.e ** (mp.pi / tau_K)

# direct check: K at tau* = pi/log(2), the value the envelope needs at x=2
K_at_x2 = K(mp.pi / mp.log(2))

out = {
    "archKernel_0": float(archKernel(0)),
    "tau0_root_of_archKernel": float(tau0),
    "K_minimum": float(K(tau0)),
    "tau1_min_archKernel_eq_1": float(tau1_min),
    "C": float(C),
    "c": float(c),
    "theta": float(theta),
    "X0_current_two_point_floor": float(X0),
    "tau_K_root_of_K": float(tau_K),
    "X1_bathtub_envelope": float(X1),
    "width_ratio_X1_minus_1_over_X0_minus_1": float((X1 - 1) / (X0 - 1)),
    "K_at_pi_over_log2": float(K_at_x2),
    "K_scan": [
        {"tau": int(t), "K": float(K(t)), "archKernel": float(archKernel(t))}
        for t in [1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]
    ],
}

with open("_out/241_bathtub_envelope.json", "w") as fh:
    json.dump(out, fh, indent=1)

print(json.dumps({k: v for k, v in out.items() if k != "K_scan"}, indent=1))
