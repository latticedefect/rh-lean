"""
242_heisenberg_gate.sage (2026-08-31)

Numeric companion to the Heisenberg-gate dispatch: does adding a
Wirtinger/Poincare-derived LOWER BOUND on a moment of ghat^2 = f(tau)
(specifically the fourth moment, via g'' and TWO applications of
Poincare/Wirtinger) let the (sup M, mass P, monotone k)-only bathtub
envelope (TheSwingBathtub.shifted_kernel_lower_bound) beat its own
optimum, and in particular cross x = 2?

Mechanism tested: THE ESCAPE. At the sup+mass-only optimal split point
tau_s = P/M, the exact rectangle extremal f = M*1_(0,tau_s] achieves
shifted_kernel_lower_bound's tight value M*K(tau_s) (K = antiderivative
of archKernel). Its own fourth moment is M*tau_s^5/5 = P^5/(5 M^4).
The Wirtinger-forced floor is V0 = pi*(pi/L)^4*S (apply Poincare twice
to g and to g', S = int g^2, at x-level L = log x). Since M = L*S and
P = pi*S, V0/(rectangle's own moment) is a UNIVERSAL constant
(independent of L, S) -- computed below.

If V0 exceeds the rectangle's own moment (constraint BINDS), we test
whether a window-independent "compensating slab" construction --
shrink the near band from tau_s to tau_s - eta, move the freed mass
M*eta to a narrow band near a large tau_a chosen to hit V0 -- can
still make the OBJECTIVE approach M*K(tau_s) as eta -> 0 (the escape).
archKernel's proven quadratic growth bound (ArchIntegrability.
archKernel_growth: |archKernel(tau)| <= C0 + C1*tau^2 for tau >= 1) is
the in-tree fact that makes eta*archKernel(tau_a(eta)) -> 0 possible
for the fourth moment (tau^4 weight): archKernel = O(tau^2) = o(tau^4).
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


L = mp.log(2)          # x = 2
S = mp.mpf(1)           # WLOG int g^2 = 1
M = L * S                # cosTransform_sq_le's flat sup
P = mp.pi * S             # window_plancherel's mass
tau_s = P / M              # the sup+mass-optimal split (= pi/L)

rect_moment2 = M * tau_s**3 / 3     # rectangle's own SECOND moment (int_0^tau_s M*tau^2)
rect_moment4 = M * tau_s**5 / 5     # rectangle's own FOURTH moment (int_0^tau_s M*tau^4)

V0_second = mp.pi * (mp.pi / L)**2 * S     # Wirtinger once (tau^2 / g')
V0_fourth = mp.pi * (mp.pi / L)**4 * S     # Wirtinger twice (tau^4 / g'')

ratio_second = V0_second / rect_moment2
ratio_fourth = V0_fourth / rect_moment4

M_K_tau_s = M * K(float(tau_s))

# --- THE ESCAPE, fourth-moment version, explicit witness family ---
# near band: M on (0, tau_s - eta]; moved slab: M on [tau_a, tau_a+eta]
# mass conserved exactly (M*(tau_s-eta) + M*eta = M*tau_s = P).
# choose tau_a(eta) = (V0_needed/(M*eta))^(1/4), V0_needed = V0_fourth
# (ignore the near band's own moment contribution -- conservative, only
# makes the slab's job harder, i.e. this under-uses the near band's own
# nonzero moment, so if the escape STILL works here it certainly works
# with the near band's moment credited too).
def objective_and_moment(eta):
    tau_s_m = tau_s - eta
    tau_a = (V0_fourth / (M * eta))**(mp.mpf(1) / 4)
    near_obj = M * K(float(tau_s_m))
    slab_obj = M * mp.quad(archKernel, [float(tau_a), float(tau_a + eta)])
    near_mom4 = M * tau_s_m**5 / 5
    slab_mom4 = M * mp.quad(lambda t: t**4, [float(tau_a), float(tau_a + eta)])
    return {
        "eta": float(eta),
        "tau_a": float(tau_a),
        "objective": float(near_obj + slab_obj),
        "moment4": float(near_mom4 + slab_mom4),
        "moment4_target": float(V0_fourth),
        "moment_ok": bool(near_mom4 + slab_mom4 >= V0_fourth - mp.mpf('1e-6')),
    }


etas = [mp.mpf(1) / n for n in [2, 5, 10, 25, 50, 100, 250, 500, 1000, 5000, 20000]]
escape_scan = [objective_and_moment(eta) for eta in etas]

out = {
    "x": 2.0,
    "L_log2": float(L),
    "M_flat_sup": float(M),
    "P_mass": float(P),
    "tau_s_optimal_split": float(tau_s),
    "rect_extremal_moment2": float(rect_moment2),
    "rect_extremal_moment4": float(rect_moment4),
    "V0_second_moment_wirtinger_once": float(V0_second),
    "V0_fourth_moment_wirtinger_twice": float(V0_fourth),
    "ratio_V0_second_over_rect_moment2": float(ratio_second),
    "ratio_V0_fourth_over_rect_moment4": float(ratio_fourth),
    "constraint_binds_second": bool(V0_second > rect_moment2),
    "constraint_binds_fourth": bool(V0_fourth > rect_moment4),
    "M_times_K_tau_s_original_bathtub_value": float(M_K_tau_s),
    "escape_scan_fourth_moment": escape_scan,
}

with open("_out/242_heisenberg_gate.json", "w") as f:
    json.dump(out, f, indent=1)

print(json.dumps(out, indent=1))
