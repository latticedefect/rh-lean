"""Probe the horizon-relative prime-power Riemann sum for the Pólya arch kernel.

For n < P put u = log(P/n).  The candidate radial weight is

    Lambda(n) / (sqrt(n P) * (1 - (n/P)^2)).

PNT predicts that its contraction with J_f(u)=||D_u f||^2 tends to

    integral exp(-u/2)/(1-exp(-2u)) J_f(u) du.

This is floating-point evidence for a specific analytic limit, not a proof,
an interval calculation, a packing-to-window intertwiner, or an RH result.
"""

from pathlib import Path
import json
import math
import numpy as np


HERE = Path(__file__).resolve().parent
OUT = HERE / "_out"
OUT.mkdir(exist_ok=True)


def phi(w):
    x = np.abs(np.asarray(w))
    ans = np.zeros_like(x, dtype=float)
    for n in range(1, 9):
        ans += (
            2 * np.pi**2 * n**4 * np.exp(4.5 * x)
            - 3 * np.pi * n**2 * np.exp(2.5 * x)
        ) * np.exp(-np.pi * n * n * np.exp(2 * x))
    return ans


def window(w, radius, frequency):
    values = np.asarray(w)
    z = values / radius
    ans = np.zeros_like(z, dtype=float)
    mask = np.abs(z) < 1
    ans[mask] = (
        np.exp(1 - 1 / (1 - z[mask] ** 2))
        * np.cos(frequency * values[mask])
    )
    return ans


def primes_to(limit):
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[:2] = False
    for q in range(2, int(limit**0.5) + 1):
        if sieve[q]:
            sieve[q * q : limit + 1 : q] = False
    return np.flatnonzero(sieve).tolist()


MAX_LEVEL = 100_000
PRIMES = primes_to(MAX_LEVEL + 500)


def inert_prime_at_least(target):
    return next(q for q in PRIMES if q >= target and q % 5 in (2, 3))


LEVELS = [167] + [inert_prime_at_least(x) for x in (1_000, 5_000, 20_000, 100_000)]


def prime_powers_below(level):
    teeth = []
    mangoldt = []
    for q in PRIMES:
        if q >= level:
            break
        n = q
        while n < level:
            teeth.append(n)
            mangoldt.append(math.log(q))
            if n > (level - 1) // q:
                break
            n *= q
    order = np.argsort(teeth)
    return np.asarray(teeth, dtype=float)[order], np.asarray(mangoldt)[order]


def jump_norm_grid(radius, frequency, u_grid, t_step=0.002, chunk=128):
    t = np.linspace(-4, 4, round(8 / t_step) + 1)
    quadrature = np.full(len(t), t[1] - t[0])
    quadrature[[0, -1]] *= 0.5
    result = np.empty(len(u_grid), dtype=float)
    for start in range(0, len(u_grid), chunk):
        u = u_grid[start : start + chunk, None]
        left = t[None, :] - u / 2
        right = t[None, :] + u / 2
        square = (
            phi(left)
            * phi(right)
            * (window(right, radius, frequency) - window(left, radius, frequency)) ** 2
        )
        result[start : start + len(u)] = square @ quadrature
    return result


def horizon_sum(level, u_grid, jump_grid):
    teeth, mangoldt = prime_powers_below(level)
    u = np.log(level / teeth)
    keep = u <= u_grid[-1]
    u = u[keep]
    teeth = teeth[keep]
    mangoldt = mangoldt[keep]
    jump = np.interp(u, u_grid, jump_grid)
    denominator = -np.expm1(-2 * u)
    weights = mangoldt / (np.sqrt(teeth * level) * denominator)
    return float(np.dot(weights, jump)), len(teeth)


def probe(radius, frequency):
    u_fine = np.linspace(0, 5, 4001)
    u_coarse = u_fine[::2]
    jump_fine = jump_norm_grid(radius, frequency, u_fine)
    jump_coarse = jump_fine[::2]

    kernel = np.zeros_like(u_fine)
    kernel[1:] = np.exp(-u_fine[1:] / 2) / (-np.expm1(-2 * u_fine[1:]))
    arch = float(np.trapezoid(kernel * jump_fine, u_fine))

    rows = []
    for level in LEVELS:
        fine, teeth = horizon_sum(level, u_fine, jump_fine)
        coarse, _ = horizon_sum(level, u_coarse, jump_coarse)
        rows.append(
            {
                "level": level,
                "level_mod_5": level % 5,
                "prime_power_teeth_with_u_le_5": teeth,
                "horizon_radial_sum": fine,
                "arch_energy_u_le_5": arch,
                "ratio_to_arch": fine / arch,
                "absolute_error": abs(fine - arch),
                "interpolation_mesh_difference": abs(fine - coarse),
            }
        )
    return {
        "radius": radius,
        "frequency": frequency,
        "jump_at_zero": float(jump_fine[0]),
        "rows": rows,
    }


WINDOWS = [(0.35, 0.0), (0.7, 0.0), (1.4, 0.0), (1.4, 12.0)]
results = [probe(radius, frequency) for radius, frequency in WINDOWS]
report = {
    "status": "floating-point PNT radial-kernel probe; not a proof or RH result",
    "levels": LEVELS,
    "level_family": "prime and inert in Q(sqrt(5)): P mod 5 is 2 or 3",
    "radial_coordinate": "u=log(P/n)",
    "weight": "Lambda(n)/(sqrt(n*P)*(1-(n/P)^2)), n<P",
    "target_kernel": "exp(-u/2)/(1-exp(-2u))",
    "phi_terms": 8,
    "t_domain": [-4, 4],
    "t_step": 0.002,
    "u_domain": [0, 5],
    "u_step": 0.00125,
    "results": results,
}

path = OUT / "golden_horizon_relative_kernel_2026_09_12.json"
path.write_text(json.dumps(report, indent=2) + "\n")
for result in results:
    print("window", result["radius"], result["frequency"])
    for row in result["rows"]:
        print(
            "  P=%6d teeth=%5d ratio=% .9f abs_error=%.3e mesh=%.3e"
            % (
                row["level"],
                row["prime_power_teeth_with_u_le_5"],
                row["ratio_to_arch"],
                row["absolute_error"],
                row["interpolation_mesh_difference"],
            )
        )
print("wrote", path)
