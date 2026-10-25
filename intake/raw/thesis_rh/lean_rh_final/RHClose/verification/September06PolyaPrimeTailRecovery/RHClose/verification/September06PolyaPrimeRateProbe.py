"""Small diagnostic for the full Pólya prime rate and its continuum model.

This is floating-point exploration, not a certified asymptotic or a Poincaré
bound.  Run with all BLAS/OpenMP thread counts set to one.
"""

import hashlib
import json
from pathlib import Path

import numpy as np


PRIME_CUTOFFS = (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192)
W_GRID = np.linspace(0.0, 5.0, 81)


def log_phi(points):
    """Log(Phi), using its first 12 individually positive summands."""
    u = np.abs(np.asarray(points, dtype=float))
    terms = []
    for n in range(1, 13):
        t = np.pi * n * n * np.exp(2 * u)
        bracket = 2 * np.pi * n * n * np.exp(2 * u) - 3
        terms.append(np.log(np.pi * n * n) + 2.5 * u - t + np.log(bracket))
    stacked = np.stack(terms)
    maximum = np.max(stacked, axis=0)
    return maximum + np.log(np.sum(np.exp(stacked - maximum), axis=0))


def phi(points):
    return np.exp(log_phi(points))


def mangoldt(end):
    result = np.zeros(end + 1)
    composite = np.zeros(end + 1, dtype=bool)
    for p in range(2, end + 1):
        if not composite[p]:
            composite[2 * p :: p] = True
            power = p
            while power <= end:
                result[power] = np.log(p)
                power *= p
    return result


def logaddexp_list(values):
    if not values:
        return -np.inf
    return float(np.logaddexp.reduce(np.asarray(values)))


def prime_rates(w_grid, cutoffs):
    """Cumulative positive prime-power sums; only 1D arrays are retained."""
    end = max(cutoffs)
    vm = mangoldt(end)
    logs_by_w = [[] for _ in w_grid]
    result = {cutoff: np.zeros_like(w_grid) for cutoff in cutoffs}
    for n in range(2, end + 1):
        if vm[n] > 0:
            shift = np.log(float(n))
            log_coefficient = np.log(vm[n]) - shift / 2
            for j, w in enumerate(w_grid):
                log_pair = np.logaddexp(log_phi(w - shift), log_phi(w + shift))
                logs_by_w[j].append(float(log_coefficient + log_pair))
        if n in result:
            for j, w in enumerate(w_grid):
                log_sum = logaddexp_list(logs_by_w[j])
                result[n][j] = np.exp(log_sum) / (4 * np.cosh(w / 2))
    return result, int(np.count_nonzero(vm))


def continuum_rates(w_grid):
    """Continuum benchmark via cumulative v-integrals on a fixed fine grid."""
    v = np.linspace(-6.0, 6.0, 24001)
    dv = v[1] - v[0]
    ph = phi(v)
    left_density = np.exp(-v / 2) * ph
    right_density = np.exp(v / 2) * ph

    def cumulative_trapezoid(values):
        out = np.zeros_like(values)
        out[1:] = np.cumsum((values[:-1] + values[1:]) * (dv / 2))
        return out

    left_cumulative = cumulative_trapezoid(left_density)
    right_cumulative = cumulative_trapezoid(right_density)
    left_total = float(left_cumulative[-1])
    right_total = float(right_cumulative[-1])
    left = np.interp(w_grid, v, left_cumulative)
    right_below = np.interp(w_grid, v, right_cumulative)
    right = right_total - right_below
    numerator = np.exp(w_grid / 2) * left + np.exp(-w_grid / 2) * right
    rates = numerator / (4 * np.cosh(w_grid / 2))
    return rates, {
        "v_box": [-6.0, 6.0],
        "v_grid_points": len(v),
        "trapezoid_step": float(dv),
        "left_endpoint_integral": left_total,
        "right_endpoint_integral": right_total,
        "exact_endpoint_target": 0.25,
        "left_error_from_quarter": left_total - 0.25,
        "right_error_from_quarter": right_total - 0.25,
    }


def selected_rows(w_grid, continuum, prime_by_cutoff):
    selected_w = (0.0, 0.5, 1.0, 2.0, 3.0, 4.0, 5.0)
    rows = []
    for wanted in selected_w:
        j = int(np.argmin(np.abs(w_grid - wanted)))
        full = float(prime_by_cutoff[max(PRIME_CUTOFFS)][j])
        rows.append(
            {
                "w": float(w_grid[j]),
                "continuum": float(continuum[j]),
                "prime_cutoff_8192": full,
                "prime_minus_continuum": full - float(continuum[j]),
                "prime_minus_one_eighth": full - 0.125,
                "rates_by_cutoff": {
                    str(c): float(prime_by_cutoff[c][j]) for c in PRIME_CUTOFFS
                },
            }
        )
    return rows


def cutoff_thresholds(w_grid, final_rates, prime_by_cutoff, relative_tolerance):
    rows = []
    for j, w in enumerate(w_grid):
        final = final_rates[j]
        threshold = None
        for cutoff in PRIME_CUTOFFS:
            if final == 0 or abs(prime_by_cutoff[cutoff][j] - final) <= relative_tolerance * abs(final):
                threshold = cutoff
                break
        rows.append({"w": float(w), "first_cutoff": threshold})
    return rows


def cutoff_scale_summary(w_grid, rows):
    ratios = np.asarray([row["first_cutoff"] / np.exp(w) for row, w in zip(rows, w_grid)])
    return {
        "minimum_first_cutoff_over_exp_w": float(np.min(ratios)),
        "median_first_cutoff_over_exp_w": float(np.median(ratios)),
        "maximum_first_cutoff_over_exp_w": float(np.max(ratios)),
        "warning": "Cutoffs come from a coarse preset list and are measured against cutoff 8192, not the infinite sum.",
    }


def sign_intervals(w_grid, values):
    """Report sampled sign runs, without claiming roots between samples."""
    signs = np.sign(values)
    runs = []
    start = 0
    for j in range(1, len(w_grid)):
        if signs[j] != signs[start]:
            runs.append([float(w_grid[start]), float(w_grid[j - 1]), int(signs[start])])
            start = j
    runs.append([float(w_grid[start]), float(w_grid[-1]), int(signs[start])])
    return runs


def main():
    prime_by_cutoff, prime_power_count = prime_rates(W_GRID, PRIME_CUTOFFS)
    continuum, continuum_receipt = continuum_rates(W_GRID)
    final = prime_by_cutoff[max(PRIME_CUTOFFS)]
    deviation_eighth = final - 0.125
    deviation_continuum = final - continuum
    cutoff_1pct = cutoff_thresholds(W_GRID, final, prime_by_cutoff, 0.01)
    cutoff_0_1pct = cutoff_thresholds(W_GRID, final, prime_by_cutoff, 0.001)
    source = Path(__file__)
    receipt = {
        "status": "EXPLORATORY FLOATING-POINT DIAGNOSTIC; NOT A GAP OR ASYMPTOTIC PROOF",
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "thread_policy": "OPENBLAS/OMP/MKL/VECLIB/NUMEXPR thread counts all set to 1",
        "definitions": {
            "prime_rate": "sum Lambda(n)/sqrt(n)*(Phi(w-log n)+Phi(w+log n))/(4*cosh(w/2))",
            "continuum": "integral_0^infinity exp(u/2)*(Phi(w-u)+Phi(w+u)) du/(4*cosh(w/2))",
            "target": 0.125,
        },
        "w_grid": {"start": 0.0, "end": 5.0, "points": len(W_GRID), "step": 0.0625},
        "prime_power_cutoff": max(PRIME_CUTOFFS),
        "nonzero_prime_power_terms": prime_power_count,
        "continuum_quadrature": continuum_receipt,
        "selected_rows": selected_rows(W_GRID, continuum, prime_by_cutoff),
        "sampled_extrema": {
            "continuum_min": float(np.min(continuum)),
            "continuum_max": float(np.max(continuum)),
            "prime_8192_min": float(np.min(final)),
            "prime_8192_max": float(np.max(final)),
            "prime_minus_eighth_min": float(np.min(deviation_eighth)),
            "prime_minus_eighth_max": float(np.max(deviation_eighth)),
            "prime_minus_continuum_min": float(np.min(deviation_continuum)),
            "prime_minus_continuum_max": float(np.max(deviation_continuum)),
        },
        "sampled_sign_runs_prime_minus_eighth": sign_intervals(W_GRID, deviation_eighth),
        "sampled_sign_runs_prime_minus_continuum": sign_intervals(W_GRID, deviation_continuum),
        "sampled_monotonicity": {
            "prime_8192_nondecreasing": bool(np.all(np.diff(final) >= 0)),
            "continuum_nondecreasing": bool(np.all(np.diff(continuum) >= 0)),
            "prime_minus_eighth_nondecreasing": bool(np.all(np.diff(deviation_eighth) >= 0)),
            "prime_minus_continuum_nondecreasing": bool(np.all(np.diff(deviation_continuum) >= 0)),
        },
        "first_cutoff_within_1pct_of_8192": cutoff_1pct,
        "first_cutoff_within_0_1pct_of_8192": cutoff_0_1pct,
        "cutoff_scale_summary": {
            "one_percent": cutoff_scale_summary(W_GRID, cutoff_1pct),
            "one_tenth_percent": cutoff_scale_summary(W_GRID, cutoff_0_1pct),
        },
        "limitations": [
            "Phi is approximated by its first 12 positive summands.",
            "The discrete sum is truncated at n=8192 and has no certified tail bound.",
            "The continuum integral uses trapezoid quadrature on v in [-6,6] with no certified error.",
            "Sign runs refer only to the 81 sampled w values; they do not certify zeros or signs between samples.",
            "The rate is a pointwise diagnostic and does not imply the integrated Poincare inequality.",
        ],
    }
    target = source.with_suffix(".json")
    text = json.dumps(receipt, indent=2) + "\n"
    target.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
