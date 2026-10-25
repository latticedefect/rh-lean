"""Small exploratory comparisons for the accepted Polya weighted energy.

This is floating-point evidence, not a proof or a certified lower bound.  It
keeps every grid at or below 401 points.  Run with single-thread BLAS, e.g.

  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
    python3 September06PolyaComparisonProbe.py
"""

import hashlib
import json
from pathlib import Path

import numpy as np


def phi_and_second(points):
    """The same 12-term positive-side evaluator as the accepted earlier probe."""
    u = np.abs(np.asarray(points, dtype=float))
    value = np.zeros_like(u)
    second = np.zeros_like(u)
    for n in range(1, 13):
        t = np.pi * n * n * np.exp(2 * u)
        first = 2 * np.pi**2 * n**4 * np.exp(4.5 * u - t)
        other = 3 * np.pi * n * n * np.exp(2.5 * u - t)
        value += first - other
        second += first * ((4.5 - 2 * t) ** 2 - 4 * t)
        second -= other * ((2.5 - 2 * t) ** 2 - 4 * t)
    return value, second


def log_phi(points):
    """Log(Phi) from its positive summands, without subtractive cancellation."""
    u = np.abs(np.asarray(points, dtype=float))
    terms = []
    for n in range(1, 13):
        t = np.pi * n * n * np.exp(2 * u)
        bracket = 2 * np.pi * n * n * np.exp(2 * u) - 3
        terms.append(
            np.log(np.pi * n * n) + 2.5 * u - t + np.log(bracket)
        )
    terms = np.stack(terms)
    maximum = np.max(terms, axis=0)
    return maximum + np.log(np.sum(np.exp(terms - maximum), axis=0))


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


def cinf_bump(z):
    """A standard compact C-infinity bump supported on abs(z)<1."""
    z = np.asarray(z, dtype=float)
    out = np.zeros_like(z)
    inside = np.abs(z) < 1
    out[inside] = np.exp(1 - 1 / (1 - z[inside] ** 2))
    return out


def polynomial_basis(points):
    w = np.asarray(points, dtype=float)
    return np.column_stack([w ** (2 * j) for j in range(1, 6)])


def gaussian_basis(points):
    w = np.asarray(points, dtype=float)
    return np.column_stack([np.exp(-a * w * w) for a in (0.2, 0.5, 1.0, 2.0, 5.0)])


def compact_even_bump_basis(points):
    w = np.asarray(points, dtype=float)
    width = 0.42
    columns = []
    for center in (0.0, 0.35, 0.70, 1.05, 1.40):
        if center == 0:
            columns.append(cinf_bump(w / width))
        else:
            columns.append(
                cinf_bump((w - center) / width) + cinf_bump((w + center) / width)
            )
    return np.column_stack(columns)


def covariance_and_energy(count, radius, prime_end, basis_fn):
    w = np.linspace(-radius, radius, count)
    dw = w[1] - w[0]
    quadrature = np.full(count, dw)
    quadrature[[0, -1]] *= 0.5
    phi, _ = phi_and_second(w)
    values = basis_fn(w)

    stationary_mass = quadrature * np.cosh(w / 2) * phi
    total = stationary_mass.sum()
    nu = stationary_mass / total
    centered = values - nu @ values
    covariance = centered.T @ (nu[:, None] * centered)

    distance = np.abs(w[:, None] - w[None, :])
    mask = distance > 0
    kernel = np.zeros_like(distance)
    kernel[mask] = np.exp(-distance[mask] / 2) / (-np.expm1(-2 * distance[mask]))
    edge = kernel * (phi * quadrature)[:, None] * (phi * quadrature)[None, :] / 2
    differences = values[:, None, :] - values[None, :, :]
    arch = np.einsum("ij,ija,ijb->ab", edge, differences, differences, optimize=True)

    prime = np.zeros_like(arch)
    von_mangoldt = mangoldt(prime_end)
    for n in range(2, prime_end + 1):
        if von_mangoldt[n] == 0:
            continue
        shifted = w + np.log(n)
        shifted_phi, _ = phi_and_second(shifted)
        difference = values - basis_fn(shifted)
        weight = quadrature * phi * shifted_phi * von_mangoldt[n] / np.sqrt(n)
        prime += difference.T @ (weight[:, None] * difference)
    return w, quadrature, phi, covariance, arch, prime, total


def generalized_eigenvalues(energy, covariance):
    covariance = (covariance + covariance.T) / 2
    energy = (energy + energy.T) / 2
    cvals, cvecs = np.linalg.eigh(covariance)
    keep = cvals > max(cvals[-1] * 1e-11, 1e-15)
    whitener = cvecs[:, keep] / np.sqrt(cvals[keep])[None, :]
    reduced = whitener.T @ energy @ whitener
    return np.linalg.eigvalsh((reduced + reduced.T) / 2), cvals, int(keep.sum())


def rayleigh(values, w, quadrature, phi, covariance_weight, arch_edge, prime_end):
    mean = np.sum(covariance_weight * values)
    variance = np.sum(covariance_weight * (values - mean) ** 2)
    difference = values[:, None] - values[None, :]
    arch = np.sum(arch_edge * difference * difference)
    prime = 0.0
    von_mangoldt = mangoldt(prime_end)
    for n in range(2, prime_end + 1):
        if von_mangoldt[n] == 0:
            continue
        shifted = w + np.log(n)
        shifted_phi, shifted_second = phi_and_second(shifted)
        shifted_values = np.divide(
            shifted_second,
            shifted_phi,
            out=np.zeros_like(shifted_phi),
            where=shifted_phi > 1e-280,
        )
        weight = quadrature * phi * shifted_phi * von_mangoldt[n] / np.sqrt(n)
        prime += np.sum(weight * (values - shifted_values) ** 2)
    return {
        "variance": float(variance),
        "arch_rayleigh": float(arch / variance),
        "prime_rayleigh_increment": float(prime / variance),
        "full_rayleigh": float((arch + prime) / variance),
    }


def run_case(count, radius, prime_end, name, basis_fn):
    w, q, phi, covariance, arch, prime, total = covariance_and_energy(
        count, radius, prime_end, basis_fn
    )
    arch_eigs, cvals, rank = generalized_eigenvalues(arch, covariance)
    prime_eigs, _, _ = generalized_eigenvalues(prime, covariance)
    full_eigs, _, _ = generalized_eigenvalues(arch + prime, covariance)

    distance = np.abs(w[:, None] - w[None, :])
    mask = distance > 0
    kernel = np.zeros_like(distance)
    kernel[mask] = np.exp(-distance[mask] / 2) / (-np.expm1(-2 * distance[mask]))
    arch_edge = kernel * (phi * q)[:, None] * (phi * q)[None, :] / 2
    _, second = phi_and_second(w)
    ratio = np.divide(second, phi, out=np.zeros_like(phi), where=phi > 1e-280)
    stationary_weight = q * np.cosh(w / 2) * phi / total

    return {
        "grid_points": count,
        "radius": radius,
        "prime_end": prime_end,
        "basis": name,
        "retained_covariance_rank": rank,
        "covariance_eigenvalues": cvals.tolist(),
        "arch_ritz_eigenvalues": arch_eigs.tolist(),
        "prime_ritz_eigenvalues": prime_eigs.tolist(),
        "full_ritz_eigenvalues": full_eigs.tolist(),
        "stationary_half_mass_S": float(total),
        "target": float(2 * total * total),
        "phi_second_over_phi": rayleigh(
            ratio, w, q, phi, stationary_weight, arch_edge, prime_end
        ),
    }


def folded_kernel_grid_min(maximum=4.0, count=401):
    a = np.linspace(0, maximum, count)
    aa, bb = np.meshgrid(a, a, indexing="ij")
    difference = np.abs(aa - bb)
    total = aa + bb
    kd = np.full_like(difference, np.inf)
    positive_difference = difference > 0
    kd[positive_difference] = np.exp(-difference[positive_difference] / 2) / (
        -np.expm1(-2 * difference[positive_difference])
    )
    ks = np.full_like(total, np.inf)
    positive_total = total > 0
    ks[positive_total] = np.exp(-total[positive_total] / 2) / (
        -np.expm1(-2 * total[positive_total])
    )
    ratio = (kd + ks) / (4 * np.cosh(aa / 2) * np.cosh(bb / 2))
    index = np.unravel_index(np.argmin(ratio), ratio.shape)
    return {
        "box": [0.0, maximum],
        "grid_points_per_axis": count,
        "minimum_ratio": float(ratio[index]),
        "argmin": [float(aa[index]), float(bb[index])],
        "warning": "Grid exploration only; the exact analytic obstruction is recorded separately.",
    }


def log_integral_nonnegative(log_weight, factor):
    """Log of a finite quadrature sum with nonnegative factors."""
    factor = np.asarray(factor)
    use = (factor > 0) & np.isfinite(log_weight)
    if not np.any(use):
        return -np.inf
    terms = np.asarray(log_weight)[use] + np.log(factor[use])
    maximum = np.max(terms)
    return float(maximum + np.log(np.sum(np.exp(terms - maximum))))


def offcenter_even_bump_quotients(
    centers=(0.5, 1.0, 1.5, 2.0),
    prime_ends=(2, 4, 8, 16, 64),
    width=0.24,
    radius=2.6,
    count=401,
):
    """Rayleigh quotients for individual smooth even bumps, using log Phi weights."""
    w = np.linspace(-radius, radius, count)
    dw = w[1] - w[0]
    q = np.full(count, dw)
    q[[0, -1]] *= 0.5
    logq = np.log(q)
    logph = log_phi(w)

    log_stationary = logq + np.log(np.cosh(w / 2)) + logph
    stationary_max = np.max(log_stationary)
    stationary_raw = np.exp(log_stationary - stationary_max)
    stationary = stationary_raw / stationary_raw.sum()

    distance = np.abs(w[:, None] - w[None, :])
    positive_distance = distance > 0
    log_kernel = np.full_like(distance, -np.inf)
    log_kernel[positive_distance] = (
        -distance[positive_distance] / 2
        - np.log(-np.expm1(-2 * distance[positive_distance]))
    )
    log_arch_weight = (
        log_kernel
        + logph[:, None]
        + logph[None, :]
        + logq[:, None]
        + logq[None, :]
        - np.log(2)
    )

    vm = mangoldt(max(prime_ends))
    rows = []
    for center in centers:
        values = cinf_bump((w - center) / width) + cinf_bump((w + center) / width)
        mean = float(stationary @ values)
        variance = float(stationary @ ((values - mean) ** 2))
        differences = values[:, None] - values[None, :]
        log_arch = log_integral_nonnegative(log_arch_weight, differences * differences)
        arch = float(np.exp(log_arch) / variance)

        prime_logs = []
        cumulative = {}
        for n in range(2, max(prime_ends) + 1):
            if vm[n] == 0:
                if n in prime_ends:
                    cumulative[n] = float(
                        np.exp(np.logaddexp.reduce(prime_logs)) / variance
                        if prime_logs
                        else 0.0
                    )
                continue
            shift = np.log(n)
            shifted = w + shift
            shifted_values = cinf_bump((shifted - center) / width) + cinf_bump(
                (shifted + center) / width
            )
            diff = values - shifted_values
            log_weight = (
                logq
                + logph
                + log_phi(shifted)
                + np.log(vm[n] / np.sqrt(n))
            )
            prime_logs.append(log_integral_nonnegative(log_weight, diff * diff))
            if n in prime_ends:
                cumulative[n] = float(np.exp(np.logaddexp.reduce(prime_logs)) / variance)
        rows.append(
            {
                "center": center,
                "width": width,
                "variance_nu": variance,
                "arch_rayleigh": arch,
                "prime_rayleigh_increment_by_cutoff": {
                    str(end): cumulative[end] for end in prime_ends
                },
                "full_rayleigh_by_cutoff": {
                    str(end): arch + cumulative[end] for end in prime_ends
                },
            }
        )
    return {
        "grid_points": count,
        "radius": radius,
        "evaluation": "12-term positive-summand log(Phi), log-sum-exp quadrature",
        "bumps": rows,
        "warning": "Exploratory finite-grid values only; fixed finite cutoffs do not establish an asymptotic theorem.",
    }


def main():
    cases = []
    for count in (201, 401):
        for name, basis_fn in (
            ("even_polynomials_degrees_2_to_10", polynomial_basis),
            ("five_even_gaussians", gaussian_basis),
            ("five_compact_even_Cinf_bumps", compact_even_bump_basis),
        ):
            cases.append(run_case(count, 2.0, 64, name, basis_fn))

    source = Path(__file__)
    receipt = {
        "status": "EXPLORATORY FLOATING-POINT EVIDENCE; NOT A LOWER-BOUND OR RH PROOF",
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "thread_policy": "Run with OPENBLAS/OMP/MKL/VECLIB/NUMEXPR thread counts all equal to 1.",
        "normalization": {
            "arch_kernel": "K(u)=exp(-u/2)/(1-exp(-2u))",
            "stationary_probability": "nu(dw)=4*cosh(w/2)*Phi(w)dw on R",
            "target": "D(f)/Var_nu(f) >= 1/8",
        },
        "source_inputs": {
            "September06PolyaGapProbe.py_sha256": "0da48af73f86aaebfa4e3a7c79fbf962528f0679852a3fbf92418f865496dbe9",
            "September06PolyaGapProbe.json_sha256": "9cb7ab5c2a118e9be21ff9cf02edf682318ea0194f2541d77ba7f25913f89062",
            "PolyaWeightedIdentity.lean_sha256": "c96d4c39ad23a6cd5136ec5860999e55bedebb773f2198dbf6b730996326834e",
            "WeightedWeilIdentity.lean_sha256": "37c7c9ce2237fcdcb8bec5119d11966cbf0e8ed3f6ffad4c5ba79aceda4f15ab",
            "WeightedJumpIdentity.lean_sha256": "0f224a94078b1023d1151a2fa5523152767c3cc3171a44fdee5d6106dc43c18f",
        },
        "exact_pointwise_obstruction": {
            "point": ["a=0", "b=log(4)"],
            "folded_arch_kernel_left": "K(|a-b|)+K(a+b)=2*K(log 4)=16/15",
            "product_kernel_right": "4*cosh(a/2)*cosh(b/2)=5",
            "ratio": "16/75 < 1",
            "general_ratio_at_a_zero": "K(b)/(2*cosh(b/2)) = q/((1-q)*(1+q)^2), q=exp(-b), tending to 0",
            "strictly_interior_point": ["a=4*log(2)", "b=2*log(2)"],
            "interior_folded_left": "K(2*log 2)+K(6*log 2)=8/15+512/4095=2696/4095",
            "interior_product_right": "4*cosh(2*log 2)*cosh(log 2)=85/8",
        },
        "folded_kernel_grid": folded_kernel_grid_min(),
        "offcenter_even_bumps": offcenter_even_bump_quotients(),
        "ritz_tests": cases,
        "limitations": [
            "Ordinary trapezoid quadrature has no certified error sign or tail bound.",
            "Every Ritz minimum is an upper bound on the full-space infimum, never a lower bound.",
            "The 12-term Phi evaluator and prime cutoff are finite floating approximations.",
            "The off-center tests normalize quadrature on [-2.6,2.6]; they have no certified tail error.",
            "The Phi-second-over-Phi evaluator uses zero after numerical underflow, as in the earlier probe.",
        ],
    }
    target = source.with_suffix(".json")
    target.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
