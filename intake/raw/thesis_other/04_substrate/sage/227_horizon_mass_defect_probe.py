"""Audit the diagonal mass target of the normalized Householder candidate.

This uses the complete prime-power V-to-T subtraction and the raw mass
kernel M(m,n)=sigma_1(gcd(m,n)) when mn is square, zero otherwise.
No Brandt class remainder is assumed to vanish. Continuum quadrature and
finite coefficients are floating diagnostics; this is not an RH proof.
"""

from pathlib import Path
import hashlib
import importlib.util
import json
import math
import numpy as np


SOURCE = Path(__file__).resolve()
PROBE_PATH = (SOURCE.parent.parent.parent / "16_riemann_hypothesis" /
              "lean_rh_final/RHClose/verification/September06PolyaComparisonProbe.py")
spec = importlib.util.spec_from_file_location("polya_probe", PROBE_PATH)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)
WIDTH = math.log(2)


def basis(u):
    u = np.asarray(u, dtype=float)
    bump = probe.cinf_bump(u / WIDTH)
    return np.column_stack((bump, u * u * bump))


def continuum_mass(radius, count):
    # L2(du) form of the shell-to-V Householder reflection. The V-mass
    # direction tends to exp(-u)/sqrt(int_0^R exp(-2u)du).
    du = radius / count
    u = (np.arange(count) + 0.5) * du
    rho = 4 * np.cosh(u / 2) * probe.phi_and_second(u)[0]
    weight = rho * du
    total = weight.sum()
    profiles = basis(u)
    x = np.sqrt(total * weight)[:, None] * (
        profiles - (weight @ profiles / total)[None, :])
    a = np.sqrt(weight / total)
    b = np.exp(-u) * math.sqrt(du / ((1 - math.exp(-2 * radius)) / 2))
    # Midpoint integration approximates the norm of b; normalize it so
    # the finite quadrature reflection remains exactly orthogonal.
    b /= np.linalg.norm(b)
    d = a - b
    y = x - 2 * d[:, None] * (d @ x)[None, :] / float(d @ d)
    covariance = x.T @ x
    orientation = 0.5 * (y.T @ y)
    coherent = 0.5 * y.T @ ((1 + 1 / np.cosh(u / 2))[:, None] * y)
    assert np.max(np.abs(orientation - covariance / 2)) < 1e-12
    return {"radius": radius, "grid": count, "half_mass": float(total),
            "horizon_covariance": covariance.tolist(),
            "orientation_mass": orientation.tolist(),
            "coherent_mass": coherent.tolist(),
            "coherent_loss": (covariance - coherent).tolist()}


def prime_power_labels(level, radius):
    composite = np.zeros(level, dtype=bool)
    labels = []
    cutoff = level * math.exp(-radius)
    for q in range(2, level):
        if composite[q]:
            continue
        composite[2 * q::q] = True
        n, exponent = q, 1
        while n < level:
            if n > cutoff:
                labels.append((n, q, exponent))
            n *= q
            exponent += 1
    return sorted(labels)


def finite_mass(level, radius):
    labels = prime_power_labels(level, radius)
    n = np.array([t[0] for t in labels], dtype=float)
    masses = np.array([q ** (a - 1) + q ** a for _, q, a in labels], dtype=float)
    u = np.log(level / n)
    weights = (np.array([math.log(q) for _, q, _ in labels]) / n *
               4 * np.cosh(u / 2) * probe.phi_and_second(u)[0])
    total = float(weights.sum())
    profiles = basis(u)
    x = np.sqrt(total * weights)[:, None] * (
        profiles - (weights @ profiles / total)[None, :])
    a = np.sqrt(weights / total)
    b = np.sqrt(masses / masses.sum())
    d = a - b
    y = x - 2 * d[:, None] * (d @ x)[None, :] / float(d @ d)
    c = y / np.sqrt(2 * masses)[:, None]
    raw = {}
    kernels = {}
    sigma = {1: 1}
    for value, (tooth, q, exponent) in zip(c, labels):
        raw[tooth] = raw.get(tooth, np.zeros(2)) + value
        kernels[tooth] = q if exponent % 2 else 1
        sigma[tooth] = (q ** (exponent + 1) - 1) // (q - 1)
        if exponent >= 2:
            low = q ** (exponent - 2)
            raw[low] = raw.get(low, np.zeros(2)) - value
            kernels[low] = q if exponent % 2 else 1
            sigma[low] = (q ** (exponent - 1) - 1) // (q - 1)
        for power in range(exponent + 1):
            sigma[q ** power] = (q ** (power + 1) - 1) // (q - 1)
    groups = {}
    for tooth in raw:
        groups.setdefault(kernels[tooth], []).append(tooth)
    orientation = np.zeros((2, 2))
    coherent = np.zeros((2, 2))
    unsplit = np.zeros((2, 2))
    for block in groups.values():
        values = np.array([raw[n] for n in block])
        distance = np.log(level / np.asarray(block, dtype=float))
        den = np.sqrt(2 * np.cosh(distance / 2))
        forward = values * (np.exp(distance / 4) / den)[:, None]
        reflected = values * (np.exp(-distance / 4) / den)[:, None]
        mass = np.array([[sigma[math.gcd(m, n)] for n in block] for m in block], dtype=float)
        orientation += forward.T @ mass @ forward + reflected.T @ mass @ reflected
        coherent += (forward + reflected).T @ mass @ (forward + reflected)
        unsplit += values.T @ mass @ values
    covariance = x.T @ x
    assert np.max(np.abs(unsplit - covariance / 2)) < 1e-12
    assert np.max(np.abs(masses @ c)) < 1e-8
    return {"P": level, "teeth": len(labels), "radius": radius,
            "horizon_covariance": covariance.tolist(),
            "orientation_mass": orientation.tolist(),
            "coherent_mass": coherent.tolist(),
            "power_orientation_correction": (orientation - covariance / 2).tolist()}


def main():
    _, _, _, variance, levy, prime, _ = probe.covariance_and_energy(1201, 5.0, 128, basis)
    energy = levy + prime
    defect_convergence = []
    for count in (801, 1201, 1601, 2401, 3201):
        _, _, _, cov, arch, primes, total = probe.covariance_and_energy(count, 5.0, 128, basis)
        defect_convergence.append({"grid": count, "stationary_mass": float(total),
                                   "gap_defect_diagonal": np.diag(arch + primes - cov / 8).tolist()})
    continuum = [continuum_mass(r, n) for r in (WIDTH, 2.0, 4.0)
                 for n in (20000, 40000)]
    finite = [finite_mass(p, WIDTH) for p in (1009, 1601, 10007, 100003)]
    for row in continuum + finite:
        row["orientation_mass_over_target_energy"] = (
            np.diag(row["orientation_mass"]) / np.diag(energy)).tolist()
        row["coherent_mass_over_target_covariance"] = (
            np.diag(row["coherent_mass"]) / np.diag(variance / 4)).tolist()
    receipt = SOURCE.parent / "_out/226_tolerant_horizon_energy_probe.json"
    measured = json.loads(receipt.read_text())
    comparisons = []
    for finite_row in finite[:2]:
        old = next(row for row in measured["rows"] if int(row["P"]) == finite_row["P"])
        comparisons.append({"P": finite_row["P"], "windows": {
            name: {
                "actual_orientation_minus_mass_over_energy":
                    old["windows"][name]["photon_clipped_half_orientation_over_polya_energy"] -
                    finite_row["orientation_mass_over_target_energy"][i],
                "actual_coherent_minus_mass_over_covariance":
                    old["windows"][name]["photon_clipped_half_coherent_over_quarter_variance"] -
                    finite_row["coherent_mass_over_target_covariance"][i],
            } for i, name in enumerate(("smooth_even_bump", "u_squared_times_bump"))}})
    result = {"scope": "Mass-kernel diagnostic, not actual trace convergence or RH.",
              "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
              "polya_variance": variance.tolist(), "polya_energy": energy.tolist(),
              "polya_gap_defect_quadrature_convergence": defect_convergence,
              "continuum": continuum, "finite_complete_prime_power_mass": finite,
              "measured_cusp_remainders_from_226": comparisons}
    out = SOURCE.parent / "_out/227_horizon_mass_defect_probe.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    for row in continuum + finite:
        label = row["P"] if "P" in row else (row["radius"], row["grid"])
        print(label,
              "orientation/E", row["orientation_mass_over_target_energy"],
              "coherent/(Var/4)", row["coherent_mass_over_target_covariance"], flush=True)
    print("Pólya defect quadrature", defect_convergence, flush=True)
    print("wrote", out)


if __name__ == "__main__":
    main()
