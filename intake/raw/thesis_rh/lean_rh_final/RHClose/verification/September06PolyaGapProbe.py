"""Floating-point probe of a proposed Pólya-weighted jump form, not a proof.

The continuous jump kernel is exp(-t/2)/(1-exp(-2t)); the prime jumps use
Lambda(n)/sqrt(n). This tests the candidate ground-state normalization and a
small even test space. No certified quadrature, infinite-prime tail bound,
domain theorem, or lower spectral bound is asserted.
"""
import json
from pathlib import Path
import numpy as np


def phi_and_second(points):
    u = np.abs(np.asarray(points))
    value = np.zeros_like(u)
    second = np.zeros_like(u)
    for n in range(1, 13):
        t = np.pi * n * n * np.exp(2 * u)
        first = 2 * np.pi ** 2 * n ** 4 * np.exp(4.5 * u - t)
        other = 3 * np.pi * n * n * np.exp(2.5 * u - t)
        value += first - other
        second += first * ((4.5 - 2 * t) ** 2 - 4 * t)
        second -= other * ((2.5 - 2 * t) ** 2 - 4 * t)
    return value, second


def basis(points):
    ph, second = phi_and_second(points)
    ratio = np.divide(second, ph, out=np.zeros_like(ph), where=ph > 1e-280)
    return np.column_stack([points ** 2, points ** 4, points ** 6, ratio])


def mangoldt(end):
    result = np.zeros(end + 1)
    composite = np.zeros(end + 1, dtype=bool)
    for p in range(2, end + 1):
        if not composite[p]:
            composite[2 * p::p] = True
            power = p
            while power <= end:
                result[power] = np.log(p)
                power *= p
    return result


def probe(count, radius=2.0, prime_end=64):
    w = np.linspace(-radius, radius, count)
    dw = w[1] - w[0]
    quadrature = np.full(count, dw)
    quadrature[[0, -1]] *= 0.5
    phi, _ = phi_and_second(w)
    f = basis(w)
    unnormalized = quadrature * np.cosh(w / 2) * phi
    total = unnormalized.sum()
    nu = unnormalized / total
    mean = nu @ f
    centered = f - mean
    covariance = centered.T @ (nu[:, None] * centered)
    distance = np.abs(w[:, None] - w[None, :])
    mask = distance > 0
    kernel = np.zeros_like(distance)
    kernel[mask] = np.exp(-distance[mask] / 2) / (-np.expm1(-2 * distance[mask]))
    edge = kernel * (phi * quadrature)[:, None] * (phi * quadrature)[None, :] / 2
    energy = np.zeros((4, 4))
    for a in range(4):
        da = f[:, a, None] - f[None, :, a]
        for b in range(a, 4):
            db = f[:, b, None] - f[None, :, b]
            energy[a, b] = np.sum(edge * da * db)
            energy[b, a] = energy[a, b]
    coeff = mangoldt(prime_end)
    for n in range(2, prime_end + 1):
        if coeff[n] == 0:
            continue
        shifted = w + np.log(n)
        shifted_phi, _ = phi_and_second(shifted)
        diff = f - basis(shifted)
        weight = quadrature * phi * shifted_phi * coeff[n] / np.sqrt(n)
        energy += diff.T @ (weight[:, None] * diff)
    # The first three polynomial modes and the known formal null direction
    # are reported separately to avoid interpreting near dependence as a gap.
    chol = np.linalg.cholesky(covariance[:3, :3])
    transformed = np.linalg.solve(chol, energy[:3, :3])
    transformed = np.linalg.solve(chol, transformed.T).T
    eigenvalues = np.linalg.eigvalsh((transformed + transformed.T) / 2)
    ratio = energy[3, 3] / covariance[3, 3]
    return {'grid_points': count, 'radius': radius, 'prime_end': prime_end,
            'S': float(total), 'target_2S_squared': float(2 * total ** 2),
            'polynomial_subspace_rayleigh_eigenvalues': eigenvalues.tolist(),
            'Phi_second_over_Phi_rayleigh': float(ratio),
            'formal_null_mode_mean_expected_one_quarter': float(mean[3]),
            'warning': 'Uncertified finite quadrature. Subspace minima are not global lower bounds.'}


results = [probe(n) for n in [401, 801, 1601]]
receipt = {'status': 'EXPLORATORY, NOT LEAN OR INTERVAL CERTIFIED',
           'candidate': 'D_Phi(f) >= (1/8) Var_nu(f), nu=4 cosh(w/2) Phi(w) dw, even f',
           'tests': results,
           'limitations': ['No construction of the renormalized infinite Weil operator.',
                           'No proof of the proposed ground-state identity.',
                           'No certified quadrature or truncation errors.',
                           'No evidence about all even functions from this finite test space.']}
Path(__file__).with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
