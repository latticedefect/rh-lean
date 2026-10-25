"""Exploratory finite Pólya form after removing derivative trial directions.

No RH, zero ordinates, positivity projection, or fitted coefficients are inputs.
All trial functions are even C-infinity windows. This is double-precision
quadrature, with unbounded integrals and prime sums truncated, NOT a certificate.
Single process; set OPENBLAS_NUM_THREADS=OMP_NUM_THREADS=MKL_NUM_THREADS=1.
"""

import hashlib
import json
from pathlib import Path

import numpy as np

from September06PolyaComparisonProbe import cinf_bump, mangoldt


def derivative_poly(a, k):
    p = np.array([1.0])
    for _ in range(k):
        q = np.zeros(len(p) + 1)
        q[:-1] += (a + 2 * np.arange(len(p))) * p
        q[1:] -= 2 * p
        p = q
    return p


POLYS = [(derivative_poly(4.5, k), derivative_poly(2.5, k))
         for k in (2, 4, 6, 8)]
CENTERS = (0.0, 0.35, 0.7, 1.05, 1.4)
WIDTH = 0.42


def phi_and_trials(w):
    u = np.abs(w)
    phi = np.zeros_like(u)
    derivatives = np.zeros((len(u), 4))
    # Evaluate Phi and derivatives directly only inside the trial support.
    inside = u < 2.0
    for n in range(1, 13):
        t = np.pi * n * n * np.exp(2 * u)
        common = np.pi * n * n * np.exp(2.5 * u - t)
        phi += common * (2 * t - 3)
        for j, (pa, pb) in enumerate(POLYS):
            ti = t[inside]
            derivatives[inside, j] += common[inside] * (
                2 * ti * np.polynomial.polynomial.polyval(ti, pa)
                - 3 * np.polynomial.polynomial.polyval(ti, pb)
            )
    ratio = np.zeros_like(derivatives)
    ratio[inside] = derivatives[inside] / phi[inside, None]
    z = (u - 1.4) / 0.6
    cutoff = np.ones_like(u)
    cutoff[z >= 1] = 0
    transition = (z > 0) & (z < 1)
    left = np.exp(-1 / z[transition])
    right = np.exp(-1 / (1 - z[transition]))
    cutoff[transition] = right / (left + right)
    columns = [ratio[:, j] * cutoff for j in range(4)]
    for c in CENTERS:
        b = cinf_bump((w - c) / WIDTH)
        if c:
            b += cinf_bump((w + c) / WIDTH)
        columns.append(b)
    return phi, np.column_stack(columns)


KNOTS = sorted(set([-3.0, -2.0, -1.4, 0.0, 1.4, 2.0, 3.0]
                   + [s * (c + d) for c in CENTERS
                      for d in (-WIDTH, 0.0, WIDTH) for s in (-1, 1)]))


def quadrature(knots, order):
    x, q = np.polynomial.legendre.leggauss(order)
    a, b = np.array(knots[:-1]), np.array(knots[1:])
    return ((a[:, None] + b[:, None]) / 2
            + (b - a)[:, None] * x / 2).ravel(), (
                (b - a)[:, None] * q / 2).ravel()


def eigs(q, c):
    cv, cu = np.linalg.eigh((c + c.T) / 2)
    # Report all eigenvalues and retained rank: rank truncation is not a bound.
    keep = cv > max(1e-12 * cv[-1], 1e-14)
    z = cu[:, keep] / np.sqrt(cv[keep])
    qr = z.T @ q @ z
    return {"eigenvalues": np.linalg.eigvalsh((qr + qr.T) / 2).tolist(),
            "covariance_eigenvalues": cv.tolist(), "rank": int(keep.sum())}


def run(order):
    w, qw = quadrature(KNOTS, order)
    phi, v = phi_and_trials(w)
    mass = 4 * qw * np.cosh(w / 2) * phi
    mean = mass @ v
    covariance = v.T @ (mass[:, None] * v) - np.outer(mean, mean)
    scale = np.sqrt(np.diag(covariance))
    covariance /= scale[:, None] * scale[None, :]

    def jump(shift):
        knots = sorted(set(KNOTS + [x - shift for x in KNOTS
                                   if -3 < x - shift < 3]))
        x, qx = quadrature(knots, order)
        ph, val = phi_and_trials(x)
        phs, vals = phi_and_trials(x + shift)
        diff = (val - vals) / scale
        return diff.T @ ((qx * ph * phs)[:, None] * diff)

    u, qu = quadrature([0.0, 0.5, 1.0, 2.0, 3.0, 4.0, 6.0], order)
    levy = np.zeros((9, 9))
    for shift, weight in zip(u, qu):
        levy += weight * np.exp(-shift / 2) / (-np.expm1(-2 * shift)) * jump(shift)
    prime = np.zeros_like(levy)
    prime_two = np.zeros_like(levy)
    for n, coefficient in enumerate(mangoldt(64)):
        if coefficient:
            term = coefficient / np.sqrt(n) * jump(np.log(n))
            prime += term
            if n == 2:
                prime_two = term
    q = levy + prime - covariance / 8
    rows = []
    for count in range(5):
        # Subtract the covariance projection of the five fixed bump trials
        # onto the first count derivative trials. Never alter the form Q.
        transform = np.zeros((9, 5))
        transform[4:] = np.eye(5)
        if count:
            transform[:count] = -np.linalg.solve(
                covariance[:count, :count], covariance[:count, 4:])
        cq = transform.T @ covariance @ transform
        qq = transform.T @ q @ transform
        rows.append({"derivative_modes_removed": count, **eigs(qq, cq)})
    return {"gauss_order_per_interval": order,
            "nu_mass": float(mass.sum()),
            "derivative_null_block_max_abs": float(np.abs(q[:4, :4]).max()),
            "derivative_mixed_block_max_abs": float(np.abs(q[:4, 4:]).max()),
            "deflated_bump_results": rows,
            "full_trial_space": eigs(q, covariance),
            "delete_n_equals_two": eigs(q - prime_two, covariance),
            "normalized_covariance": covariance.tolist(),
            "normalized_shifted_form": q.tolist(),
            "normalized_prime_two_form": prime_two.tolist()}


if __name__ == "__main__":
    cases = []
    for order in (16, 24, 36):
        result = run(order)
        cases.append(result)
        print(json.dumps({k: v for k, v in result.items()
                          if not k.startswith("normalized")}), flush=True)
    output = {"status": "exploratory floating-point data, not a Lean theorem",
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "parameters": {"w_interval": [-3, 3], "levy_u_interval": [0, 6],
                             "prime_end": 64, "theta_terms": 12,
                             "derivative_orders": [2, 4, 6, 8],
                             "derivative_cutoff_flat_radius": 1.4,
                             "derivative_cutoff_support_radius": 2.0,
                             "bump_centers": CENTERS, "bump_width": WIDTH},
              "cases": cases}
    Path(__file__).with_suffix(".json").write_text(json.dumps(output, indent=2) + "\n")
