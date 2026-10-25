"""Full midpoint-aligned level-167 golden wave on every prime-power tooth.

This is a direct numerical probe of the mechanism in
GOLDEN_INTERFERENCE_WINDOW_KERNEL_2026-09-12.md sections 5--7.  It forms the
complete wave before squaring.  No scale is fitted, no positivity conclusion
is baked in, and no tail/error certification is claimed.
"""
from sage.all import gp, prime_range
from pathlib import Path
import json
import numpy as np


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "golden_complete_centered_wave_2026_09_12.sage"
OUT = HERE / "_out" / "golden_complete_centered_wave_2026_09_12.json"
CONTINUUM = HERE / "_out" / "golden_centered_interference_2026_09_12.json"


def prime_power_teeth(limit):
    rows = []
    for prime in prime_range(2, limit + 1):
        n = int(prime)
        while n <= limit:
            rows.append((n, int(prime)))
            n *= int(prime)
    return sorted(rows)


def phi(w):
    x = np.abs(np.asarray(w))
    ans = np.zeros_like(x)
    for n in range(1, 9):
        ans += (
            2 * np.pi**2 * n**4 * np.exp(4.5 * x)
            - 3 * np.pi * n**2 * np.exp(2.5 * x)
        ) * np.exp(-np.pi * n * n * np.exp(2 * x))
    return ans


def window(w, radius, frequency):
    w = np.asarray(w)
    z = w / radius
    ans = np.zeros_like(z)
    mask = np.abs(z) < 1
    ans[mask] = np.exp(1 - 1 / (1 - z[mask] ** 2)) * np.cos(frequency * w[mask])
    return ans


level = 167
teeth = prime_power_teeth(level)
indices = [n for n, _ in teeth]
base_primes = [p for _, p in teeth]

gp.eval("default(realprecision, 80); default(parisize, 600000000);")
gp.eval("mf=mfinit([167,2],0); E=mfeigenbasis(mf); F=E[1]; co=mfcoefs(F,167);")
minpoly_a2 = gp.eval("minpoly(co[3],x)").strip()
assert minpoly_a2 == "x^2 + x - 1"
gp.eval("roots=polroots(mfparams(F)[4]);")


def embedding_coefficient(n, embedding):
    value = gp.eval(
        "real(subst(lift(co[%d]),y,roots[%d]))" % (n + 1, embedding)
    ).strip()
    return float(value)


raw = np.array(
    [[embedding_coefficient(n, embedding) for n in indices] for embedding in (1, 2)]
)
unitary = raw / np.sqrt(np.asarray(indices, dtype=float))[None, :]
beta = np.log(np.asarray(base_primes, dtype=float)) / np.sqrt(
    np.asarray(indices, dtype=float)
)
amplitude_coefficients = unitary * np.sqrt(beta)[None, :]

continuum = json.loads(CONTINUUM.read_text())["continuum_fine"]
continuum_lookup = {
    (float(row["radius"]), float(row["frequency"])): row for row in continuum
}

t = np.linspace(-4.0, 4.0, 8001)
quadrature = np.full(len(t), t[1] - t[0])
quadrature[[0, -1]] *= 0.5
shifts = np.log(np.asarray(indices, dtype=float))
left = t[None, :] - shifts[:, None] / 2
right = t[None, :] + shifts[:, None] / 2
jump_weight = np.sqrt(phi(left) * phi(right))

rows = []
for radius, frequency in ((0.35, 0.0), (0.7, 0.0), (1.4, 0.0), (1.4, 12.0)):
    jumps = jump_weight * (
        window(right, radius, frequency) - window(left, radius, frequency)
    )
    tooth_norms = np.sum(quadrature[None, :] * jumps * jumps, axis=1)
    embedding_waves = amplitude_coefficients @ jumps
    rational_trace_wave = 0.5 * (embedding_waves[0] + embedding_waves[1])
    irrational_golden_wave = (embedding_waves[0] - embedding_waves[1]) / (
        2 * np.sqrt(5.0)
    )
    rational_photon_candidate = float(
        np.dot(quadrature, rational_trace_wave * rational_trace_wave)
    )
    golden_nonnegative_remainder = float(
        5.0
        * np.dot(quadrature, irrational_golden_wave * irrational_golden_wave)
    )
    born = float(
        0.5
        * sum(np.dot(quadrature, wave * wave) for wave in embedding_waves)
    )
    assert abs(
        born - rational_photon_candidate - golden_nonnegative_remainder
    ) < 1.0e-14
    diagonal = float(
        np.sum(0.5 * np.sum(amplitude_coefficients**2, axis=0) * tooth_norms)
    )
    cross = born - diagonal
    prime_energy = float(np.dot(beta, tooth_norms))
    target = continuum_lookup[(radius, frequency)]
    variance_eighth = float(target["variance_eighth"])
    arch = float(target["arch_energy"])
    deficit = variance_eighth - arch
    rows.append(
        {
            "radius": radius,
            "frequency": frequency,
            "variance_eighth": variance_eighth,
            "arch_energy": arch,
            "arch_deficit": deficit,
            "literal_prime_energy": prime_energy,
            "complete_born": born,
            "rational_trace_photon_candidate": rational_photon_candidate,
            "golden_nonnegative_remainder": golden_nonnegative_remainder,
            "embedding_square_decomposition_error": abs(
                born - rational_photon_candidate - golden_nonnegative_remainder
            ),
            "born_diagonal": diagonal,
            "born_cross_interference": cross,
            "actual_polya_residual": arch + prime_energy - variance_eighth,
            "born_plus_arch_minus_variance_eighth": born + arch - variance_eighth,
            "cross_minus_arch_kernel": cross - (arch - variance_eighth),
            "minus_cross_over_arch_deficit": (
                -cross / deficit if abs(deficit) > 1.0e-30 else None
            ),
            "born_over_prime_energy": born / prime_energy,
            "rational_trace_over_variance_eighth": (
                rational_photon_candidate / variance_eighth
            ),
            "rational_trace_plus_arch_minus_variance_eighth": (
                rational_photon_candidate + arch - variance_eighth
            ),
            "diagonal_over_prime_energy": diagonal / prime_energy,
        }
    )

receipt = {
    "status": "floating-point full-wave probe; no fitted scale or certified tails",
    "level": level,
    "minpoly_a2": minpoly_a2,
    "fricke_sign": int(round(raw[0, indices.index(level)])),
    "support": "every prime power n <= 167",
    "teeth": indices,
    "tooth_count": len(indices),
    "coefficient_convention": "sqrt(Lambda(n)/sqrt(n)) * a_n/sqrt(n)",
    "embedding_average": "equal average of the two real Q(sqrt(5)) embeddings",
    "midpoint_aligned": True,
    "complete_wave_formed_before_square": True,
    "rows": rows,
    "scope": (
        "Tests whether the full off-diagonal midpoint interference numerically matches "
        "the archimedean deficit in the exact Polya target. It does not assume or prove "
        "that identification, an all-level limit, or RH."
    ),
}
OUT.write_text(json.dumps(receipt, indent=2, default=int) + "\n")
print("teeth", len(indices), "Fricke", receipt["fricke_sign"])
for row in rows:
    print(row)
print("receipt", OUT)
