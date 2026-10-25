"""Pólya jump energy over Pólya variance for oscillatory smooth even windows (2026-09-23).

Windows f_K(w) = bump(w / log 2) * cos(K w), K = 0 .. 64 (smooth, even, compact).
Energy (archimedean Lévy + prime) and variance under dnu ∝ cosh(w/2) Phi(w) dw use the
accepted probe `September06PolyaComparisonProbe.covariance_and_energy`, one window at a time.
Control: K = 0 at (1201, 5.0, 128) reproduces receipt 226's bump row.
Floating quadrature; the grid omits |d| < dw of the Lévy singularity, so E is underestimated.
"""

import hashlib
import importlib.util
import json
import math
import time
from pathlib import Path

import numpy as np

source = Path(__file__).resolve()
out = source.parent / "_out" / "228_oscillatory_window_energy_ratio.jsonl"
probe_path = (source.parent.parent.parent / "16_riemann_hypothesis" / "lean_rh_final" / "RHClose"
              / "verification" / "September06PolyaComparisonProbe.py")
spec = importlib.util.spec_from_file_location("polya_probe", probe_path)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)

width = math.log(2)
done = set()
if out.exists():
    for line in out.read_text().splitlines():
        r = json.loads(line)
        done.add((r["K"], r["count"], r["radius"]))


def window(K):
    def basis(z):
        z = np.asarray(z, dtype=float)
        return (probe.cinf_bump(z / width) * np.cos(K * z))[:, None]
    return basis


def row(K, count, radius, prime_end=128):
    t0 = time.time()
    _, _, _, cov, arch, prime, _ = probe.covariance_and_energy(count, radius, prime_end, window(K))
    var, ea, ep = float(cov[0, 0]), float(arch[0, 0]), float(prime[0, 0])
    e = ea + ep
    return {"K": K, "count": count, "radius": radius, "prime_end": prime_end,
            "variance": var, "arch_energy": ea, "prime_energy": ep, "energy": e,
            "energy_over_variance": e / var, "gap_defect": e - var / 8,
            "energy_minus_quarter_variance": e - var / 4, "secs": round(time.time() - t0, 2)}


cases = [(0, 1201, 5.0)]
for count in (2001, 4001):
    for K in (0, 2, 4, 8, 12, 16, 24, 32, 48, 64):
        cases.append((K, count, 2.0))

with out.open("a") as fh:
    for K, count, radius in cases:
        if (K, count, radius) in done:
            continue
        r = row(K, count, radius)
        r["source_sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
        fh.write(json.dumps(r) + "\n")
        fh.flush()
        print(f"K={K:3d} n={count} R={radius} E={r['energy']:.6e} Var={r['variance']:.6e} "
              f"E/Var={r['energy_over_variance']:.5f} E-Var/4={r['energy_minus_quarter_variance']:+.3e} "
              f"({r['secs']}s)", flush=True)
