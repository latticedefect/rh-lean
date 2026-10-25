"""Robustness of receipt 228's E/Var > 1/4 crossing (2026-09-23).

Same accepted probe. Varies radius (3.0), prime cutoff (1024), window width (log 2, log 3),
and the envelope (C-infinity bump vs Gaussian times bump). Floating quadrature.
"""

import hashlib
import importlib.util
import json
import math
from pathlib import Path

import numpy as np

source = Path(__file__).resolve()
out = source.parent / "_out" / "228a_oscillatory_window_robustness.jsonl"
probe_path = (source.parent.parent.parent / "16_riemann_hypothesis" / "lean_rh_final" / "RHClose"
              / "verification" / "September06PolyaComparisonProbe.py")
spec = importlib.util.spec_from_file_location("polya_probe", probe_path)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)


def window(K, width, envelope):
    def basis(z):
        z = np.asarray(z, dtype=float)
        env = probe.cinf_bump(z / width)
        if envelope == "gauss_bump":
            env = env * np.exp(-4 * (z / width) ** 2)
        return (env * np.cos(K * z))[:, None]
    return basis


with out.open("w") as fh:
    for envelope in ("bump", "gauss_bump"):
        for width in (math.log(2), math.log(3)):
            for K in (0, 32, 64, 96):
                for count, radius, prime_end in ((3001, 3.0, 1024),):
                    _, _, _, cov, arch, prime, _ = probe.covariance_and_energy(
                        count, radius, prime_end, window(K, width, envelope))
                    var, ea, ep = float(cov[0, 0]), float(arch[0, 0]), float(prime[0, 0])
                    r = {"envelope": envelope, "width": width, "K": K, "count": count, "radius": radius,
                         "prime_end": prime_end, "variance": var, "arch_energy": ea, "prime_energy": ep,
                         "energy_over_variance": (ea + ep) / var,
                         "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
                    fh.write(json.dumps(r) + "\n"); fh.flush()
                    print(f"{envelope:10s} width={width:.4f} K={K:3d} E/Var={(ea+ep)/var:.5f} "
                          f"arch={ea:.4e} prime={ep:.4e} Var={var:.4e}", flush=True)
