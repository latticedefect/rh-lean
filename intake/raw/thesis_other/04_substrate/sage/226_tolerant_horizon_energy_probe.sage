"""Same-coefficient energy test for the post-rank horizon-to-V adapter.

Reuses the Householder coefficients of receipt 225.  For each tested smooth
even window, computes both the photon-free Brandt V trace norm and the
unnormalized q=2 Brandt Dirichlet trace from exact PARI newform coefficient
fields, then compares them with the Pólya variance and total jump energy.
This is a floating diagnostic after exact algebraic trace construction, not
an all-window estimate or RH proof.
"""

from sage.all import BrandtModule, QQ, NumberField, PolynomialRing, factor, gp, matrix, identity_matrix, sigma
from pathlib import Path
import hashlib
import importlib.util
import json
import math
import numpy as np

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "226_tolerant_horizon_energy_probe.json"
probe_path = source.parent.parent.parent / "16_riemann_hypothesis" / "lean_rh_final" / "RHClose" / "verification" / "September06PolyaComparisonProbe.py"
spec = importlib.util.spec_from_file_location("polya_probe", probe_path)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)

R = PolynomialRing(QQ, "y")
width = math.log(2)
rows = []


def parse(s):
    return R(s.replace("^", "**"))


def bump(z):
    return probe.cinf_bump(np.asarray(z, dtype=float) / width)


def basis(z):
    z = np.asarray(z, dtype=float)
    b = bump(z)
    return np.column_stack((b, z * z * b))


def phi_scalar(u):
    return float(probe.phi_and_second(np.asarray([u]))[0][0])


# The same two bona fide smooth even compact windows used by receipt 225.
_, _, _, variance, arch, prime, _ = probe.covariance_and_energy(
    1201, 5.0, 128, basis
)
polya_energy = arch + prime
window_names = ("smooth_even_bump", "u_squared_times_bump")

for P in (1009, 1601):
    labels = []
    for n in range(P // 2 + 1, P):
        fac = list(factor(n))
        if len(fac) == 1:
            q, a = fac[0]
            labels.append((n, int(q), int(a)))
    N = len(labels)
    raw_indices = sorted(set(n for n, _, _ in labels) |
                         {q ** (a - 2) for _, q, a in labels if a >= 2})
    raw_pos = {n: i for i, n in enumerate(raw_indices)}
    masses = np.asarray([q ** (a - 1) + q ** a for _, q, a in labels], dtype=float)
    u = np.asarray([math.log(P / n) for n, _, _ in labels])
    weights = np.asarray([
        math.log(q) / n * 4 * math.cosh(float(t) / 2) * phi_scalar(float(t))
        for (n, q, _), t in zip(labels, u)
    ])
    W = float(weights.sum())
    a_vec = np.sqrt(weights / W)
    b_vec = np.sqrt(masses / masses.sum())
    diff = a_vec - b_vec
    house = np.eye(N) if np.linalg.norm(diff) < 1e-12 else np.eye(N) - 2 * np.outer(diff, diff) / float(diff @ diff)

    G = matrix(QQ, N, N, 0)
    D = matrix(QQ, N, N, 0)
    Graw = matrix(QQ, len(raw_indices), len(raw_indices), 0)
    controls = (2, 3, 5, 7)
    Gctrl = matrix(QQ, len(controls), len(controls), 0)
    Dctrl = matrix(QQ, len(controls), len(controls), 0)
    gp.eval(f"mf=mfinit([{P},2],0); E=mfeigenbasis(mf);")
    orbit_count = int(gp.eval("#E"))
    cusp_degree_sum = 0
    for orbit in range(1, orbit_count + 1):
        fpoly = parse(gp.eval(f"mfparams(E[{orbit}])[4]"))
        degree = int(fpoly.degree())
        cusp_degree_sum += degree
        K = NumberField(fpoly, "a")
        alpha = K.gen()
        gp.eval(f"co=mfcoefs(E[{orbit}],{P-1});")
        poly2 = parse(gp.eval("lift(co[3])").strip()) % fpoly
        a2 = K(poly2)
        V = matrix(QQ, N, degree, 0)
        Vctrl = matrix(QQ, len(controls), degree, 0)
        Vraw = matrix(QQ, len(raw_indices), degree, 0)
        for row, (n, q, exponent) in enumerate(labels):
            poly = parse(gp.eval(f"lift(co[{n+1}])").strip())
            if exponent >= 2:
                poly -= parse(gp.eval(f"lift(co[{q**(exponent-2)+1}])").strip())
            poly %= fpoly
            for j in range(degree):
                V[row, j] = QQ(poly[j])
        for row, q in enumerate(controls):
            poly = parse(gp.eval(f"lift(co[{q+1}])").strip()) % fpoly
            for j in range(degree):
                Vctrl[row, j] = QQ(poly[j])
        for row, n in enumerate(raw_indices):
            poly = parse(gp.eval(f"lift(co[{n+1}])").strip()) % fpoly
            for j in range(degree):
                Vraw[row, j] = QQ(poly[j])
        H0 = matrix(QQ, degree, degree, lambda i, j: QQ((alpha ** (i + j)).trace()))
        H2 = matrix(QQ, degree, degree, lambda i, j: QQ(((3 - a2) * alpha ** (i + j)).trace()))
        G += V * H0 * V.transpose()
        D += V * H2 * V.transpose()
        Gctrl += Vctrl * H0 * Vctrl.transpose()
        Dctrl += Vctrl * H2 * Vctrl.transpose()
        Graw += Vraw * H0 * Vraw.transpose()

    brandt = BrandtModule(P)
    brandt_height = int(brandt.dimension())
    assert cusp_degree_sum == brandt_height - 1
    Bctrl = {q: matrix(QQ, brandt.hecke_matrix(q)) for q in controls}
    I = identity_matrix(QQ, brandt_height)
    for i, q in enumerate(controls):
        for j, r in enumerate(controls):
            assert Gctrl[i,j] + (q + 1) * (r + 1) == (Bctrl[q] * Bctrl[r]).trace()
            assert Dctrl[i,j] == ((3*I - Bctrl[2]) * Bctrl[q] * Bctrl[r]).trace()
    Graw_cusp = np.asarray(Graw, dtype=float)
    sigmas = matrix(QQ, len(raw_indices), 1,
                    lambda i, _: QQ(sigma(raw_indices[i], 1)))
    Graw += sigmas * sigmas.transpose()
    Gf = np.asarray(G, dtype=float)
    Df = np.asarray(D, dtype=float)
    Grawf = np.asarray(Graw, dtype=float)
    horizon_u = np.asarray([math.log(P / n) for n in raw_indices])
    amp_denom = np.sqrt(2 * np.cosh(horizon_u / 2))
    amp_plus = np.exp(horizon_u / 4) / amp_denom
    amp_minus = np.exp(-horizon_u / 4) / amp_denom
    scale = 12.0 / (P - 1)
    profiles = basis(u)
    by_window = {}
    forward_vectors = []
    reflected_vectors = []
    coherent_vectors = []
    preserving_forward_vectors = []
    preserving_reflected_vectors = []
    for index, name in enumerate(window_names):
        h = profiles[:, index]
        centered = h - float(weights @ h) / W
        x = np.sqrt(W * weights) * centered
        c = (house @ x) / np.sqrt(masses)
        lower_covariance = float(x @ x)
        class_norm = float(scale * (c @ Gf @ c))
        class_dirichlet = float(scale * (c @ Df @ c))
        raw_coeff = np.zeros(len(raw_indices))
        for value, (n, q, exponent) in zip(c, labels):
            raw_coeff[raw_pos[n]] += value
            if exponent >= 2:
                raw_coeff[raw_pos[q ** (exponent - 2)]] -= value
        forward = raw_coeff * amp_plus
        reflected = raw_coeff * amp_minus
        coherent = forward + reflected
        forward_vectors.append(forward)
        reflected_vectors.append(reflected)
        coherent_vectors.append(coherent)
        orientation_energy = float(scale * (forward @ Grawf @ forward +
                                           reflected @ Grawf @ reflected))
        coherent_trace = float(scale * (coherent @ Grawf @ coherent))
        cusp_orientation = float(scale * (forward @ Graw_cusp @ forward +
                                          reflected @ Graw_cusp @ reflected))
        cusp_coherent = float(scale * (coherent @ Graw_cusp @ coherent))
        preserving_forward = forward / (amp_plus + amp_minus)
        preserving_reflected = reflected / (amp_plus + amp_minus)
        preserving_coherent = preserving_forward + preserving_reflected
        preserving_difference = preserving_forward - preserving_reflected
        assert np.max(np.abs(preserving_coherent - raw_coeff)) < 1e-12
        preserving_forward_vectors.append(preserving_forward)
        preserving_reflected_vectors.append(preserving_reflected)
        preserving_energy = float(scale * (
            preserving_forward @ Graw_cusp @ preserving_forward +
            preserving_reflected @ Graw_cusp @ preserving_reflected))
        preserving_trace = float(scale * (preserving_coherent @ Graw_cusp @ preserving_coherent))
        preserving_defect = float(scale / 2 * (
            preserving_difference @ Graw_cusp @ preserving_difference))
        assert abs(preserving_trace - class_norm) < 1e-10
        assert abs(preserving_energy - preserving_trace / 2 - preserving_defect) < 1e-10
        polya_defect = float(polya_energy[index, index] - variance[index, index] / 8)
        assert orientation_energy + 1e-9 >= 0.5 * coherent_trace
        assert cusp_orientation + 1e-9 >= 0.5 * cusp_coherent
        assert abs(float(masses @ c)) < 1e-8
        by_window[name] = {
            "lower_covariance": lower_covariance,
            "class_norm": class_norm,
            "class_norm_over_lower_covariance": class_norm / lower_covariance,
            "polya_variance": float(variance[index, index]),
            "polya_energy": float(polya_energy[index, index]),
            "brandt_q2_dirichlet": class_dirichlet,
            "brandt_q2_dirichlet_over_polya_energy": class_dirichlet / float(polya_energy[index, index]),
            "polya_energy_over_variance": float(polya_energy[index, index] / variance[index, index]),
            "half_normalized_orientation_over_polya_energy": orientation_energy / (2 * float(polya_energy[index, index])),
            "half_normalized_coherent_over_quarter_variance": coherent_trace / (2 * float(variance[index, index] / 4)),
            "orientation_over_coherent_half": orientation_energy / (0.5 * coherent_trace),
            "unscaled_orientation_energy": orientation_energy,
            "unscaled_coherent_trace": coherent_trace,
            "photon_clipped_half_orientation_over_polya_energy": cusp_orientation / (2 * float(polya_energy[index, index])),
            "photon_clipped_half_coherent_over_quarter_variance": cusp_coherent / (2 * float(variance[index, index] / 4)),
            "orientation_photon_energy": orientation_energy - cusp_orientation,
            "coherent_photon_energy": coherent_trace - cusp_coherent,
            "coherent_preserving_orientation_over_polya_energy": preserving_energy / float(polya_energy[index, index]),
            "coherent_preserving_trace_over_quarter_variance": preserving_trace / float(variance[index, index] / 4),
            "coherent_preserving_difference_square": preserving_defect,
            "polya_gap_defect": polya_defect,
            "coherent_preserving_defect_over_polya_defect": preserving_defect / polya_defect,
        }
    clipped_orientation_gram = np.asarray([
        [scale / 2 * (forward_vectors[i] @ Graw_cusp @ forward_vectors[j] +
                      reflected_vectors[i] @ Graw_cusp @ reflected_vectors[j])
         for j in range(2)] for i in range(2)
    ])
    clipped_coherent_gram = np.asarray([
        [scale / 2 * (coherent_vectors[i] @ Graw_cusp @ coherent_vectors[j])
         for j in range(2)] for i in range(2)
    ])
    def relative_norm(target, actual):
        factor = np.linalg.cholesky(target)
        inverse = np.linalg.inv(factor)
        relative = inverse @ (actual - target) @ inverse.T
        return float(np.max(np.abs(np.linalg.eigvalsh((relative + relative.T) / 2))))
    span_errors = {
        "clipped_orientation_vs_polya_energy": relative_norm(polya_energy, clipped_orientation_gram),
        "clipped_coherent_vs_quarter_variance": relative_norm(variance / 4, clipped_coherent_gram),
    }
    preserving_orientation_gram = np.asarray([
        [scale * (preserving_forward_vectors[i] @ Graw_cusp @ preserving_forward_vectors[j] +
                  preserving_reflected_vectors[i] @ Graw_cusp @ preserving_reflected_vectors[j])
         for j in range(2)] for i in range(2)
    ])
    preserving_coherent_vectors = [a + b for a, b in
                                  zip(preserving_forward_vectors, preserving_reflected_vectors)]
    preserving_coherent_gram = np.asarray([
        [scale * (preserving_coherent_vectors[i] @ Graw_cusp @ preserving_coherent_vectors[j])
         for j in range(2)] for i in range(2)
    ])
    preserving_span_errors = {
        "orientation_vs_polya_energy": relative_norm(polya_energy, preserving_orientation_gram),
        "coherent_vs_quarter_variance": relative_norm(variance / 4, preserving_coherent_gram),
    }
    rows.append({"P": P, "prime_power_teeth": N, "brandt_height": brandt_height,
                 "cusp_degree_sum": cusp_degree_sum, "windows": by_window,
                 "two_window_span_relative_error_norms": span_errors,
                 "coherent_preserving_span_relative_error_norms": preserving_span_errors})
    print(P, "span errors", span_errors, "windows", by_window, flush=True)

result = {
    "rows": rows,
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "scope": "Two finite post-rank levels; exact rational newform trace Grams, floating Householder coefficients and Pólya quadrature. No cofinal or all-window theorem.",
}
out.write_text(json.dumps(result, indent=2, sort_keys=True, default=str) + "\n")
print("wrote", out)
