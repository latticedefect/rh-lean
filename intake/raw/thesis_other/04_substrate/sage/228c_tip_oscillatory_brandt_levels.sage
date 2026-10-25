"""Receipt 228b extended to further levels (2026-09-26). Level P from argv; one row per level.

Exact rational newform trace Grams, built by receipt 226's code verbatim
(literal Brandt controls asserted). Windows: 226's two (controls) and bump(w/log 2)cos(Kw),
K = 16, 32, 64. Pólya E and Var from the accepted probe at (4001, 2.0, 128) (receipt 228).
Reports orientation/E, coherent/(Var/4), and coherent - orientation = 2 tr(F R) against the
tip's required limit Var/4 - E. Floating after exact Gram construction; two levels only.
"""

from sage.all import BrandtModule, QQ, NumberField, PolynomialRing, factor, gp, matrix, identity_matrix, sigma
from pathlib import Path
import sys
import hashlib, importlib.util, json, math, time
import numpy as np

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "228c_tip_oscillatory_brandt_levels.jsonl"
probe_path = source.parent.parent.parent / "16_riemann_hypothesis" / "lean_rh_final" / "RHClose" / "verification" / "September06PolyaComparisonProbe.py"
spec = importlib.util.spec_from_file_location("polya_probe", probe_path)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)

R = PolynomialRing(QQ, "y")
width = math.log(2)
done = set()
if out.exists():
    for line in out.read_text().splitlines():
        done.add(json.loads(line)["P"])


def parse(s):
    return R(s.replace("^", "**"))


def bump(z):
    return probe.cinf_bump(np.asarray(z, dtype=float) / width)


KS = (16, 32, 64)
window_names = ("smooth_even_bump", "u_squared_times_bump") + tuple(f"bump_cos_{K}" for K in KS)


def basis(z):
    z = np.asarray(z, dtype=float)
    b = bump(z)
    return np.column_stack([b, z * z * b] + [b * np.cos(K * z) for K in KS])


def phi_scalar(u):
    return float(probe.phi_and_second(np.asarray([u]))[0][0])


_, _, _, variance, arch, prime, _ = probe.covariance_and_energy(4001, 2.0, 128, basis)
polya_energy = arch + prime

for P in [int(a) for a in sys.argv[1:]]:
    if P in done:
        continue
    t0 = time.time()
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
    for index, name in enumerate(window_names):
        h = profiles[:, index]
        centered = h - float(weights @ h) / W
        x = np.sqrt(W * weights) * centered
        c = (house @ x) / np.sqrt(masses)
        raw_coeff = np.zeros(len(raw_indices))
        for value, (n, q, exponent) in zip(c, labels):
            raw_coeff[raw_pos[n]] += value
            if exponent >= 2:
                raw_coeff[raw_pos[q ** (exponent - 2)]] -= value
        pf = raw_coeff * amp_plus / (amp_plus + amp_minus)
        pr = raw_coeff * amp_minus / (amp_plus + amp_minus)
        orientation = float(scale * (pf @ Graw_cusp @ pf + pr @ Graw_cusp @ pr))
        coherent = float(scale * ((pf + pr) @ Graw_cusp @ (pf + pr)))
        cross = float(scale * 2 * (pf @ Graw_cusp @ pr))
        cross_diag = float(scale * 2 * np.sum(pf * np.diag(Graw_cusp) * pr))
        E = float(polya_energy[index, index]); V = float(variance[index, index])
        assert abs(coherent - orientation - cross) < 1e-9 * max(1.0, abs(coherent))
        by_window[name] = {"orientation_over_E": orientation / E, "coherent_over_quarter_var": coherent / (V / 4),
                           "E_over_var": E / V, "cross_2trFR": cross, "cross_diag_raw_T": cross_diag,
                           "cross_offdiag": cross - cross_diag, "required_cross_limit": V / 4 - E,
                           "coherent_over_orientation": coherent / orientation, "required_ratio": (V / 4) / E}
    row = {"P": int(P), "teeth": int(N), "brandt_height": int(brandt_height), "secs": round(time.time() - t0, 1),
           "windows": by_window, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
    with out.open("a") as fh:
        fh.write(json.dumps(row, default=float) + "\n"); fh.flush()
    print(P, "secs", row["secs"], flush=True)
    for k, v in by_window.items():
        print("  ", k, {a: round(b, 6) for a, b in v.items()}, flush=True)
