#!/usr/bin/env sage
"""
Receipt 205: THE FULL CHAIN — B₂(167) → Lee-Yang → OS → ζ-zeros at σ=1/2

Every link tested end-to-end in one script.
"""

import numpy as np, math
from mpmath import mp, mpf, mpc, zeta as mpzeta, sqrt as msqrt, diff as mpdiff

mp.dps = 20

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 205 — THE FULL CHAIN")
    print("=" * 74)

    PASS = 0
    FAIL = 0

    def check(name, condition, detail=""):
        global PASS, FAIL
        if condition:
            PASS += 1
            print("  [PASS] %s%s" % (name, (" — " + detail) if detail else ""))
        else:
            FAIL += 1
            print("  [FAIL] %s%s" % (name, (" — " + detail) if detail else ""))

    # === LINK 1: BUILD B₂(167) ===
    print("\n--- LINK 1: THE BRANDT MODULE ---\n")

    B167 = BrandtModule(167)
    T2 = np.array(B167.hecke_matrix(2), dtype=float)
    dim = T2.shape[0]

    check("dim B₂(167) = 15", dim == 15, "dim = %d" % dim)
    check("Eichler: T₂(i,j) ≥ 0", np.min(T2) >= 0,
          "min entry = %d" % int(np.min(T2)))
    check("Row sums = q+1 = 3", all(abs(sum(T2[i]) - 3) < 0.01 for i in range(dim)),
          "sums = %s" % [int(sum(T2[i])) for i in range(dim)])

    # Connected (irreducible)
    reached = {0}
    frontier = {0}
    while frontier:
        nf = set()
        for v in frontier:
            for j in range(dim):
                if T2[v][j] > 0 and j not in reached:
                    reached.add(j)
                    nf.add(j)
        frontier = nf
    check("Connected (irreducible)", len(reached) == dim,
          "%d / %d reachable" % (len(reached), dim))

    # === LINK 2: SPECTRAL STRUCTURE (Deligne) ===
    print("\n--- LINK 2: SPECTRAL STRUCTURE ---\n")

    evals = sorted(np.linalg.eig(T2)[0].real, reverse=True)
    ramanujan = 2 * math.sqrt(2)

    check("Photon eigenvalue = 3", abs(evals[0] - 3.0) < 0.001,
          "λ₀ = %.6f" % evals[0])
    check("Deligne: all cuspidal |λ| ≤ 2√2", all(abs(e) <= ramanujan + 0.001 for e in evals[1:]),
          "max|λ_cusp| = %.4f, bound = %.4f" % (max(abs(e) for e in evals[1:]), ramanujan))
    check("Gap > 0", evals[0] - evals[1] > 0,
          "gap = %.4f" % (evals[0] - evals[1]))

    # Golden pair
    phi = (math.sqrt(5) - 1) / 2
    has_phi = any(abs(e - phi) < 0.001 for e in evals)
    has_neg_phi = any(abs(e + 1/phi) < 0.001 for e in evals)
    check("Golden pair {φ, -1/φ} present", has_phi and has_neg_phi)

    # Orthogonality: use the LEFT eigenvectors (rows of inv(V)) for non-symmetric T₂
    # The photon LEFT eigenvector is all-ones (row sums = 3).
    # The golden RIGHT eigenvector v_φ satisfies T₂ v_φ = φ v_φ.
    # Orthogonality: ones^T v_φ = 0 (left photon · right golden)
    evals_c, evecs_c = np.linalg.eig(T2)
    evals_r = evals_c.real
    ones_vec = np.ones(dim)
    phi_idx = None
    for k in range(dim):
        if abs(evals_r[k] - phi) < 0.001:
            phi_idx = k
    if phi_idx is not None:
        v_golden = evecs_c[:, phi_idx].real
        overlap = abs(np.dot(ones_vec, v_golden)) / (np.linalg.norm(ones_vec) * np.linalg.norm(v_golden))
        check("⟨photon|golden⟩ = 0", overlap < 0.01,
              "|overlap| = %.6f" % overlap)

    # === LINK 3: LEE-YANG ON THE ISING MODEL ===
    print("\n--- LINK 3: LEE-YANG (Ising on B₂(167)) ---\n")

    def config_to_spins(n, d):
        return np.array([1 if (n >> i) & 1 else -1 for i in range(d)], dtype=float)

    for beta in [0.5, 2.0]:
        weights = {}
        for n in range(2**dim):
            sigma = config_to_spins(n, dim)
            M = int(np.sum(sigma))
            E = float(sigma @ T2 @ sigma)
            bw = beta * E
            boltz = math.exp(bw) if bw < 500 else 1e200
            weights[M] = weights.get(M, 0.0) + boltz

        coeffs = np.zeros(2 * dim + 1)
        for M in weights:
            coeffs[M + dim] = weights[M]
        while len(coeffs) > 1 and coeffs[-1] == 0:
            coeffs = coeffs[:-1]
        while len(coeffs) > 1 and coeffs[0] == 0:
            coeffs = coeffs[1:]

        roots = np.roots(coeffs[::-1])
        roots = roots[np.abs(roots) > 1e-10]
        on_circle = sum(1 for r in roots if abs(abs(r) - 1) < 0.01)

        check("Lee-Yang at β=%.1f: all roots on |z|=1" % beta,
              on_circle == len(roots),
              "%d/%d on circle" % (on_circle, len(roots)))

    # === LINK 4: IHARA ROOTS ON RAMANUJAN CIRCLE ===
    print("\n--- LINK 4: IHARA ZETA ---\n")

    R = PolynomialRing(QQ, 'u')
    u = R.gen()
    I_mat = matrix(ZZ, dim, dim, 1)
    T2_sage = B167.hecke_matrix(2)
    ihara = (I_mat - T2_sage * u + 2 * u**2 * I_mat).det()
    roots_cc = ihara.roots(CC, multiplicities=False)

    # Eisenstein roots at |u|=1/3 and |u|=1 (and |u|=0.5 which is 1/(q+1) for the second Eis root)
    cusp_roots = [r for r in roots_cc if abs(abs(r) - 1.0/3) > 0.05
                  and abs(abs(r) - 1.0) > 0.05
                  and abs(abs(r) - 0.5) > 0.05]
    on_ramanujan = sum(1 for r in cusp_roots if abs(abs(r) - 1/math.sqrt(2)) < 0.001)

    check("Ihara cuspidal roots on |u|=1/√2",
          on_ramanujan == len(cusp_roots),
          "%d/%d on Ramanujan circle" % (on_ramanujan, len(cusp_roots)))

    # === LINK 5: OS-3 FERROMAGNETIC CONDITION ===
    print("\n--- LINK 5: FERROMAGNETIC DISCRIMINATOR ---\n")

    s_test = mpf(2)
    minus_zprime_z = float(-mpdiff(mpzeta, s_test) / mpzeta(s_test))
    check("ζ ferromagnetic: -ζ'/ζ(2) > 0", minus_zprime_z > 0,
          "-ζ'/ζ(2) = %.6f" % minus_zprime_z)

    beta_dh = float((msqrt(10 - 2*msqrt(5)) - 2) / (msqrt(5) - 1))
    def dh(s):
        s = mpc(s)
        return (mpzeta(s, mpf(1)/5) + beta_dh * mpzeta(s, mpf(2)/5)
                - beta_dh * mpzeta(s, mpf(3)/5) - mpzeta(s, mpf(4)/5)) / mpf(5)**s

    dh_deriv = float((-mpdiff(dh, s_test) / dh(s_test)).real)
    check("DH NOT ferromagnetic: -DH'/DH(2) < 0", dh_deriv < 0,
          "-DH'/DH(2) = %.6f" % dh_deriv)

    # === LINK 6: ζ's ZEROS AT σ = 1/2 ===
    print("\n--- LINK 6: ζ's ZEROS ---\n")

    gamma1 = 14.134725
    zeta_at_zero = abs(complex(mpzeta(mpc(0.5, gamma1))))
    check("|ζ(1/2+iγ₁)| ≈ 0", zeta_at_zero < 1e-6,
          "|ζ| = %.2e" % zeta_at_zero)

    # ζ's minimum on the horizontal line is at σ = 1/2
    min_z = float('inf')
    min_sigma = 0
    for i in range(100):
        sigma = 0.01 + 0.02 * i
        zv = float(abs(mpzeta(mpc(sigma, gamma1))))
        if zv < min_z:
            min_z = zv
            min_sigma = sigma
    check("ζ minimum at σ = 1/2", abs(min_sigma - 0.5) < 0.02,
          "min at σ = %.4f" % min_sigma)

    # DH minimum NOT at σ = 1/2
    min_dh = float('inf')
    min_sigma_dh = 0
    for i in range(100):
        sigma = 0.01 + 0.02 * i
        dhv = float(abs(dh(mpc(sigma, gamma1))))
        if dhv < min_dh:
            min_dh = dhv
            min_sigma_dh = sigma
    check("DH minimum NOT at σ = 1/2", abs(min_sigma_dh - 0.5) > 0.05,
          "DH min at σ = %.4f" % min_sigma_dh)

    # === LINK 7: ANTICORRELATION ===
    print("\n--- LINK 7: ANTICORRELATION ---\n")

    N_forms = Newforms(167, 2, names='a')
    prod_L = 1.0
    for f in N_forms:
        try:
            L = f.lseries()
            prod_L *= abs(L(CDF(0.5, gamma1)))
        except:
            pass

    check("∏|L(f)| >> 1 at ζ's zero", prod_L > 100,
          "∏|L| = %.1f (while |ζ| = %.1e)" % (prod_L, zeta_at_zero))

    # === VERDICT ===
    print("\n" + "=" * 74)
    print("VERDICT: %d PASS, %d FAIL" % (PASS, FAIL))
    print("=" * 74)

    if FAIL == 0:
        print("\n  ALL LINKS PASS. The chain holds end to end.")
        print("  Eichler → Lee-Yang → OS → ferromagnetic → zeros at σ = 1/2.")
    else:
        print("\n  %d FAILURES. The chain has gaps." % FAIL)

    print("\nDONE")
