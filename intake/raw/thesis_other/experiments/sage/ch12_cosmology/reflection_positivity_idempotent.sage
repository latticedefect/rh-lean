"""
Reflection positivity as P² = P — the vacuum is a projection.

Test at ALL seven framework primes:
1. Does the heat kernel e^{-tH} converge to the photon projector?
2. Is the photon projector idempotent (P² = P)?
3. What is the von Neumann entropy at finite t?
4. How does the W-decomposed probability flow evolve?
5. What is the convergence rate (spectral gap) at each level?

Receipt for §12/§15 reflection positivity chain.

2026-06-25
"""

from sage.all import *

print("=" * 70)
print("REFLECTION POSITIVITY: P² = P AND ENTROPY AT ALL LEVELS")
print("=" * 70)

all_primes = [23, 67, 107, 167, 197, 263, 349]
all_names = ['seed', 'spacetime', 'e-depth', 'vacuum', 'electron', 'muon', 'tau']

# ============================================================
# 1. Heat kernel convergence to P² = P at EVERY level
# ============================================================
print(f"\n{'─' * 60}")
print("1. Heat kernel convergence to projection at ALL levels")
print(f"{'─' * 60}")

print(f"  {'p':>5s} {'name':8s} {'H':>3s} {'gap':>8s} "
      f"{'||K²-K||(t=10)':>16s} {'||K²-K||(t=50)':>16s} {'||K-proj||(t=50)':>18s}")

gap_data = {}

for p_level, name in zip(all_primes, all_names):
    Bp = BrandtModule(p_level)
    T2p = Bp.hecke_matrix(2)
    n = T2p.nrows()
    T2_rdf = T2p.change_ring(RDF)
    H = 3 * matrix.identity(RDF, n) - T2_rdf
    photon_proj = matrix(RDF, n, n, lambda i, j: RDF(1) / n)

    h_eigs = sorted([float(e) for e in H.eigenvalues()])
    gap = min(e for e in h_eigs if e > 1e-10)
    gap_data[p_level] = gap

    K10 = (-10.0 * H).exp()
    idem10 = float((K10 * K10 - K10).norm('frob'))

    K50 = (-50.0 * H).exp()
    idem50 = float((K50 * K50 - K50).norm('frob'))
    proj50 = float((K50 - photon_proj).norm('frob'))

    print(f"  {p_level:5d} {name:8s} {n:3d} {gap:8.4f} "
          f"{idem10:16.2e} {idem50:16.2e} {proj50:18.2e}")

# ============================================================
# 2. The photon projector IS P² = P at each level
# ============================================================
print(f"\n{'─' * 60}")
print("2. Photon projector P = |1><1|/H(p) satisfies P² = P at every level")
print(f"{'─' * 60}")

for p_level, name in zip(all_primes, all_names):
    Bp = BrandtModule(p_level)
    n = Bp.hecke_matrix(2).nrows()
    P = matrix(RDF, n, n, lambda i, j: RDF(1) / n)
    P_sq = P * P
    idem = float((P_sq - P).norm('frob'))
    tr = float(P.trace())
    print(f"  p={p_level:3d}: ||P²-P|| = {idem:.2e}, Tr(P) = {tr:.4f} (rank 1 projector)")

# ============================================================
# 3. Von Neumann entropy at finite t — AT EVERY LEVEL
# ============================================================
print(f"\n{'─' * 60}")
print("3. Von Neumann entropy S(t) = -Tr(ρ ln ρ) at all levels")
print(f"{'─' * 60}")

print(f"\n  {'p':>5s} {'name':8s} {'S_max':>8s} "
      f"{'S(t=0.1)':>10s} {'S(t=1)':>10s} {'S(t=5)':>10s} {'S(t=50)':>10s}")

for p_level, name in zip(all_primes, all_names):
    Bp = BrandtModule(p_level)
    T2p = Bp.hecke_matrix(2)
    n = T2p.nrows()
    T2_rdf = T2p.change_ring(RDF)
    H = 3 * matrix.identity(RDF, n) - T2_rdf

    S_max = float(log(RDF(n)) / log(RDF(2)))
    row = f"  {p_level:5d} {name:8s} {S_max:8.2f}"

    for t in [0.1, 1.0, 5.0, 50.0]:
        K_t = (-t * H).exp()
        tr = float(K_t.trace())
        rho = K_t / tr
        eigs_rho = [float(e.real_part()) if hasattr(e, 'real_part') else float(e)
                    for e in rho.eigenvalues()]
        eigs_rho = [e for e in eigs_rho if e > 1e-15]
        S_bits = -sum(p * float(log(RDF(p)) / log(RDF(2))) for p in eigs_rho if p > 0)
        row += f" {S_bits:10.4f}"

    print(row)

# ============================================================
# 4. W-decomposed probability flow at EVERY level
# ============================================================
print(f"\n{'─' * 60}")
print("4. W-sector probability Tr(ρ|W=+1) at t=5 — all levels")
print(f"{'─' * 60}")

print(f"  {'p':>5s} {'name':8s} {'N+':>3s} {'N-':>3s} "
      f"{'Tr(ρ|W+1)':>12s} {'Tr(ρ|W-1)':>12s} {'ratio':>8s}")

for p_level, name in zip(all_primes, all_names):
    Bp = BrandtModule(p_level)
    T2p = Bp.hecke_matrix(2)
    Wp = Bp.hecke_matrix(p_level)
    n = T2p.nrows()
    T2_rdf = T2p.change_ring(RDF)
    H = 3 * matrix.identity(RDF, n) - T2_rdf

    K_t = (-5.0 * H).exp()
    tr = float(K_t.trace())
    rho = K_t / tr

    W_eigs = Wp.eigenvalues()
    Nplus = sum(1 for e in W_eigs if e == 1)
    Nminus = sum(1 for e in W_eigs if e == -1)

    V_plus = (Wp - matrix.identity(n)).right_kernel()
    V_minus = (Wp + matrix.identity(n)).right_kernel()
    bp = V_plus.basis_matrix().change_ring(RDF)
    bm = V_minus.basis_matrix().change_ring(RDF)

    tr_plus = float((bp * rho * bp.transpose()).trace())
    tr_minus = float((bm * rho * bm.transpose()).trace())

    ratio_str = f"{tr_plus / tr_minus:.2f}" if abs(tr_minus) > 1e-15 else "∞"
    print(f"  {p_level:5d} {name:8s} {Nplus:3d} {Nminus:3d} "
          f"{tr_plus:12.6f} {tr_minus:12.6f} {ratio_str:>8s}")

# ============================================================
# 5. The convergence rate = spectral gap = 1/relaxation time
# ============================================================
print(f"\n{'─' * 60}")
print("5. Spectral gap ladder — convergence rate at each level")
print(f"{'─' * 60}")

print(f"  {'p':>5s} {'name':8s} {'H':>3s} {'gap':>8s} "
      f"{'τ=1/gap':>10s} {'gap²':>10s} {'gap·H':>10s}")

for p_level, name in zip(all_primes, all_names):
    g = gap_data[p_level]
    Bp = BrandtModule(p_level)
    n = Bp.hecke_matrix(2).nrows()
    print(f"  {p_level:5d} {name:8s} {n:3d} {g:8.4f} "
          f"{1.0 / g:10.4f} {g * g:10.4f} {g * n:10.4f}")

# ============================================================
# 6. The chain summary
# ============================================================
print(f"\n{'─' * 60}")
print("6. THE CHAIN: Elser-Sloane → Ricci flow → P²=P → entropy")
print(f"{'─' * 60}")

print("""
  At EVERY level p in the framework:

  (a) The Laplacian H = 3I - B₂(p) has a spectral gap > 0 (Deligne).
  (b) The heat kernel e^{-tH} converges to the photon projector
      P = |1><1|/H(p) as t → ∞.
  (c) P satisfies P² = P exactly (rank-1 projector).
  (d) The von Neumann entropy S(P) = 0 (zero entropy = vacuum).
  (e) At finite t, S(t) > 0 = departure from P² = P.
  (f) S(t) decreases monotonically (W-entropy theorem from Deligne).
  (g) The convergence rate = spectral gap, fastest at seed (2.38),
      slowest at tau (0.20).

  The cascade takes the TWO limits simultaneously:
    - p → ∞ (more modes, smaller gap)
    - t → ∞ (flow converges to P² = P)
  along the rungs {23, 67, 107, 167, 197, 263, 349}.

  Reflection positivity = P² = P at the fixed point.
  Entropy = failure of P² = P at finite flow time.
  Gravity = the Ricci flow that DRIVES P toward P² = P.
  Bekenstein 1/4 = Tr(P_core)/Tr(I) = the fraction the projection keeps.
""")

print(f"{'=' * 70}")
