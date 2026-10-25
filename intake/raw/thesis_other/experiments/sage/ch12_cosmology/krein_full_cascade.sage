"""
Krein signatures across the FULL cascade + particle tower.

Not just 167 — every prime that matters.

2026-06-25
"""

from sage.all import *

print("=" * 70)
print("KREIN SIGNATURES ACROSS THE FULL CASCADE + PARTICLE TOWER")
print("=" * 70)

phi = (1 + sqrt(RDF(5))) / 2

# ALL framework primes: cascade + particle
all_primes = [23, 67, 107, 167, 197, 263, 349]
all_names = ['seed', 'spacetime', 'e-depth', 'vacuum', 'electron', 'muon', 'tau']

print(f"\n  {'prime':>5s} {'name':8s} {'H':>3s} {'n+':>3s} {'n-':>3s} {'idx':>4s} {'n+×n-':>6s} {'product ID':>20s}")
print(f"  {'─'*5} {'─'*8} {'─'*3} {'─'*3} {'─'*3} {'─'*4} {'─'*6} {'─'*20}")

all_npos = []
all_nneg = []
all_products = []

for p, name in zip(all_primes, all_names):
    Bp = BrandtModule(p)
    T2p = Bp.hecke_matrix(2)
    eigsp = [float(e) for e in T2p.change_ring(RDF).eigenvalues()]
    np_ = sum(1 for e in eigsp if e > 0)
    nn_ = sum(1 for e in eigsp if e < 0)
    H = T2p.nrows()
    idx = np_ - nn_
    prod = np_ * nn_

    all_npos.append(np_)
    all_nneg.append(nn_)
    all_products.append(prod)

    # Identify the product
    ids = {2: '2=σ₁^(b)', 6: '6=Z_B', 12: '12=Z_A', 20: '20=σ₁×S',
           30: '30=h(E₈)', 42: '42=dim BM(167,2)', 56: '56=dim(E₇f)',
           72: '72=α_s⁻²', 90: '90=?', 110: '110=?',
           132: '132=β₀×Z_A', 156: '156=Z_A×N₊',
           210: '210=H(167)×dim(G₂)', 0: '0'}
    id_str = ids.get(prod, str(prod))

    print(f"  {p:5d} {name:8s} {H:3d} {np_:3d} {nn_:3d} {idx:+4d} {prod:6d} {id_str:>20s}")

print(f"\n  Cascade {'{'}23,67,107,167{'}'}:")
print(f"  n+ = {all_npos[:4]}")
print(f"  n- = {all_nneg[:4]}")
print(f"  products = {all_products[:4]}")
print(f"  indices = {[all_npos[i]-all_nneg[i] for i in range(4)]}")

print(f"\n  Particle tower {'{'}167,197,263,349{'}'}:")
print(f"  n+ = {all_npos[3:]}")
print(f"  n- = {all_nneg[3:]}")
print(f"  products = {all_products[3:]}")
print(f"  indices = {[all_npos[i]-all_nneg[i] for i in range(3,7)]}")

# Sums across cascade
print(f"\n  CASCADE SUMS:")
print(f"  Σ n+ = {sum(all_npos[:4])}")
print(f"  Σ n- = {sum(all_nneg[:4])}")
print(f"  Σ products = {sum(all_products[:4])}")
print(f"  Σ (n+-n-) = {sum(all_npos[i]-all_nneg[i] for i in range(4))}")

# Sums across full tower (all 7)
print(f"\n  FULL TOWER SUMS (all 7 primes):")
print(f"  Σ n+ = {sum(all_npos)}")
print(f"  Σ n- = {sum(all_nneg)}")
print(f"  Σ products = {sum(all_products)}")
print(f"  Σ (n+-n-) = {sum(all_npos[i]-all_nneg[i] for i in range(7))}")

# W decomposition at cascade primes
print(f"\n{'─' * 60}")
print("W (Atkin-Lehner) decomposition at cascade primes")
print(f"{'─' * 60}")

for p, name in zip(all_primes, all_names):
    Bp = BrandtModule(p)
    T2p = Bp.hecke_matrix(2)
    Wp = Bp.hecke_matrix(p)
    n = T2p.nrows()

    W_eigs = Wp.eigenvalues()
    Nplus_W = sum(1 for e in W_eigs if e == 1)
    Nminus_W = sum(1 for e in W_eigs if e == -1)

    eigsp = [float(e) for e in T2p.change_ring(RDF).eigenvalues()]
    np_krein = sum(1 for e in eigsp if e > 0)
    nn_krein = sum(1 for e in eigsp if e < 0)

    print(f"  p={p:3d} ({name:8s}): Krein ({np_krein:2d}+,{nn_krein:2d}-) | "
          f"AL ({Nplus_W:2d}+,{Nminus_W:2d}-) | "
          f"Krein idx={np_krein-nn_krein:+d}, AL idx={Nplus_W-Nminus_W:+d}")

# Trace split under W at cascade primes
print(f"\n{'─' * 60}")
print("Tr(T₂|W=±1) at ALL primes")
print(f"{'─' * 60}")

tr_plus_all = []
tr_minus_all = []

for p, name in zip(all_primes, all_names):
    Bp = BrandtModule(p)
    T2p = Bp.hecke_matrix(2)
    Wp = Bp.hecke_matrix(p)
    n = T2p.nrows()

    V_plus = (Wp - matrix.identity(n)).right_kernel()
    V_minus = (Wp + matrix.identity(n)).right_kernel()

    bp = V_plus.basis_matrix().change_ring(RDF)
    bm = V_minus.basis_matrix().change_ring(RDF)

    tr_p = float((bp * T2p.change_ring(RDF) * bp.transpose()).trace())
    tr_m = float((bm * T2p.change_ring(RDF) * bm.transpose()).trace())

    sigma1 = int(T2p.trace())
    tr_plus_all.append(round(tr_p))
    tr_minus_all.append(round(tr_m))

    print(f"  p={p:3d} ({name:8s}): σ₁={sigma1:2d}, Tr(W=+1)={tr_p:6.1f}, Tr(W=-1)={tr_m:6.1f}")

print(f"\n  Σ Tr(W=+1) across cascade {{23,67,107,167}} = {sum(tr_plus_all[:4])}")
print(f"  Σ Tr(W=-1) across cascade = {sum(tr_minus_all[:4])}")
print(f"  Σ Tr(W=+1) across particle tower {{167,197,263,349}} = {sum(tr_plus_all[3:])}")
print(f"  Σ Tr(W=-1) across particle tower = {sum(tr_minus_all[3:])}")
print(f"  Σ Tr(W=+1) across ALL 7 = {sum(tr_plus_all)}")
print(f"  Σ Tr(W=-1) across ALL 7 = {sum(tr_minus_all)}")

# Check golden factor presence at each prime
print(f"\n{'─' * 60}")
print("Golden factor T²+T-1 divides charpoly?")
print(f"{'─' * 60}")

R = PolynomialRing(QQ, 'T')
T = R.gen()
golden = T**2 + T - 1

for p, name in zip(all_primes, all_names):
    Bp = BrandtModule(p)
    T2p = Bp.hecke_matrix(2)
    cp = T2p.charpoly()
    # Convert to our ring
    cp_R = R(cp.list())
    divides = cp_R % golden == 0
    print(f"  p={p:3d} ({name:8s}): golden divides? {divides}")

print(f"\n{'=' * 70}")
