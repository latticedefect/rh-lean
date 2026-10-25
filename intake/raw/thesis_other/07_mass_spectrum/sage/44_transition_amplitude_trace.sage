"""
The quark transition amplitude as the trace of e^{-t ΔL}.
2026-06-25

ΔL = L₃ - L₂ = (4I - B₃) - (3I - B₂) = I - (B₃ - B₂) = I - Δ

The trace Z_quark(t) = Tr(e^{-t ΔL}) is the quark partition function.
Its saddle point should give the quark mass scale.
The eigenvalues of ΔL determine the quark spectrum.

Also test: does the trace at each q-transition hit quark masses?
"""

import math
from sage.all import *

m_e = 0.51099895
phi_f = (1 + math.sqrt(5)) / 2
Bmod = BrandtModule(167)

pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275.0), ('b', 4180.0), ('t', 172570.0)]

# ═══════════════════════════════════════════════════════════════════════
print("=" * 80)
print("§1. THE TRANSITION LAPLACIAN ΔL AND ITS SPECTRUM")
print("=" * 80)

B2 = Bmod.hecke_matrix(2)
B3 = Bmod.hecke_matrix(3)
Delta = B3 - B2

# ΔL = L₃ - L₂ = (4I - B₃) - (3I - B₂) = I - Δ
I15 = matrix.identity(QQ, 15)
DeltaL = I15 - Delta  # = I - (B₃ - B₂)

DL_eigs = sorted([float(e) for e in DeltaL.eigenvalues()], reverse=True)
print(f"\n  ΔL = I - (B₃ - B₂) eigenvalues:")
for i, e in enumerate(DL_eigs):
    print(f"    μ_{i:2d} = {e:+8.4f}")

print(f"\n  trace(ΔL) = {int(DeltaL.trace())}")
print(f"  det(ΔL) = {int(DeltaL.det())}")

# Also compute ΔL directly as L₃ - L₂
L2 = 3 * I15 - B2
L3 = 4 * I15 - B3
DeltaL_direct = L3 - L2
check = DeltaL - DeltaL_direct
print(f"  ΔL = I - Δ matches L₃ - L₂? {all(c == 0 for c in check.list())}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§2. THE QUARK PARTITION FUNCTION Z_quark(t) = Tr(e^{-t ΔL})")
print("=" * 80)

print(f"\n  {'t':>6s}  {'Z_quark':>12s}  {'ln Z':>10s}  {'S (bits)':>10s}  {'saddle β':>10s}")
print("  " + "-" * 55)

for t in [0.01, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0]:
    weights = [math.exp(-t * mu) for mu in DL_eigs]
    Z = sum(weights)
    ln_Z = math.log(Z)
    probs = [w / Z for w in weights]
    S = -sum(p * math.log(p) for p in probs if p > 1e-300) / math.log(2)

    # The "saddle" β = -d ln Z / dt at this t
    dZ_dt = sum(-mu * math.exp(-t * mu) for mu in DL_eigs)
    beta_saddle = -dZ_dt / Z  # = <μ> = mean eigenvalue under the Boltzmann distribution

    print(f"  {t:6.2f}  {Z:12.4f}  {ln_Z:10.4f}  {S:10.4f}  {beta_saddle:10.4f}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§3. THE TRANSITION AMPLITUDE AT EACH q-STEP")
print("=" * 80)

# For each pair (q₁, q₂), compute ΔL = L_{q₂} - L_{q₁} and its trace
for q1, q2 in [(2, 3), (3, 5), (5, 7), (7, 11)]:
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    Lq1 = (q1 + 1) * I15 - Bq1
    Lq2 = (q2 + 1) * I15 - Bq2
    DL = Lq2 - Lq1

    DL_eigs_q = sorted([float(e) for e in DL.eigenvalues()], reverse=True)
    tr = int(DL.trace())
    det_val = int(DL.det())

    print(f"\n  q={q1}→{q2}: ΔL = L_{q2} - L_{q1}")
    print(f"    trace = {tr}, det = {det_val}")
    print(f"    eigenvalues: {[round(e, 3) for e in DL_eigs_q]}")

    # Partition function at the saddle
    # Find t* where dZ/dt = 0 (the saddle of the free energy F = -ln Z / t)
    # Or: find the t where <μ> = specific value

    # Z(t) and ln Z(t) at several t values
    print(f"    {'t':>6s}  {'Z':>12s}  {'ln Z':>10s}  {'<μ>':>10s}  {'Z×m_e':>10s}")
    for t in [0.1, 0.5, 1.0, 2.0, 5.0]:
        weights = [math.exp(-t * mu) for mu in DL_eigs_q]
        Z = sum(weights)
        ln_Z = math.log(Z)
        mean_mu = sum(mu * math.exp(-t * mu) for mu in DL_eigs_q) / Z
        Z_mass = Z * m_e

        match = ""
        for qn, qm in pdg:
            if abs(Z_mass - qm) / qm < 0.15:
                match = f" ≈ {qn} ({abs(Z_mass-qm)/qm*100:.1f}%)"

        print(f"    {t:6.2f}  {Z:12.4f}  {ln_Z:10.4f}  {mean_mu:10.4f}  {Z_mass:10.3f}{match}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§4. THE GOLDEN RATIO IN THE TRANSITION SPECTRUM")
print("=" * 80)

# Check: do any ΔL eigenvalues equal φ, 1/φ, √5, etc?
DL_23 = (4 * I15 - B3) - (3 * I15 - B2)
eigs_23 = sorted(DL_23.eigenvalues(), reverse=True)

print(f"\n  ΔL(q=2→3) eigenvalues (exact rational or algebraic):")
for i, e in enumerate(eigs_23):
    ev = float(e)
    # Check against golden values
    matches = []
    if abs(ev - phi_f) < 0.001: matches.append("φ")
    if abs(ev - 1/phi_f) < 0.001: matches.append("1/φ")
    if abs(ev + phi_f) < 0.001: matches.append("-φ")
    if abs(ev + 1/phi_f) < 0.001: matches.append("-1/φ")
    if abs(ev - math.sqrt(5)) < 0.001: matches.append("√5")
    if abs(ev + math.sqrt(5)) < 0.001: matches.append("-√5")
    if abs(ev - math.sqrt(2)) < 0.001: matches.append("√2")
    if abs(ev + math.sqrt(2)) < 0.001: matches.append("-√2")
    if abs(ev - 1) < 0.001: matches.append("1")
    if abs(ev + 1) < 0.001: matches.append("-1")
    if abs(ev) < 0.001: matches.append("0")

    tag = f" = {', '.join(matches)}" if matches else ""
    print(f"    μ_{i:2d} = {ev:+8.4f}{tag}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§5. THE KEY TEST: Z_quark AT SPECIFIC t vs QUARK MASSES")
print("=" * 80)

# For each transition, scan t to find where Z(t)×m_e hits each quark mass
print(f"\n  Scanning t for Z(t)×m_e = quark mass:")

for q1, q2 in [(2, 3), (3, 5), (5, 7), (7, 11)]:
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    DL = ((q2+1)*I15 - Bq2) - ((q1+1)*I15 - Bq1)
    DL_eigs_q = sorted([float(e) for e in DL.eigenvalues()], reverse=True)

    print(f"\n  q={q1}→{q2}:")
    for qn, qm in pdg:
        target = qm / m_e
        # Binary search for t where Z(t) = target
        t_lo, t_hi = 0.001, 100.0
        found = False
        for _ in range(100):
            t_mid = (t_lo + t_hi) / 2
            Z_mid = sum(math.exp(-t_mid * mu) for mu in DL_eigs_q)
            if Z_mid > target:
                t_lo = t_mid
            else:
                t_hi = t_mid
            if abs(Z_mid - target) / target < 0.001:
                found = True
                break

        if found:
            Z_check = sum(math.exp(-t_mid * mu) for mu in DL_eigs_q)
            mass_check = Z_check * m_e
            dev = abs(mass_check - qm) / qm * 100
            print(f"    {qn}: Z(t={t_mid:.6f})×m_e = {mass_check:.3f} MeV "
                  f"(PDG {qm}, {dev:.2f}%)")
        else:
            # Check if Z ever reaches this value
            Z_max = sum(math.exp(-0.001 * mu) for mu in DL_eigs_q)
            Z_min = sum(math.exp(-100 * mu) for mu in DL_eigs_q)
            if target > Z_max or target < Z_min:
                print(f"    {qn}: target {target:.1f} outside range [{Z_min:.1f}, {Z_max:.1f}]")
            else:
                print(f"    {qn}: did not converge (target {target:.1f})")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§6. THE TRACE OF THE FULL TRANSITION AMPLITUDE")
print("=" * 80)

# The trace Tr(e^{-t ΔL}) at t=1 for each transition
print(f"\n  Tr(e^{{-t ΔL}}) at t=1 for each transition:")
for q1, q2 in [(2, 3), (3, 5), (5, 7), (7, 11), (2, 5), (2, 7), (2, 11), (3, 7)]:
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    DL = ((q2+1)*I15 - Bq2) - ((q1+1)*I15 - Bq1)
    DL_eigs_q = [float(e) for e in DL.eigenvalues()]

    t = 1.0
    Z = sum(math.exp(-t * mu) for mu in DL_eigs_q)
    mass = Z * m_e

    match = ""
    for qn, qm in pdg:
        dev = abs(mass - qm) / qm * 100
        if dev < 15:
            match = f" ≈ {qn} ({dev:.1f}%)"

    print(f"    q={q1}→{q2}: Tr(e^{{-ΔL}}) = {Z:.4f}, ×m_e = {mass:.3f} MeV{match}")

# Also check: Tr at t = ln(φ)
t_phi = math.log(phi_f)
print(f"\n  Tr(e^{{-t ΔL}}) at t=ln(φ)={t_phi:.4f}:")
for q1, q2 in [(2, 3), (3, 5), (5, 7), (7, 11)]:
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    DL = ((q2+1)*I15 - Bq2) - ((q1+1)*I15 - Bq1)
    DL_eigs_q = [float(e) for e in DL.eigenvalues()]

    Z = sum(math.exp(-t_phi * mu) for mu in DL_eigs_q)
    mass = Z * m_e

    match = ""
    for qn, qm in pdg:
        dev = abs(mass - qm) / qm * 100
        if dev < 15:
            match = f" ≈ {qn} ({dev:.1f}%)"

    print(f"    q={q1}→{q2}: Z = {Z:.4f}, ×m_e = {mass:.3f} MeV{match}")

print("\nDONE")
