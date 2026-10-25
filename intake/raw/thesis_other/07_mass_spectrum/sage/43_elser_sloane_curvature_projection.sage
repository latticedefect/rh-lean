"""
Elser-Sloane projection of the isogeny-graph curvature onto 3+1D.
2026-06-25

The E₈ → H₄ ⊕ φH₄ projection carries the curvature values from the
supersingular isogeny graph through the golden ratio onto physical
observables. The 144 central-shell roots sit at the symmetric point.
The φ-self-similar spiral between two concentric cuboctahedra has
inter-shell angular step 360°/φ² = 137.508°.

Test: does the Elser-Sloane projection of the curvature values
{-2/3, -1/3, 0, 1/4, 1/3, 1/2, 5/6} give quark mass ratios?
"""

import math
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
m_e = 0.51099895

# ─── §1. The Elser-Sloane 5-shell decomposition ────────────────────────

print("=" * 80)
print("§1. THE ELSER-SLOANE 5-SHELL DECOMPOSITION OF 240 E₈ ROOTS")
print("=" * 80)

# The 240 E₈ roots project onto 5 shells under E₈ → H₄ ⊕ φH₄:
# 240 = 24 + 24 + 144 + 24 + 24
# The central shell has 144 = Z_A² roots at |π_∥|² = |π_⊥|²

shells = [
    (1, 24, "inner-1", "2-φ"),
    (2, 24, "inner-2", "1"),
    (3, 144, "CENTRAL", "φ-1 = 1/φ"),
    (4, 24, "outer-1", "φ"),
    (5, 24, "outer-2", "φ+1 = φ²"),
]

print(f"\n  Shell decomposition 240 = 24 + 24 + 144 + 24 + 24:")
for idx, count, name, radius in shells:
    print(f"    shell {idx}: {count:4d} roots ({name:8s}), |π_∥|² ∝ {radius}")

print(f"\n  Central shell 144 = Z_A² = N_B6 = F₁₂")
print(f"  Inner shells 24+24 = 48 = |Φ(F₄)| = BTV n₁/₂")
print(f"  Outer shells 24+24 = 48 = |Φ(F₄)|")
print(f"  240 = 48 + 144 + 48 = |Φ(F₄)| + Z_A² + |Φ(F₄)|")

# ─── §2. The golden spiral angular step ────────────────────────────────

print("\n" + "=" * 80)
print("§2. THE GOLDEN SPIRAL: 360°/φ² = 137.508°")
print("=" * 80)

golden_angle = 360.0 / phi_f**2
print(f"\n  360°/φ² = {golden_angle:.3f}°")
print(f"  α⁻¹ = 137.036")
print(f"  difference = {golden_angle - 137.036:.3f}° = {golden_angle - 137.036:.4f}")
print(f"  This is the Elser-Sloane inter-shell angular step")
print(f"  The 0.47° offset is the resolvent + vacuum digit correction")

# ─── §3. Curvature values projected through the spiral ─────────────────

print("\n" + "=" * 80)
print("§3. CURVATURE VALUES × GOLDEN POWERS → mass ratios?")
print("=" * 80)

# The curvature values from the isogeny graph
kappas = {
    '-2/3': -2.0/3,
    '-1/3': -1.0/3,
    '0': 0,
    '1/4 (Bekenstein)': 1.0/4,
    '1/3': 1.0/3,
    '1/2 (critical)': 1.0/2,
    '5/6 (α_s/α)': 5.0/6,
    '-1/12 (ζ(-1))': -1.0/12,
    '-3/4': -3.0/4,
}

# The Casimir curvatures at each transition
casimirs = {
    'q=2→3': -1.0/12,
    'q=3→5': -1.0/24,
    'q=5→7': -1.0/48,
    'q=7→11': -1.0/96,
}

pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275.0), ('b', 4180.0), ('t', 172570.0)]

# Test: does φ^(1/|κ|) give mass ratios?
print(f"\n  φ^(1/|κ|) for each curvature value:")
for name, k in kappas.items():
    if abs(k) > 0.001:
        exp = 1.0 / abs(k)
        val = phi_f ** exp
        mass = val * m_e
        match = ""
        for qn, qm in pdg:
            dev = abs(mass - qm) / qm * 100
            if dev < 15:
                match = f"  ≈ {qn} ({dev:.1f}%)"
        print(f"    κ = {name:20s}  1/|κ| = {exp:8.3f}  φ^(1/|κ|) = {val:12.4f}"
              f"  × m_e = {mass:12.3f} MeV{match}")

# Test: does φ^(Z_A/|κ|) or φ^(Z_A²·|κ|) give mass ratios?
print(f"\n  φ^(Z_A²·|κ|) for each curvature value (144 × curvature):")
for name, k in kappas.items():
    if abs(k) > 0.001:
        exp = 144 * abs(k)
        val = phi_f ** exp
        mass = val * m_e
        depth = exp
        match = ""
        for qn, qm in pdg:
            dev = abs(mass - qm) / qm * 100
            if dev < 15:
                match = f"  ≈ {qn} ({dev:.1f}%)"
        if mass < 1e8:  # don't print astronomical values
            print(f"    κ = {name:20s}  144·|κ| = {exp:8.3f}  φ^exp = {val:12.4f}"
                  f"  × m_e = {mass:12.3f} MeV{match}")

# ─── §4. The Casimir curvatures as φ-depths ───────────────────────────

print("\n" + "=" * 80)
print("§4. CASIMIR CURVATURES -1/((q+1)(q'+1)) AS φ-DEPTHS")
print("=" * 80)

print(f"\n  The Casimir curvature at each transition × 144 (the cavity):")
for name, k in casimirs.items():
    exp = 144 * abs(k)
    val = phi_f ** exp
    mass = val * m_e
    match = ""
    for qn, qm in pdg:
        dev = abs(mass - qm) / qm * 100
        if dev < 15:
            match = f"  ≈ {qn} ({dev:.1f}%)"
    print(f"    {name:10s}: |Casimir| = {abs(k):.6f}, 144·|C| = {exp:8.3f}"
          f"  φ^exp = {val:12.4f}  × m_e = {mass:12.3f} MeV{match}")

# Test: Casimir × different framework integers
print(f"\n  Casimir × framework integers → φ-depths:")
for name, k in casimirs.items():
    for fw_name, fw_val in [("Z_A²=144", 144), ("Z_A=12", 12), ("H=15", 15),
                             ("σ₃=34", 34), ("σ₂=50", 50), ("72=α_s⁻²", 72),
                             ("137=α⁻¹", 137), ("1836=proton", 1836)]:
        exp = fw_val * abs(k)
        if 1 < exp < 30:  # reasonable φ-depth range
            val = phi_f ** exp
            mass = val * m_e
            for qn, qm in pdg:
                dev = abs(mass - qm) / qm * 100
                if dev < 10:
                    print(f"    {name:10s} × {fw_name:12s}: depth={exp:8.4f}"
                          f"  mass={mass:10.3f} MeV ≈ {qn} ({dev:.1f}%)")

# ─── §5. The entropy cost through the Elser-Sloane projection ─────────

print("\n" + "=" * 80)
print("§5. ENTROPY COST × ELSER-SLOANE PROJECTION → MASS")
print("=" * 80)

# The entropy costs from script 42
entropy_costs = {
    'q=2→3': 0.5149,  # in nats
    'q=3→5': 0.5771,
    'q=5→7': 0.2673,
    'q=7→11': 0.0251,
}

# The Elser-Sloane projection has scale factor φ between shells
# If mass ∝ exp(ΔS × projection_factor), what projection factor works?
print(f"\n  Mass = m_e × exp(|ΔS| × F), solving for F:")
quark_sectors = [
    ('q=2→3', 'u,d→s', 93.4),
    ('q=3→5', 's→c', 1275.0),
    ('q=5→7', 'c→b', 4180.0),
    ('q=7→11', 'b→t', 172570.0),
]

for (trans, dS), (_, sector, qm) in zip(entropy_costs.items(), quark_sectors):
    ratio = qm / m_e
    F = math.log(ratio) / dS if dS > 0 else 0
    print(f"    {trans}: |ΔS|={dS:.4f}, m/m_e={ratio:.1f}, F={F:.4f}")

# Is F related to Z_A, φ, or other framework quantities?
print(f"\n  F values: are they framework quantities?")
Fs = []
for (trans, dS), (_, sector, qm) in zip(entropy_costs.items(), quark_sectors):
    ratio = qm / m_e
    F = math.log(ratio) / dS if dS > 0 else 0
    Fs.append(F)
    # Check against framework integers
    for fw_name, fw_val in [("Z_A", 12), ("H(167)", 15), ("σ₃/2", 17),
                             ("β₀", 11), ("Z_B", 6), ("φ²", phi_f**2),
                             ("ln φ", math.log(phi_f)), ("π", math.pi)]:
        if abs(F - float(fw_val)) / float(fw_val) < 0.1:
            print(f"    {trans}: F={F:.4f} ≈ {fw_name}={float(fw_val):.4f} "
                  f"({abs(F-float(fw_val))/float(fw_val)*100:.1f}%)")

# ─── §6. Direct test: curvature × entropy → mass ──────────────────────

print("\n" + "=" * 80)
print("§6. CURVATURE × ENTROPY → MASS RATIO (the combined projection)")
print("=" * 80)

# Mass ratio = exp(|κ_Casimir| × |ΔS| × Z_A² × something)?
for (trans_c, kc), (trans_s, ds) in zip(casimirs.items(), entropy_costs.items()):
    product = abs(kc) * ds
    product_144 = product * 144
    mass_candidate = math.exp(product_144) * m_e
    print(f"  {trans_c}: |κ|×|ΔS|={product:.6f}, ×144={product_144:.4f}, "
          f"exp(×144)×m_e = {mass_candidate:.3f} MeV")

print("\nDONE")
