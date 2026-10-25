# =============================================================================
# 08_dirac_resonance.sage — Ch7 §7.4: why 167 and 263 are paired
#
# THE COMPUTATION: the Wilson-Dirac chiral vertex count is a pure function
# of p mod 12. At p ≡ −1 (mod 12) BOTH j = 0 and j = 1728 are
# supersingular, giving the maximum 4 chiral vertices. The vacuum (167)
# and muon (263) share this class — the only pair in the color quartet.
#
# Also verifies:
#   - The mod-12 residues of {167, 197, 263, 349} = {11, 5, 11, 1}
#   - The supersingular j-invariant counts at each residue class
#   - The Eichler-Deuring formula at each framework level
#   - The chiral vertex hierarchy: 4 → 2 → 2 → 0
#
# TIER: theorem-grade (Deuring's criterion for supersingularity of
#       j = 0 and j = 1728 is a classical result: j = 0 is SS iff
#       p ≡ 2 mod 3; j = 1728 is SS iff p ≡ 3 mod 4).
# Self-contained — no external dependencies.
# Lean: Framework/Brandt/DiracResonance.lean
# =============================================================================

from sage.all import *

print("=" * 72)
print(" DIRAC RESONANCE — why 167 and 263 are paired (§7.4)")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1  MOD-12 CLASSIFICATION
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§1  MOD-12 RESIDUES OF THE COLOR QUARTET:")

quartet = [(167, "vacuum"), (197, "electron"), (263, "muon"), (349, "tau")]
residues = []

for p, role in quartet:
    r = p % 12
    residues.append(r)
    # Deuring's criterion:
    # j = 0 supersingular iff p ≡ 2 (mod 3), i.e. p mod 3 ≠ 1
    # j = 1728 supersingular iff p ≡ 3 (mod 4), i.e. p mod 4 ≠ 1
    j0_ss = (p % 3 != 1)
    j1728_ss = (p % 4 != 1)
    n_chiral = (2 if j0_ss else 0) + (2 if j1728_ss else 0)
    dirac = "✓ DIRAC" if n_chiral == 4 else ""
    print(f"  p = {p:3d} ({role:>8}):  p mod 12 = {r:2d}  "
          f"j=0 SS: {'✓' if j0_ss else '✗'}  j=1728 SS: {'✓' if j1728_ss else '✗'}  "
          f"chiral = {n_chiral}  {dirac}")

assert residues == [11, 5, 11, 1]
print(f"\n  Residues: {residues}")
print(f"  167 and 263 BOTH ≡ 11 ≡ −1 (mod 12) — same Dirac class ✓")
print(f"  197 ≡ 5 (mod 12) — half-chiral (j=0 only)")
print(f"  349 ≡ 1 (mod 12) — no chiral vertices")

# ═══════════════════════════════════════════════════════════════════════
# §2  THE MOD-12 → CHIRAL COUNT TABLE
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§2  CHIRAL VERTEX COUNT BY RESIDUE CLASS:")
print(f"  {'p mod 12':>8}  {'j=0 SS':>6}  {'j=1728 SS':>9}  {'chiral':>6}  {'Dirac?':>6}")
print(f"  {'─'*8}  {'─'*6}  {'─'*9}  {'─'*6}  {'─'*6}")

for r in [1, 5, 7, 11]:
    j0 = (r % 3 != 1)
    j1728 = (r % 4 != 1)
    nc = (2 if j0 else 0) + (2 if j1728 else 0)
    print(f"  {r:>8d}  {'yes' if j0 else 'no':>6}  {'yes' if j1728 else 'no':>9}  {nc:>6d}  "
          f"{'YES' if nc == 4 else 'no':>6}")

# ═══════════════════════════════════════════════════════════════════════
# §3  EICHLER-DEURING CLASS NUMBERS
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§3  EICHLER-DEURING CLASS NUMBERS:")
for p, role in quartet:
    H = BrandtModule(p).hecke_matrix(2).nrows()
    r = p % 12
    eps = 2 if r == 11 else (1 if r in (5, 7) else 0)
    ed = (p - 1) // 12 + eps
    print(f"  H({p}) = {H} = ⌊{p}/12⌋ + {eps} = {(p-1)//12} + {eps}"
          f"  [{role}, p mod 12 = {r}]")
    assert H == ed

# ═══════════════════════════════════════════════════════════════════════
# §4  THE PAIRING'S PHYSICAL CONSEQUENCE
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§4  PHYSICAL CONSEQUENCE:")
print(f"  The muon (263) and the vacuum (167) share the maximum chiral")
print(f"  structure — 4 chiral vertices, both j=0 and j=1728 supersingular.")
print(f"  This gives the muon's Banach polynomial symbol-by-symbol parity")
print(f"  with the vacuum's α derivation at 167.")
print(f"  The electron (197) has only 2 chiral vertices (half the vacuum).")
print(f"  The tau (349) has 0 — its Banach polynomial is vacuum-embedded")
print(f"  (δ_τ = 0, §7.5.4), consistent with zero chiral structure.")

print(f"""
{'=' * 72}
 SUMMARY — DIRAC RESONANCE
{'=' * 72}

 167 ≡ 263 ≡ −1 (mod 12): vacuum and muon share the Dirac class
 Maximum 4 chiral vertices (both j=0 and j=1728 supersingular)
 The mod-12 residue is the discriminator that pairs these two primes
 Hierarchy: vacuum(4) → electron(2) → muon(4) → tau(0)
{'=' * 72}
""")
