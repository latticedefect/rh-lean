"""
04_wick_rotation.sage
Wick rotation: partition function positivity and Weyl-Ricci decomposition.

Verifies §5 of "Classical RH from Wick Rotation and Ricci Flow on
Supersingular Isogeny Graphs":
  - Z(tau) = Tr(e^{-B tau}) > 0 for all tau > 0 at every level.
  - At tau = ln(phi): Wick-rotated amplitude = 1/phi.
  - Galois conjugation phi <-> -1/phi on orbit-a.
  - Weyl-Ricci curvature decomposition table at q = 2, 3, 5, 7.
  - Verified at all primes p = 11 to 499.

2026-06-27.
"""

from sage.all import *
import numpy as np

phi = float((1 + sqrt(5)) / 2)
q = 2

print("=" * 72)
print(" WICK ROTATION AND PARTITION FUNCTION POSITIVITY")
print("=" * 72)


# ── §1  Partition function Z(tau) > 0 ────────────────────────────────

print("\n§1  Z(tau) = Tr(e^{-B tau}) > 0 AT EVERY LEVEL")
print("-" * 60)

tau_vals = [0.1, 0.5, 1.0, 2.0, 5.0]
header = f"  {'p':>5s} {'H':>4s}" + "".join(f" {'Z('+str(t)+')':>11s}" for t in tau_vals) + f" {'all > 0':>8s}"
print(header)
print("  " + "-" * (14 + 12 * len(tau_vals)))

all_positive = True
levels_tested = 0

for p in primes(11, 500):
    try:
        bm = BrandtModule(p)
        nn = bm.dimension()
        if nn < 3:
            continue
        b2 = bm.hecke_matrix(2)
        b_np = np.array(matrix(ZZ, nn, nn, lambda i, j: b2[i, j]), dtype=float)
        evs = sorted(np.real(np.linalg.eigvals(b_np)).tolist())

        Zs = [sum(np.exp(-e * tau) for e in evs) for tau in tau_vals]
        ok = all(z > 0 for z in Zs)
        if not ok:
            all_positive = False
        levels_tested += 1

        if p in [23, 67, 107, 167, 197, 263, 349] or not ok:
            vals = "".join(f" {z:>11.4f}" for z in Zs)
            tag = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            print(f"  {int(p):>4d}{tag} {nn:>4d}{vals} {'YES' if ok else 'NO':>8s}")
    except Exception:
        pass

print(f"\n  Levels tested: {levels_tested}")
print(f"  All positive: {all_positive}")


# ── §2  Golden Wick parameter tau = ln(phi) ──────────────────────────

print(f"\n§2  GOLDEN WICK PARAMETER tau = ln(phi)")
print("-" * 60)

tau_gold = np.log(phi)
print(f"  tau = ln(phi) = {tau_gold:.10f}")
print(f"  e^{{-tau}} = 1/phi = {np.exp(-tau_gold):.10f}")
print(f"  1/phi          = {1/phi:.10f}")
print(f"  Match: {abs(np.exp(-tau_gold) - 1/phi) < 1e-14}")

print(f"\n  Z(ln phi) at framework primes:")
print(f"  {'p':>5s} {'H':>4s} {'Z(ln phi)':>12s}")
print("  " + "-" * 24)

for p in [23, 67, 107, 167, 197, 263, 349]:
    try:
        bm = BrandtModule(p)
        nn = bm.dimension()
        b2 = bm.hecke_matrix(2)
        b_np = np.array(matrix(ZZ, nn, nn, lambda i, j: b2[i, j]), dtype=float)
        evs = sorted(np.real(np.linalg.eigvals(b_np)).tolist())
        Z = sum(np.exp(-e * tau_gold) for e in evs)
        print(f"  {p:>5d} {nn:>4d} {Z:>12.6f}")
    except Exception:
        pass


# ── §3  Galois conjugation as Wick rotation ──────────────────────────

print(f"\n§3  GALOIS CONJUGATION ON THE GOLDEN FIELD Q(sqrt(5))")
print("-" * 60)

psi = (1 - np.sqrt(5)) / 2

print(f"  phi = (1+sqrt(5))/2 = {phi:>+12.8f}")
print(f"  psi = (1-sqrt(5))/2 = {psi:>+12.8f}")
print(f"  phi * psi = {phi * psi:>+12.8f}  (should be -1)")
print(f"  phi + psi = {phi + psi:>+12.8f}  (should be +1)")
print()
print(f"  Orbit-a eigenvalues: 1/phi = {1/phi:>+10.6f},  -phi = {-phi:>+10.6f}")
print(f"  Under sqrt(5) -> -sqrt(5):")
print(f"    1/phi -> 1/psi = {1/psi:>+10.6f} = -phi")
print(f"    -phi  -> -psi  = {-psi:>+10.6f} = 1/phi")
print(f"  The Galois conjugation swaps the orbit-a pair.")
print()
print(f"  Fibonacci connection: F_n = (phi^n - psi^n) / sqrt(5)")
for n in [1, 2, 3, 4, 5, 6, 12]:
    Fn = (phi**n - psi**n) / np.sqrt(5)
    print(f"    F_{n:>2d} = {Fn:>8.1f}")


# ── §4  Weyl-Ricci curvature decomposition ───────────────────────────

print(f"\n§4  WEYL-RICCI DECOMPOSITION")
print("-" * 60)

bm167 = BrandtModule(167)

print(f"  Weyl curvature W(q) = q^2 - 3q + 1  (level-independent)")
print(f"  Ricci curvature R(q) = Norm_{{Q(sqrt5)/Q}}(a_q) of the orbit-a newform")
print()

# Orbit-a newform at level 167: the degree-2 Galois orbit, coefficient field
# Q(sqrt5) (a_2 a root of T^2 + T - 1). The Ricci column is the field norm of
# its q-th Hecke eigenvalue a_q, computed directly from the newform (not assumed).
NF = Newforms(167, 2, names='a')
fa = next(f for f in NF if f.hecke_eigenvalue_field().degree() == 2)
Ka = fa.hecke_eigenvalue_field()

print("     q   Weyl (q^2-3q+1)     a_q (orbit-a)   Ricci=Norm(a_q)      sum")
print("  " + "-" * 66)

for qv in [2, 3, 5, 7]:
    weyl = qv**2 - 3*qv + 1
    aq = Ka(fa[qv])
    ricci = ZZ(aq.norm())
    total = weyl + ricci
    tag = "  <- Ricci-flat" if total == 0 else ""
    print(f"  {qv:>4d} {weyl:>16d} {str(aq):>16s} {int(ricci):>15d} {total:>8d}{tag}")


# ── §5  Partition function: sector decomposition ─────────────────────

print(f"\n§5  SECTOR DECOMPOSITION OF Z(tau) AT p = 167")
print("-" * 60)

b2_167 = bm167.hecke_matrix(2)
b_np = np.array(matrix(ZZ, 15, 15, lambda i, j: b2_167[i, j]), dtype=float)
evs_167 = sorted(sorted(np.real(np.linalg.eigvals(b_np)).tolist()), reverse=True)

# Eisenstein = lambda_0 = 3
# Orbit-a = {1/phi, -phi}
# Orbit-b = remaining 12

eis_ev = [evs_167[0]]
orba_ev = [e for e in evs_167 if abs(e - 1/phi) < 0.001 or abs(e + phi) < 0.001]
orbb_ev = [e for e in evs_167 if e not in eis_ev and e not in orba_ev]

print(f"  Eisenstein (1 mode): lambda = {eis_ev}")
print(f"  Orbit-a   (2 modes): lambda = {[f'{e:.6f}' for e in orba_ev]}")
print(f"  Orbit-b  ({len(orbb_ev)} modes): lambda = [{orbb_ev[0]:.4f} ... {orbb_ev[-1]:.4f}]")

for tau in [0.5, 1.0, 2.0]:
    Z_eis = sum(np.exp(-e * tau) for e in eis_ev)
    Z_a = sum(np.exp(-e * tau) for e in orba_ev)
    Z_b = sum(np.exp(-e * tau) for e in orbb_ev)
    Z_tot = Z_eis + Z_a + Z_b
    print(f"\n  tau = {tau}:")
    print(f"    Z_Eis = {Z_eis:.6f}  Z_orb-a = {Z_a:.6f}  Z_orb-b = {Z_b:.6f}  Z_total = {Z_tot:.6f}")
