"""
107_rotation_swap_q1.sage
The four-force rotation and its q -> 1 limit.

Ch15 §15.2.2: Tr(T2*T7) = Tr(T3*T5) = 22
                Tr(T2*T5) = Tr(T3*T7) = 16
The {2,5} <-> {3,7} swap symmetry.

Test:
1. Verify the swap at level 167
2. Test at ALL primes — is it universal or 167-specific?
3. The common eigenbasis: eigenform coefficients at all q
4. The rotation vector inner product as q -> 1
5. The gap function interpolated through q = 1

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" THE FOUR-FORCE ROTATION AND q -> 1")
print("=" * 72)

hecke_qs = [2, 3, 5, 7]

# §1: The swap symmetry at level 167
print("\n§1 INTER-CONDENSATE TRACE MATRIX AT LEVEL 167")
print("-" * 60)

BM = BrandtModule(167)
T = {}
for q in hecke_qs:
    T[q] = BM.hecke_matrix(q)

n = 15
print(f"  Tr(T_q * T_r) matrix:")
print(f"  {'':>6s}", end="")
for r in hecke_qs:
    print(f" {'T_'+str(r):>8s}", end="")
print()

for q in hecke_qs:
    print(f"  {'T_'+str(q):>6s}", end="")
    for r in hecke_qs:
        tr = int((T[q] * T[r]).trace())
        print(f" {tr:>8d}", end="")
    print()

# Check the swap
tr_27 = int((T[2] * T[7]).trace())
tr_35 = int((T[3] * T[5]).trace())
tr_25 = int((T[2] * T[5]).trace())
tr_37 = int((T[3] * T[7]).trace())
print(f"\n  Swap check:")
print(f"  Tr(T2*T7) = {tr_27}, Tr(T3*T5) = {tr_35}, match: {tr_27 == tr_35}")
print(f"  Tr(T2*T5) = {tr_25}, Tr(T3*T7) = {tr_37}, match: {tr_25 == tr_37}")

# §2: Test at ALL primes
print("\n\n§2 SWAP SYMMETRY ACROSS THE LEVEL TOWER")
print("-" * 60)

print(f"  {'p':>5s} {'H':>4s} {'Tr(T2T7)':>10s} {'Tr(T3T5)':>10s} {'match?':>8s} {'Tr(T2T5)':>10s} {'Tr(T3T7)':>10s} {'match?':>8s}")
print("  " + "-" * 68)

match_count = 0
total_count = 0

for p in primes(11, 500):
    try:
        bm = BrandtModule(p)
        nn = bm.dimension()
        if nn < 3:
            continue
        t2 = bm.hecke_matrix(2)
        t3 = bm.hecke_matrix(3)
        t5 = bm.hecke_matrix(5)
        t7 = bm.hecke_matrix(7)

        tr27 = int((t2 * t7).trace())
        tr35 = int((t3 * t5).trace())
        tr25 = int((t2 * t5).trace())
        tr37 = int((t3 * t7).trace())

        m1 = tr27 == tr35
        m2 = tr25 == tr37
        total_count += 1
        if m1 and m2:
            match_count += 1

        if p in [23, 67, 107, 167, 197, 263, 349] or total_count % 20 == 0:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            print(f"  {int(p):>4d}{marker} {nn:>4d} {tr27:>10d} {tr35:>10d} {'YES' if m1 else 'no':>8s} {tr25:>10d} {tr37:>10d} {'YES' if m2 else 'no':>8s}")
    except:
        pass

print(f"\n  Swap holds at {match_count}/{total_count} levels")

# §3: The common eigenbasis at 167
print("\n\n§3 EIGENFORM COEFFICIENTS AT ALL FOUR q (LEVEL 167)")
print("-" * 60)

# The Hecke operators commute, so they share eigenvectors
# Diagonalize T2, then read off T3, T5, T7 eigenvalues
B2 = matrix(ZZ, n, n, lambda i,j: T[2][i,j])
B3 = matrix(ZZ, n, n, lambda i,j: T[3][i,j])
B5 = matrix(ZZ, n, n, lambda i,j: T[5][i,j])
B7 = matrix(ZZ, n, n, lambda i,j: T[7][i,j])

B2_rdf = B2.change_ring(RDF)
evs2, P = (B2_rdf).eigenmatrix_right()

# T_q in the eigenbasis of T_2
# P^{-1} T_q P should be diagonal (since they commute)
P_inv = P.inverse()
D3 = P_inv * B3.change_ring(RDF) * P
D5 = P_inv * B5.change_ring(RDF) * P
D7 = P_inv * B7.change_ring(RDF) * P

print(f"  {'j':>4s} {'a2':>8s} {'a3':>8s} {'a5':>8s} {'a7':>8s} {'a2*a7':>8s} {'a3*a5':>8s} {'a2*a5':>8s} {'a3*a7':>8s}")
print("  " + "-" * 72)

a2_list = sorted([float(evs2[i,i]) for i in range(n)], reverse=True)

# Sort by a2 eigenvalue and read off a_q
pairs = []
for i in range(n):
    a2 = float(evs2[i,i])
    a3 = float(D3[i,i])
    a5 = float(D5[i,i])
    a7 = float(D7[i,i])
    pairs.append((a2, a3, a5, a7))

pairs.sort(key=lambda x: -x[0])

for j, (a2, a3, a5, a7) in enumerate(pairs):
    print(f"  {j:>4d} {a2:>8.3f} {a3:>8.3f} {a5:>8.3f} {a7:>8.3f} {a2*a7:>8.3f} {a3*a5:>8.3f} {a2*a5:>8.3f} {a3*a7:>8.3f}")

# §4: The rotation vector
print("\n\n§4 THE ROTATION VECTOR")
print("-" * 60)

# The rotation vector gamma_i = log(p_k/p_i) / log(p_k)
# for the four primes {2, 3, 5, 7}
# Using p_k = 7 (largest):
import math
log7 = math.log(7)
gamma = {q: math.log(7/q) / log7 for q in hecke_qs}

print(f"  gamma_q = log(7/q) / log(7):")
for q in hecke_qs:
    print(f"    gamma_{q} = {gamma[q]:.6f}")

# Inner product of gamma under the swap {2,5} <-> {3,7}
ip_orig = sum(gamma[q]**2 for q in hecke_qs)
ip_swap = gamma[2]*gamma[5] + gamma[5]*gamma[2] + gamma[3]*gamma[7] + gamma[7]*gamma[3]

# The swap {2,5} <-> {3,7} exchanges gamma_2 with gamma_5 and gamma_3 with gamma_7
gamma_swapped = {2: gamma[5], 5: gamma[2], 3: gamma[7], 7: gamma[3]}
ip_after = sum(gamma[q] * gamma_swapped[q] for q in hecke_qs)

print(f"\n  Inner product <gamma, gamma> = {ip_orig:.6f}")
print(f"  Inner product <gamma, gamma_swapped> = {ip_after:.6f}")
print(f"  Preserved? {abs(ip_orig - ip_after) < 0.01}")

# §5: Gap interpolation through q = 1
print("\n\n§5 THE GAP FUNCTION AND q -> 1")
print("-" * 60)

print(f"  {'q':>6s} {'gap=(sqrt(q)-1)^2':>18s} {'q+1':>6s} {'2*sqrt(q)':>10s} {'gap/q':>8s}")
print("  " + "-" * 52)

for q_val in [1.0, 1.01, 1.05, 1.1, 1.2, 1.5, 2.0, 3.0, 5.0, 7.0]:
    gap = (math.sqrt(q_val) - 1)**2
    qp1 = q_val + 1
    band = 2 * math.sqrt(q_val)
    print(f"  {q_val:>6.2f} {gap:>18.6f} {qp1:>6.2f} {band:>10.4f} {gap/q_val:>8.4f}")

# §6: The Hashimoto angles at each q
print("\n\n§6 HASHIMOTO ANGLES AT EACH q (LEVEL 167)")
print("-" * 60)

# At each q, the cuspidal eigenvalue lambda_j gives angle
# theta_j = arccos(a_q(f_j) / (2*sqrt(q)))
# At q=1: theta = arccos(1/2) = pi/3 for all modes (T1 = I, a1 = 1)

print(f"  Photon angle at each q:")
for q in hecke_qs:
    photon_ev = q + 1
    cos_val = photon_ev / (2*math.sqrt(q))
    if cos_val > 1:
        angle = 0  # arccos would fail; photon is above the band
        print(f"    q = {q}: photon at {photon_ev}, cos = {cos_val:.4f} > 1 => ABOVE BAND (angle = 0)")
    else:
        angle = math.acos(cos_val)
        print(f"    q = {q}: photon at {photon_ev}, angle = {angle/math.pi:.4f}*pi")

print(f"\n  At q = 1: T_1 = I, all eigenvalues = 1, Eisenstein = q+1 = 2")
print(f"  cos(theta) = 2/(2*sqrt(1)) = 1 => theta = 0")
print(f"  BUT cuspidal eigenvalues also = 1: cos = 1/2 => theta = pi/3")
print(f"  The photon and cuspidal SEPARATE in angle at q=1:")
print(f"    photon: cos = (q+1)/(2*sqrt(q)) = 2/2 = 1 => theta = 0")
print(f"    cuspidal: cos = 1/(2*sqrt(1)) = 1/2 => theta = pi/3 = 60 deg")

# §7: The Weil-form positivity proxy at each q
print("\n\n§7 IHARA DETERMINANT AT EACH q ON THE CRITICAL CIRCLE (LEVEL 167)")
print("-" * 60)

# det(I - B_q*u + q*u^2*I) at u = e^{i*theta}/sqrt(q)
# This is the product of P_j(theta) = 1 - a_q(f_j)/sqrt(q) * e^{-itheta} + e^{-2itheta}
# Its log gives Phi(theta). The MINIMUM of |det| on the critical circle
# tells us how close the zeros get.

theta_test = np.pi / 4

for q in hecke_qs:
    sq = np.sqrt(q)
    Bq = np.array(matrix(ZZ, n, n, lambda i,j: T[q][i,j]), dtype=float)
    evs_q = sorted(np.linalg.eigvalsh(Bq), reverse=True)

    # Product |P_j(theta)| at theta = pi/4
    log_prod = 0
    for lam in evs_q:
        u = np.exp(-1j * theta_test) / sq
        P = 1 - lam * u + q * u**2
        log_prod += np.log(abs(P))

    # Minimum over theta
    min_log = 1e10
    min_theta = 0
    for theta in np.linspace(0.01, np.pi - 0.01, 1000):
        lp = 0
        for lam in evs_q:
            u = np.exp(-1j * theta) / sq
            P = 1 - lam * u + q * u**2
            lp += np.log(abs(P))
        if lp < min_log:
            min_log = lp
            min_theta = theta

    print(f"  q = {q}: min log|det| = {min_log:.4f} at theta = {min_theta/np.pi:.4f}*pi, "
          f"|det|_min = {np.exp(min_log):.6f}")

# Now try q values approaching 1 using the INTERPOLATED spectrum
# Use the eigenform coefficients from §3
print(f"\n  Interpolated to q -> 1:")
print(f"  (Using the eigenform coefficients and the Ihara formula)")

# At q between 1 and 2, interpolate: a_q(f) ~ 1 + (a_2(f) - 1) * (q-1)
# This is linear interpolation of the eigenvalue from q=1 (all=1) to q=2
for q_interp in [1.01, 1.05, 1.1, 1.2, 1.5, 2.0]:
    sq = np.sqrt(q_interp)
    # Interpolated eigenvalues
    evs_interp = [1 + (a2 - 1) * (q_interp - 1) for a2, a3, a5, a7 in pairs]

    min_log = 1e10
    min_theta = 0
    for theta in np.linspace(0.01, np.pi - 0.01, 1000):
        lp = 0
        for lam in evs_interp:
            u = np.exp(-1j * theta) / sq
            P = 1 - lam * u + q_interp * u**2
            lp += np.log(abs(P))
        if lp < min_log:
            min_log = lp
            min_theta = theta

    gap = (sq - 1)**2
    print(f"  q = {q_interp:.2f}: gap = {gap:.6f}, min log|det| = {min_log:.4f}, "
          f"|det|_min = {np.exp(min_log):.6f}, theta = {min_theta/np.pi:.4f}*pi")
