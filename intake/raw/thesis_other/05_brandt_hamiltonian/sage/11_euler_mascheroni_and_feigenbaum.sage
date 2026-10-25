# =============================================================================
# 11_euler_mascheroni_and_feigenbaum.sage
# Test two transcendental constants against B_2(167):
#   1. Euler-Mascheroni gamma from the resolvent's finite part at the photon pole
#   2. Feigenbaum delta from the 2-isogeny iteration structure
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

RF = RealField(200)

print("=" * 72)
print(" EULER-MASCHERONI AND FEIGENBAUM FROM B_2(167)")
print("=" * 72)

p = 167
M = BrandtModule(p)
B = M.hecke_matrix(2)
H = B.nrows()

eigs = sorted([RF(e) for e in B.eigenvalues()], reverse=True)
perron = eigs[0]  # = 3
cusp_eigs = [e for e in eigs if abs(float(e - 3)) > 0.01]

# ═══════════════════════════════════════════════════════════════════════
# §1 EULER-MASCHERONI γ FROM THE RESOLVENT AT THE PHOTON POLE
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 RESOLVENT FINITE PART AT THE PHOTON POLE")
print("-" * 60)

# Tr[B(beta*I - B)^-1] = sum_i lambda_i / (beta - lambda_i)
# Near beta = 3 (the Eisenstein pole):
#   = 3/(beta-3) + sum'_{cuspidal} lambda_i/(beta - lambda_i)
# The finite part as beta -> 3 is:
#   F = sum'_{cuspidal} lambda_i / (3 - lambda_i)

finite_part = sum(lam / (RF(3) - lam) for lam in cusp_eigs)
print("  Finite part F = sum'_{cusp} lambda_i/(3 - lambda_i)")
print("  F = " + str(float(finite_part)))
print()

gamma_em = RF(euler_gamma)
print("  Euler-Mascheroni gamma = " + str(float(gamma_em)))
print("  F / gamma = " + str(float(finite_part / gamma_em)))
print("  F - gamma = " + str(float(finite_part - gamma_em)))
print("  F + gamma = " + str(float(finite_part + gamma_em)))
print()

# Check framework-fraction multiples of gamma
print("  Framework-fraction multiples of gamma:")
candidates = [
    ("1", 1), ("2", 2), ("n_c", 3), ("sigma1", 4), ("S", 5),
    ("Z_B", 6), ("b", 7), ("rank", 8), ("Z_A", 12),
    ("1/2", QQ(1)/2), ("1/n_c", QQ(1)/3), ("1/sigma1", QQ(1)/4),
    ("1/S", QQ(1)/5), ("1/b", QQ(1)/7), ("1/Z_A", QQ(1)/12),
    ("sigma1/n_c", QQ(4)/3), ("S/sigma1", QQ(5)/4),
    ("Z_B/S", QQ(6)/5), ("b/Z_B", QQ(7)/6),
]

for name, mult in candidates:
    val = float(RF(mult) * gamma_em)
    diff = abs(float(finite_part) - val)
    if diff < 0.05:
        print("    F ≈ %s * gamma: %s * %.6f = %.6f, diff = %.6f  <<<" % (name, name, float(gamma_em), val, diff))
    elif diff < 0.2:
        print("    F ≈ %s * gamma: diff = %.6f" % (name, diff))

# Also check: is F itself a named framework constant?
print()
print("  Is F a framework constant?")
print("  F = " + str(float(finite_part)))
fw_vals = {
    "1/phi": float(RF((RF(5).sqrt()-1)/2)),
    "1/sqrt(2)": float(RF(1)/RF(2).sqrt()),
    "phi-1": float(RF((RF(5).sqrt()-1)/2)),
    "1/e": float(RF(1)/RF(1).exp()),
    "ln(2)": float(RF(2).log()),
    "1/pi": float(RF(1)/RF(pi)),
    "2/pi": float(RF(2)/RF(pi)),
    "gamma": float(gamma_em),
}
for name, val in fw_vals.items():
    diff = abs(float(finite_part) - val)
    if diff < 0.01:
        print("    F ≈ %s = %.6f, diff = %.6f  <<<" % (name, val, diff))

# Also compute: the REGULARIZED resolvent (subtracting the pole)
# Tr[B(beta*I - B)^-1] - 3/(beta-3) evaluated at beta = 3 + epsilon
print()
print("  Regularized resolvent near beta = 3:")
for eps in [0.1, 0.01, 0.001, 0.0001]:
    beta = RF(3 + eps)
    full_res = sum(lam / (beta - lam) for lam in eigs)
    pole = RF(3) / RF(eps)
    reg = float(full_res - pole)
    print("    eps = %.4f: full = %.6f, pole = %.4f, reg = %.6f" % (eps, float(full_res), float(pole), reg))

# ═══════════════════════════════════════════════════════════════════════
# §2 THE MERTENS CONNECTION
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 MERTENS CONSTANT AND THE PRIME-SPACING ROTATION")
print("-" * 60)

# Mertens' theorem: sum_{p <= x} 1/p = ln(ln(x)) + M
# where M = gamma + sum_p [ln(1-1/p) + 1/p] ≈ 0.2615
# The framework's prime-spacing rotation (ch4 §4.7.1) lives in the same
# territory: the commensuration of prime channels.

# Compute M:
mertens_M = float(gamma_em) + sum(float(RF(1-1/RF(pp)).log() + 1/RF(pp)) for pp in prime_range(2, 10000))
print("  Mertens constant M ≈ " + str(mertens_M))
print("  gamma = " + str(float(gamma_em)))
print("  F (resolvent finite part) = " + str(float(finite_part)))
print("  F / M = " + str(float(finite_part / mertens_M)))

# ═══════════════════════════════════════════════════════════════════════
# §3 FEIGENBAUM FROM THE 2-ISOGENY ITERATION
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 FEIGENBAUM δ FROM 2-ISOGENY ITERATION")
print("-" * 60)

feigenbaum_delta = RF(4.669201609102990)
print("  Feigenbaum delta = " + str(float(feigenbaum_delta)))
print()

# The Hecke operators T_{2^n} for n = 1, 2, 3, ... give iterated period-doublings
# T_4 = T_2^2 - 2I (Hecke multiplicativity: T_{p^2} = T_p^2 - p*I for prime p)
# T_8 = T_2 * T_4 - 2*T_2 (Hecke: T_{p^{n+1}} = T_p * T_{p^n} - p * T_{p^{n-1}})

print("  Iterated Hecke operators T_{2^n} (period-doubling cascade):")
T = [None, B]  # T[1] = T_2
# T_{2^n} via Hecke recursion: T_{p^{n+1}} = T_p * T_{p^n} - p * T_{p^{n-1}}
# T_1 = identity
T_prev = identity_matrix(ZZ, H)  # T_1 = I (the T_{2^0} = T_1)

for n in range(2, 8):
    T_new = B * T[-1] - 2 * T_prev
    T_prev = T[-1]
    T.append(T_new)

# Spectral radii (largest eigenvalue) at each iteration
print("  Spectral radii rho(T_{2^n}):")
radii = []
for n in range(1, len(T)):
    rho = max(abs(float(e)) for e in T[n].eigenvalues())
    radii.append(rho)
    print("    T_{2^%d} = T_%d: rho = %.6f" % (n, 2**n, rho))

# Ratios of successive radii
print("\n  Ratio rho(T_{2^{n+1}}) / rho(T_{2^n}):")
for i in range(1, len(radii)):
    ratio = radii[i] / radii[i-1]
    print("    rho_%d / rho_%d = %.6f / %.6f = %.6f" % (i+1, i, radii[i], radii[i-1], ratio))

# Walk count ratios sigma_{k+1}/sigma_k
print("\n  Walk count ratios sigma_{k+1}/sigma_k:")
sigmas = [int((B**k).trace()) for k in range(1, 12)]
for k in range(len(sigmas) - 1):
    ratio = sigmas[k+1] / sigmas[k] if sigmas[k] != 0 else float('inf')
    print("    sigma_%d/sigma_%d = %d/%d = %.6f" % (k+2, k+1, sigmas[k+1], sigmas[k], ratio))

# Check: does any ratio approach Feigenbaum?
print("\n  Ratios near Feigenbaum delta = %.6f:" % float(feigenbaum_delta))
for k in range(len(sigmas) - 1):
    ratio = sigmas[k+1] / sigmas[k] if sigmas[k] != 0 else 0
    if abs(ratio - float(feigenbaum_delta)) < 1.0:
        print("    sigma_%d/sigma_%d = %.6f (off by %.3f)" % (k+2, k+1, ratio, abs(ratio - float(feigenbaum_delta))))

# The Perron eigenvalue ratio: q+1 = 3, and 3^n growth
print("\n  Perron growth: eigenvalue 3 gives sigma_k ~ 3^k")
print("  sigma_k / 3^k:")
for k in range(1, 10):
    print("    sigma_%d / 3^%d = %d / %d = %.6f" % (k, k, sigmas[k-1], 3**k, sigmas[k-1] / 3**k))

# ═══════════════════════════════════════════════════════════════════════
# §4 THE SPECTRAL RADIUS GROWTH RATE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 SPECTRAL RADIUS GROWTH AND LYAPUNOV EXPONENT")
print("-" * 60)

# The Lyapunov exponent of the random walk on B_2(167) is
# lambda_Lyap = ln(rho(T_2)) = ln(3)
# ln(3) = 1.0986...
ln3 = float(RF(3).log())
ln2 = float(RF(2).log())
print("  ln(3) = " + str(ln3) + " (the Lyapunov exponent)")
print("  ln(2) = " + str(ln2))
print("  ln(3)/ln(2) = " + str(ln3/ln2) + " = log_2(3)")
print()

# The commensuration ladder (ch4 §4.3.7):
# log_2(3) = 1.58496... has CF convergents {1, 2, 5, 12, 41, 53, ...}
# These ARE framework integers!
from sage.all import continued_fraction
cf = continued_fraction(ln3/ln2)
convs = cf.convergents()
print("  CF convergents of log_2(3):")
for i in range(min(8, len(convs))):
    print("    %d/%d = %.6f" % (convs[i].numerator(), convs[i].denominator(), float(convs[i])))

print()
print("  Convergent denominators: " + str([int(convs[i].denominator()) for i in range(min(8, len(convs)))]))
print("  = {1, 1, 2, 5, 12, 41, 53, ...}")
print("  = {1, 1, sigma1^(b), S, Z_A, sigma1^2+S^2, sigma2(197), ...}")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
