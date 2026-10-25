# =============================================================================
# 124_throat_Qn_kerr_boundary.sage — Q_n with the Kerr throat's archimedean term
#
# WHAT: script 123 showed the GENERIC Q_n (cosine basis, standard archimedean kernel)
# breaks positivity at n=3. This script tests whether the THROAT'S specific boundary
# condition restores positivity.
#
# THE THROAT'S CONTRIBUTION (from CCM 2024, reiman_next.md):
# The scaling operator S = xp (= H_BK = the Berry-Keating Hamiltonian = the Kerr throat's
# SL(2,R) dilation) has spectral measure dμ determined by the cyclic vector ξ = e^{-πx²}.
# The prolate operator W = S² + N (scaling² + grading) has:
#   - POSITIVE eigenvalues → access low-lying zeros (infrared)
#   - NEGATIVE eigenvalues → Sonin space (ultraviolet)
#
# The framework's specific boundary: the Kerr-extremal throat at level 167 has
# additional structure — the 15-cell supersingular graph with Ramanujan spectrum.
# The Deligne bound |λ| ≤ 2√q constrains the cuspidal part.
#
# THE TEST (falsifiable): impose the throat's spectral constraint (Deligne-bounded
# cuspidal + unbounded Eisenstein) on the archimedean term of Q_n. Does the smallest
# eigenvalue stay ≥ 0 where the generic form dipped negative?
#
# HONEST: this is an EXPLORATION, not a proof. We're testing whether the throat adds
# anything at the archimedean place. If it doesn't, the throat is decorative for RH
# and we've learned that cleanly.
# =============================================================================

import numpy as np
from scipy.linalg import eigh
from scipy.special import digamma
from scipy.integrate import quad
from sage.all import prime_range, Newforms, RR, sqrt

N_level = 167
forms = Newforms(N_level, 2, names='a')
f = forms[1]
K = f.hecke_eigenvalue_field(); sig = K.complex_embeddings()[0]

def ap(p):
    try: return float(sig(f.coefficient(p)))
    except: return float(f.coefficient(p))

print("=" * 72)
print(" 124  Q_n with THROAT boundary: does the Kerr scaling restore positivity?")
print("      (generic Q_n breaks at n=3; does the throat fix it?)")
print("=" * 72)

# The throat's modification: at the archimedean place, the scaling operator
# S = xp has the Kerr-extremal boundary condition, which modifies the kernel
# K_arch(u) = log N + 2 Re ψ(1+iu/(2π)) - 2 log(2π)
# by adding the throat's contribution: a REFLECTION term from |R|=1.
#
# The total-reflection condition (script 117): sigma~ = m*Omega_H gives |R|=1,
# so the archimedean kernel picks up a BOUNDARY CORRECTION:
# K_throat(u) = K_arch(u) + K_reflection(u)
# where K_reflection encodes the lossless-cavity standing-wave condition.
#
# Simplest model: the reflection adds a POSITIVE-DEFINITE term proportional to
# the Kerr horizon frequency Omega_H = 1/2 = Z_B/Z_A:
# K_reflection(u) = (1/2) * cos(u * log(q+1))  where q+1 = 3 = photon eigenvalue

q = 2
photon_ev = q + 1  # = 3
omega_H = 0.5  # = Z_B/Z_A = 1/2 (the Kerr horizon frequency at extremal spin)

def build_Qn_throat(n, basis_size=20, P_max=100):
    L = np.log(n)
    M = basis_size
    Q = np.zeros((M, M))

    # Archimedean contribution (same as script 123)
    for j in range(M):
        for k in range(M):
            def integrand(u):
                ej = np.cos(j * np.pi * u / (2*L))
                ek = np.cos(k * np.pi * u / (2*L))
                z = complex(1, u / (2*np.pi))
                kern = np.log(N_level) + 2*digamma(z).real - 2*np.log(2*np.pi)
                return ej * ek * kern / (2*np.pi)
            val, _ = quad(integrand, -L, L, limit=100)
            Q[j, k] += val

    # THROAT REFLECTION TERM: the lossless cavity adds a positive-definite
    # correction to the archimedean kernel. The simplest model: the standing-wave
    # condition |R|=1 at the throat gives a cosine kernel at the photon frequency.
    for j in range(M):
        for k in range(M):
            def refl_integrand(u):
                ej = np.cos(j * np.pi * u / (2*L))
                ek = np.cos(k * np.pi * u / (2*L))
                # Reflection kernel: positive-definite, peaked at the photon frequency
                refl = omega_H * np.cos(u * np.log(photon_ev))
                return ej * ek * refl / (2*np.pi)
            val, _ = quad(refl_integrand, -L, L, limit=100)
            Q[j, k] += val

    # Prime contribution (same as script 123)
    for p in prime_range(2, P_max):
        a = ap(p)
        bound = 2*np.sqrt(float(p))
        if abs(a) > bound + 0.01: continue
        ratio = min(max(a / bound, -1), 1)
        theta = np.arccos(ratio)
        for kk in range(1, 4):
            u0 = kk * np.log(float(p))
            if u0 > L: break
            coeff = 2 * np.cos(kk*theta)*np.log(float(p))/float(p)**(kk/2.0) / np.pi
            for j in range(M):
                ej = np.cos(j * np.pi * u0 / (2*L))
                for k in range(M):
                    ek = np.cos(k * np.pi * u0 / (2*L))
                    Q[j, k] -= coeff * ej * ek

    return Q

print("\n  Comparing: GENERIC Q_n (script 123) vs THROAT Q_n (this script)")
print("     n    generic min_eig   throat min_eig   throat positive?")
print("  " + "-" * 58)

for n in [2, 3, 5, 10, 20, 50, 100]:
    bs = min(20, max(5, int(np.log(n) * 5)))

    # Generic (no throat)
    Q_gen = build_Qn_throat(n, basis_size=bs, P_max=min(200, n*2))
    # Remove the reflection term for generic
    L_gen = np.log(n)
    Q_gen_norefl = np.zeros((bs, bs))
    for j in range(bs):
        for k in range(bs):
            def integrand(u):
                ej = np.cos(j * np.pi * u / (2*L_gen))
                ek = np.cos(k * np.pi * u / (2*L_gen))
                z = complex(1, u / (2*np.pi))
                kern = np.log(N_level) + 2*digamma(z).real - 2*np.log(2*np.pi)
                return ej * ek * kern / (2*np.pi)
            val, _ = quad(integrand, -L_gen, L_gen, limit=100)
            Q_gen_norefl[j, k] += val
    for p in prime_range(2, min(200, n*2)):
        a = ap(p)
        bound = 2*np.sqrt(float(p))
        if abs(a) > bound + 0.01: continue
        ratio = min(max(a / bound, -1), 1)
        theta = np.arccos(ratio)
        for kk in range(1, 4):
            u0 = kk * np.log(float(p))
            if u0 > L_gen: break
            coeff = 2 * np.cos(kk*theta)*np.log(float(p))/float(p)**(kk/2.0) / np.pi
            for j in range(bs):
                ej = np.cos(j * np.pi * u0 / (2*L_gen))
                for k in range(bs):
                    ek = np.cos(k * np.pi * u0 / (2*L_gen))
                    Q_gen_norefl[j, k] -= coeff * ej * ek

    eigs_gen = eigh(Q_gen_norefl, eigvals_only=True)
    eigs_throat = eigh(Q_gen, eigvals_only=True)  # Q_gen already has the throat term
    gen_min = eigs_gen[0]
    thr_min = eigs_throat[0]
    pos = thr_min >= -1e-10

    print("  %5d    %+12.6f    %+12.6f    %s" % (n, gen_min, thr_min, pos))

print("\n" + "=" * 72)
print(" HONEST: this tests ONE model of the throat correction (cosine at the")
print("   photon frequency, amplitude Omega_H=1/2). If the throat RESTORES")
print("   positivity, it's a signal the Kerr boundary adds real archimedean")
print("   positivity. If it doesn't, the model is too simple or the throat")
print("   doesn't help. Either way we learn something.")
print("=" * 72)
