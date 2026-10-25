"""
101_reverse_flow_complex_time.sage
REVERSE RICCI FLOW with COMPLEX TIME up the level tower.

At level 167: H = 15, shed 3 → core 12
At level 197: H = 17 (GAINED 2 back)
At level 263: H = 23 (gained more)
At level 349: H = 29 (more still)
At level p → ∞: H ~ p/12 → ∞

The reverse flow GAINS modes as p increases. Each new mode enters
with a complex-time phase e^{-i*t*lambda}. The spectrum GROWS.

The question: as p → ∞ and H → ∞, does the photon eigenvalue
stay at q+1 = 3? Does the Serre equidistribution (the cuspidal
spectrum → Kesten-McKay) preserve the photon's fixed-point?

And: the complex time evolution U(t) = e^{-i*B*t} on each level's
Brandt matrix — what does its TRACE look like as p grows?
Tr(U(t)) = sum_i e^{-i*t*lambda_i} — the partition function at
imaginary temperature. At t = 0: Tr = H. At large t: oscillates.
The PHOTON contributes e^{-3it} at every level.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" REVERSE FLOW: COMPLEX TIME UP THE LEVEL TOWER")
print("=" * 72)

q = 2

# ═══════════════════════════════════════════════════════════════════════
# §1 THE SPECTRUM GROWING UP THE TOWER
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 SPECTRUM SIZE AND PHOTON EIGENVALUE UP THE TOWER")
print("-" * 60)

test_primes = [p for p in primes(11, 500)]

print(f"  {'p':>5s} {'H':>4s} {'photon':>8s} {'max|cusp|':>10s} {'gap':>8s} {'det':>8s}")
print("  " + "-" * 46)

for p in test_primes[:50]:
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        n = B.nrows()
        B_mat = matrix(ZZ, n, n, lambda i,j: B[i,j])
        evs = sorted(B_mat.change_ring(RDF).eigenvalues(), reverse=True)

        photon = float(evs[0])
        max_cusp = max(abs(float(e)) for e in evs[1:]) if n > 1 else 0
        gap = photon - max_cusp
        det_val = int(B_mat.det())

        if p in [23, 67, 107, 167, 197, 263, 349] or p in [11, 13, 431, 499]:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            print(f"  {int(p):>4d}{marker} {n:>4d} {photon:>8.4f} {max_cusp:>10.4f} {gap:>8.4f} {det_val:>8d}")
    except:
        pass

# ═══════════════════════════════════════════════════════════════════════
# §2 COMPLEX TIME TRACE: Tr(e^{-i*B*t}) AT EACH LEVEL
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 COMPLEX TIME PARTITION FUNCTION Tr(e^{-iBt})")
print("-" * 60)

# At t = 0: Tr = H (dimension)
# The photon contributes e^{-3it} at every level
# The cuspidal modes contribute e^{-i*lambda_j*t}
# As p → ∞: the cuspidal contributions → Kesten-McKay integral
# The photon stays at e^{-3it} (level-invariant)

# Compute at t = pi/3 (one color period — the 120° rotation)
# At this t: e^{-3i*pi/3} = e^{-i*pi} = -1 (the photon flips sign!)
# The cuspidal contributions: sum e^{-i*lambda_j*pi/3}

t_values = [0, np.pi/6, np.pi/4, np.pi/3, np.pi/2, np.pi, 2*np.pi]
t_labels = ["0", "pi/6", "pi/4", "pi/3", "pi/2", "pi", "2pi"]

framework_levels = [23, 67, 107, 167, 197, 263, 349]

print(f"  Level  H   ", end="")
for label in t_labels:
    print(f" |Tr(t={label})|", end="")
print()
print("  " + "-" * (12 + 14*len(t_labels)))

for p in framework_levels:
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        n = B.nrows()
        B_mat = matrix(ZZ, n, n, lambda i,j: B[i,j])
        evs = [float(e) for e in B_mat.change_ring(RDF).eigenvalues()]

        line = f"  {int(p):>4d} {n:>3d}   "
        for t in t_values:
            tr = sum(np.exp(-1j * e * t) for e in evs)
            line += f" {abs(tr):>13.4f}"
        print(line)
    except:
        pass

# ═══════════════════════════════════════════════════════════════════════
# §3 THE PHOTON vs CUSPIDAL TRACE DECOMPOSITION
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 PHOTON vs CUSPIDAL TRACE AT t = pi/3 (ONE COLOR PERIOD)")
print("-" * 60)

t = np.pi / 3  # one color period

print(f"  At t = pi/3: photon contributes e^{{-3i*pi/3}} = e^{{-i*pi}} = -1")
print(f"  The PHOTON FLIPS SIGN at one color period.")
print()
print(f"  {'p':>5s} {'H':>4s} {'Tr_photon':>12s} {'Tr_cusp':>12s} {'|Tr_total|':>12s} {'|cusp/phot|':>12s}")
print("  " + "-" * 56)

for p in framework_levels + [431, 499]:
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        n = B.nrows()
        B_mat = matrix(ZZ, n, n, lambda i,j: B[i,j])
        evs = [float(e) for e in B_mat.change_ring(RDF).eigenvalues()]

        # Photon = top eigenvalue = 3
        tr_photon = np.exp(-1j * 3.0 * t)  # = e^{-i*pi} = -1
        tr_cusp = sum(np.exp(-1j * e * t) for e in evs[1:])
        tr_total = tr_photon + tr_cusp

        ratio = abs(tr_cusp) / abs(tr_photon) if abs(tr_photon) > 1e-10 else 0

        marker = "*" if p in framework_levels else " "
        print(f"  {int(p):>4d}{marker} {n:>4d} {tr_photon.real:>12.4f} {abs(tr_cusp):>12.4f} {abs(tr_total):>12.4f} {ratio:>12.4f}")
    except:
        pass

# ═══════════════════════════════════════════════════════════════════════
# §4 THE SERRE LIMIT: WHAT HAPPENS AS p → ∞
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 THE CUSPIDAL TRACE DENSITY AS p → ∞")
print("-" * 60)

# By Serre equidistribution, the cuspidal eigenvalues become
# distributed according to the Kesten-McKay (q-Plancherel) measure:
# d_mu(x) = (q+1)*sqrt(4q - x^2) / (2*pi*((q+1)^2 - x^2)) dx
# on [-2*sqrt(q), 2*sqrt(q)]

# The cuspidal trace at complex time t, in the limit:
# Tr_cusp(t) → (H-1) * integral_{-2sqrt(q)}^{2sqrt(q)} e^{-ixt} d_mu(x)
# = (H-1) * characteristic function of the Kesten-McKay measure at t

# Compute this integral numerically
print(f"  Kesten-McKay integral: integral e^{{-ixt}} d_mu(x) at q = {q}")
print()

def kesten_mckay_ft(t_val, q_val):
    """Fourier transform of the Kesten-McKay measure at t."""
    from scipy import integrate
    def integrand_real(x):
        sq = 4*q_val - x**2
        if sq <= 0:
            return 0
        denom = (q_val + 1)**2 - x**2
        if abs(denom) < 1e-12:
            return 0
        return (q_val + 1) * np.sqrt(sq) / (2 * np.pi * denom) * np.cos(x * t_val)

    def integrand_imag(x):
        sq = 4*q_val - x**2
        if sq <= 0:
            return 0
        denom = (q_val + 1)**2 - x**2
        if abs(denom) < 1e-12:
            return 0
        return -(q_val + 1) * np.sqrt(sq) / (2 * np.pi * denom) * np.sin(x * t_val)

    bound = 2*np.sqrt(q_val) - 1e-6
    re_part, _ = integrate.quad(integrand_real, -bound, bound)
    im_part, _ = integrate.quad(integrand_imag, -bound, bound)
    return complex(re_part, im_part)

print(f"  {'t':>8s} {'|KM_FT|':>12s} {'Re':>12s} {'Im':>12s}")
print("  " + "-" * 48)

for t_val in [0, 0.5, 1.0, np.pi/3, np.pi/2, np.pi, 2*np.pi, 5.0, 10.0]:
    ft = kesten_mckay_ft(t_val, q)
    label = f"{t_val:.4f}"
    if abs(t_val - np.pi/3) < 0.01:
        label = "pi/3"
    elif abs(t_val - np.pi/2) < 0.01:
        label = "pi/2"
    elif abs(t_val - np.pi) < 0.01:
        label = "pi"
    elif abs(t_val) < 0.01:
        label = "0"
    print(f"  {label:>8s} {abs(ft):>12.6f} {ft.real:>12.6f} {ft.imag:>12.6f}")

# The photon contribution is ALWAYS e^{-3it}, magnitude 1.
# The cuspidal contribution per mode → KM_FT(t), magnitude ≤ 1.
# As H → ∞: Tr = e^{-3it} + (H-1)*KM_FT(t)
# The photon is FIXED; the cuspidal AVERAGES to KM_FT.

print(f"\n  As p → ∞, H → ∞:")
print(f"  Tr(e^{{-iBt}}) = e^{{-3it}} + (H-1)*KM_FT(t)")
print(f"  Photon: always magnitude 1, phase -3t")
print(f"  Cuspidal: (H-1)*|KM_FT(t)|, growing with H")
print(f"  The cuspidal DOMINATES at large H... but the photon")
print(f"  is the only mode with a FIXED phase (-3t, level-invariant)")
print(f"  while the cuspidal phase randomizes (Serre equidistribution)")
