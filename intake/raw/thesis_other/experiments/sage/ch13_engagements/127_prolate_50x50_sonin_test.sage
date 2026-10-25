# =============================================================================
# 127_prolate_50x50_sonin_test.sage — THE GATE: does dim(Sonin) = 2 = N₋ hold at scale?
#
# Script 126 found dim(Sonin) = 2 at 15×15. This scales to 30×30 and 50×50.
# If dim(Sonin) stays at 2 → Sonin = orbit-a → Deligne controls → path to RH.
# If dim(Sonin) grows → truncation artifact → recalibrate.
# =============================================================================

import numpy as np
from scipy.special import gamma as Gamma_func
from scipy.linalg import eigh
from scipy.integrate import quad
from sage.all import prime_range, Newforms

N_level = 167
forms = Newforms(N_level, 2, names='a')
f = forms[1]
K = f.hecke_eigenvalue_field(); sig = K.complex_embeddings()[0]
def ap(p):
    try: return float(sig(f.coefficient(p)))
    except: return float(f.coefficient(p))

print("=" * 72)
print(" 127  THE GATE: dim(Sonin) at 30×30 and 50×50 truncation")
print("      (script 126 found dim=2=N₋ at 15×15 — does it hold?)")
print("=" * 72)

def spectral_measure(s):
    g = Gamma_func(complex(0.25, s/2))
    return abs(g)**2 / (4 * np.pi**2)

def build_jacobi(Nj, grid_size=1500, grid_range=60):
    """Build Jacobi matrix via Lanczos on the archimedean spectral measure."""
    s_grid = np.linspace(-grid_range, grid_range, grid_size)
    ds = s_grid[1] - s_grid[0]
    w_grid = np.array([spectral_measure(s) for s in s_grid])

    q0 = np.ones_like(s_grid)
    q0 /= np.sqrt(np.sum(q0**2 * w_grid) * ds)
    q_list = [q0]
    a_coeffs = []
    b_coeffs = [0.0]

    for n in range(Nj):
        sq = s_grid * q_list[-1]
        a_n = np.sum(sq * q_list[-1] * w_grid) * ds
        a_coeffs.append(a_n)
        if n == 0:
            r = sq - a_n * q_list[-1]
        else:
            r = sq - a_n * q_list[-1] - b_coeffs[-1] * q_list[-2]
        b_np1 = np.sqrt(np.sum(r**2 * w_grid) * ds)
        b_coeffs.append(b_np1)
        if b_np1 < 1e-12: break
        q_list.append(r / b_np1)

    return a_coeffs, b_coeffs, q_list, s_grid, w_grid

def build_semilocal_prolate(Nj, P_max, grid_size=1500, grid_range=60):
    """Build W = J² + N + prime_terms at given truncation."""
    a_coeffs, b_coeffs, q_list, s_grid, w_grid = build_jacobi(Nj, grid_size, grid_range)
    Nact = len(a_coeffs)

    # Jacobi matrix J
    J = np.zeros((Nact, Nact))
    for i in range(Nact):
        J[i, i] = a_coeffs[i]
        if i + 1 < Nact:
            J[i, i+1] = b_coeffs[i+1]
            J[i+1, i] = b_coeffs[i+1]

    # Grading N
    N_grade = np.diag(np.arange(Nact, dtype=float))

    # W_arch = J² + N
    W = J @ J + N_grade

    # Prime terms on the Jacobi basis
    for p in prime_range(2, P_max):
        a = ap(p)
        bound = 2*np.sqrt(float(p))
        if abs(a) > bound + 0.01: continue
        ratio = min(max(a / bound, -1), 1)
        theta = np.arccos(ratio)

        for m in range(1, 4):
            u = m * np.log(float(p))
            coeff = 2 * np.cos(m*theta) * np.log(float(p)) / float(p)**(m/2.0) / np.pi

            idx = np.argmin(np.abs(s_grid - u))
            if idx >= len(s_grid) - 1 or idx <= 0: continue
            qj_vals = np.array([q_list[j][idx] if j < len(q_list) else 0 for j in range(Nact)])

            for j in range(Nact):
                for k in range(Nact):
                    W[j, k] -= coeff * qj_vals[j] * qj_vals[k]

    return W, b_coeffs

# Run at multiple truncation sizes
print("\n  size   grid   P_max   b₁          dim(Sonin)  min_eig       gap         N₋=2?")
print("  " + "-" * 75)

for Nj, gs, gr, Pm in [(15, 800, 40, 200), (20, 1000, 50, 300), (30, 1200, 60, 400), (40, 1500, 70, 500), (50, 2000, 80, 500)]:
    W, b_coeffs = build_semilocal_prolate(Nj, Pm, grid_size=gs, grid_range=gr)
    Nact = W.shape[0]
    eigs = sorted(eigh(W, eigvals_only=True))
    neg = [e for e in eigs if e < -1e-8]
    pos = [e for e in eigs if e > 1e-8]
    n_neg = len(neg)
    min_e = eigs[0]
    gap = (min(pos) - max(neg)) if neg and pos else float('inf')
    b1 = b_coeffs[1] if len(b_coeffs) > 1 else 0

    match = "YES" if n_neg == 2 else "NO"
    print(f"  {Nact:>4}   {gs:>4}   {Pm:>4}   {b1:.6f}   {n_neg:>2}          {min_e:+12.2f}   {gap:>10.2f}   {match}")

print(f"\n{'=' * 72}")
print(f" THE ANSWER: does dim(Sonin) = 2 = N₋ hold at scale?")
print(f" If YES at 50×50 → Sonin = orbit-a → Deligne controls → path to RH")
print(f" If NO → truncation artifact → recalibrate")
print(f"{'=' * 72}")
