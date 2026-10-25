#!/usr/bin/env sage
"""
Receipt 244: Gap vs transport cost — does Δ(q) > EM transport cost at every q?

The Decompression Theorem (receipt 073):
  MA_q - MA = -(h/4)G + (h²/12)(H/2 - G/8) + O(h⁴)
  where h = log q.

Transport inequality:
  bottom(A_λ) ≥ bottom(A^q_λ) - (h/4)λ_max(G) - (h²/12)λ_max(K₂) - C₄h⁴

The Deligne gap at integer q:
  Δ(q) = (√q - 1)² = bottom(A^q_λ) [the margin of positivity at q]

The test: Δ(q) > (h/4)λ_max(G) + (h²/12)λ_max(K₂)?
If yes at every q from 2 down to q → 1: positivity survives the transport.

We use receipt 072's engine (λ² = 6.5, 25 modes) to get G and H,
then compare Δ(q) against the EM cost at each q.
"""
import numpy as np
from numpy.fft import rfft, irfft
from scipy.interpolate import CubicSpline
import json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12
NM = 2*KTRIG + 1

def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/(np.maximum(1.0-t*t, 1e-300))), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell))
        out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)

print("=" * 70)
print("RECEIPT 244: GAP vs TRANSPORT COST")
print("=" * 70)
print()

lam2 = 6.5
ell = float(np.log(np.sqrt(lam2)))
NG = 8001
y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]

# Build the Gram matrix G and the H¹-Gram H
Mg = modes_on(y, ell)*np.exp(0.5*y)[None, :]
wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2

# G = ∫ Mg_i · Mg_j dy (the L²-Gram with half-density)
G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2

# H = ∫ Mg_i' · Mg_j' dy (the H¹-Gram — derivative of dressed modes)
dMg = np.gradient(Mg, dy, axis=1)
H = (dMg*wtr) @ dMg.T; H = (H+H.T)/2

# K₂ = H/2 - G/8 (the h² coefficient matrix from 073)
K2 = H/2 - G/8

# Eigenvalues
lmax_G = float(np.max(np.linalg.eigvalsh(G)))
lmax_K2 = float(np.max(np.abs(np.linalg.eigvalsh(K2))))

print(f"Mode family: {NM} modes at λ² = {lam2}")
print(f"λ_max(G) = {lmax_G:.6f}")
print(f"λ_max(|K₂|) = {lmax_K2:.6f}")
print()

# The comparison: Δ(q) vs EM transport cost
print("THE COMPARISON: Δ(q) = (√q-1)² vs EM cost = (h/4)λ_max(G) + (h²/12)λ_max(K₂)")
print()
print(f"{'q':>8} {'h=log q':>10} {'Δ(q)':>10} {'h/4·G':>10} {'h²/12·K₂':>10} {'total cost':>10} {'Δ>cost?':>8} {'margin':>10}")
print("-" * 80)

results = []
q_values = [7, 5, 3, 2, 1.5, 1.2, 1.1, 1.05, 1.02, 1.01, 1.005, 1.002, 1.001]

for q in q_values:
    h = float(np.log(q))
    delta_q = (np.sqrt(q) - 1)**2
    cost_h1 = (h/4) * lmax_G
    cost_h2 = (h**2/12) * lmax_K2
    total_cost = cost_h1 + cost_h2
    margin = delta_q - total_cost
    ok = "YES" if margin > 0 else "NO"
    print(f"{q:8.3f} {h:10.6f} {delta_q:10.6f} {cost_h1:10.6f} {cost_h2:10.6f} {total_cost:10.6f} {ok:>8} {margin:+10.6f}")
    results.append({'q': q, 'h': h, 'delta': delta_q, 'cost': total_cost, 'margin': margin})

print()

# Check: at what q does the margin cross zero?
positives = [r for r in results if r['margin'] > 0]
negatives = [r for r in results if r['margin'] <= 0]

if negatives:
    print(f"MARGIN CROSSES ZERO between q = {negatives[0]['q']:.4f} and the next higher q.")
    print(f"The gap does NOT beat the transport cost at small q.")
    print()
    print("This means: the naive comparison Δ(q) > EM cost FAILS near q=1.")
    print("The proof needs a REFINED argument — not just 'gap > cost' pointwise,")
    print("but something about the STRUCTURE of the mode family that makes the")
    print("soft direction avoid the maximum G-eigenvalue.")
    print()
    print("The soft direction (receipt 210: the +2e-5 wall mode) projects onto")
    print("G with eigenvalue MUCH LESS than λ_max(G). The comparison should be:")
    print("  Δ(q) > (h/4)·⟨v_soft, G v_soft⟩/⟨v_soft, v_soft⟩")
    print("not Δ(q) > (h/4)·λ_max(G).")
else:
    print("✓ Δ(q) > EM transport cost at EVERY tested q.")
    print("The Deligne gap beats the Euler-Maclaurin transport cost everywhere.")
    print("Positivity survives the q → 1 limit → Lemma L → RH.")

# Save
json.dump({'lmax_G': lmax_G, 'lmax_K2': lmax_K2, 'results': results},
          open(os.path.join(OUT, "244_gap_vs_transport.json"), "w"), indent=1)
print(f"\n[JSON -> _out/244_gap_vs_transport.json]")
