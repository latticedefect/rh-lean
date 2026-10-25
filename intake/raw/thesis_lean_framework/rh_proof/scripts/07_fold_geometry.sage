#!/usr/bin/env sage
"""
Verification script 07: Fold geometry — photon-golden orthogonality.

Reproduces: proof.md Section 8 item 4 (|<photon|golden>| = 0.000000).
"""
import numpy as np

print("=" * 70)
print("SCRIPT 07 — FOLD GEOMETRY: PHOTON-GOLDEN ORTHOGONALITY")
print("=" * 70)

B167 = BrandtModule(167)
T2 = np.array(B167.hecke_matrix(2), dtype=float)
dim = 15

evals, evecs = np.linalg.eig(T2)
evals = np.real(evals)
evecs = np.real(evecs)
idx = np.argsort(-evals)
evals = evals[idx]
evecs = evecs[:, idx]

print("\n1. EIGENVALUES")
for k in range(dim):
    tag = ""
    if abs(evals[k] - 3.0) < 0.001: tag = " <- photon"
    elif abs(evals[k] - 0.618034) < 0.001: tag = " <- phi (golden)"
    elif abs(evals[k] + 1.618034) < 0.001: tag = " <- -1/phi (anti-golden)"
    print("   lambda_%d = %+10.6f%s" % (k, evals[k], tag))

v_photon = evecs[:, 0]
print("\n2. PHOTON EIGENVECTOR")
print("   Uniformity (max/min of |v|): %.6f" %
      (max(abs(v_photon)) / min(abs(v_photon))))

print("\n3. PHOTON-GOLDEN ORTHOGONALITY")
for k in range(1, dim):
    if abs(evals[k] - 0.618034) < 0.001 or abs(evals[k] + 1.618034) < 0.001:
        overlap = abs(np.dot(v_photon, evecs[:, k]))
        label = "phi" if evals[k] > 0 else "-1/phi"
        print("   |<photon | %s>| = %.6f" % (label, overlap))

print("\n4. GOLDEN PLANE GEOMETRY")
phi_idx = None
antiphi_idx = None
for k in range(dim):
    if abs(evals[k] - 0.618034) < 0.001: phi_idx = k
    if abs(evals[k] + 1.618034) < 0.001: antiphi_idx = k

if phi_idx is not None and antiphi_idx is not None:
    coords = np.column_stack([evecs[:, phi_idx], evecs[:, antiphi_idx]])
    radii = np.sqrt(coords[:, 0]**2 + coords[:, 1]**2)
    nonzero = radii > 0.01
    print("   Vertices with nonzero golden-plane coords: %d / %d" %
          (sum(nonzero), dim))
    for i in range(dim):
        if nonzero[i]:
            print("     vertex %d: radius = %.6f (1/sqrt(2) = %.6f)" %
                  (i, radii[i], 1.0/np.sqrt(2)))

print("\n" + "=" * 70)
print("SCRIPT 07 COMPLETE")
print("=" * 70)
