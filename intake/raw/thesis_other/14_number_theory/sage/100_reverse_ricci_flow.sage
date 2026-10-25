"""
100_reverse_ricci_flow.sage
REVERSE RICCI FLOW on B_2(167).

Forward flow: 15 → 12 + 3 (compression, W-entropy decreasing)
Reverse flow: 12 → 15 (expansion, W-entropy increasing)

The forward flow PRODUCES the cuboctahedron (Ch 4 §4.6.6).
The reverse flow should RECONSTRUCT the full spectrum.

Key question: does the reverse flow force the Eisenstein eigenvalue
to stay at q+1 = 3? If yes, that's a dynamical proof of Goldstone
protection — the photon CANNOT leave its eigenvalue under the flow.

And: does the reconstruction from the 12-core uniquely determine
the 15-vertex spectrum? If yes, the IR fixed point (proved to have
the photon at q+1) forces the UV spectrum to have the photon at q+1,
which forces the Ihara zeros onto the critical circle.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" REVERSE RICCI FLOW ON B_2(167)")
print("=" * 72)

BM = BrandtModule(167)
B = BM.hecke_matrix(2)
B_mat = matrix(ZZ, 15, 15, lambda i,j: B[i,j])
B_np = np.array(B_mat, dtype=float)

# The 12-vertex core from the Ricci flow surgery (Ch 4 §4.6.6)
# Core vertices: {1,2,3,4,5,6,7,8,9,10,13,14} (0-indexed)
# Shed vertices: {0, 11, 12}
core_vertices = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
shed_vertices = [0, 11, 12]

# Extract the core submatrix
core_idx = core_vertices
B_core = B_np[np.ix_(core_idx, core_idx)]

print("\n§1 THE 12-VERTEX CORE")
print("-" * 60)

core_evs = sorted(np.linalg.eigvalsh(B_core), reverse=True)
print(f"  Core eigenvalues: {[f'{e:.4f}' for e in core_evs]}")
print(f"  Core Perron: {core_evs[0]:.6f} (full graph: 3.0)")
print(f"  Core trace: {sum(core_evs):.4f} (full: 4)")
print(f"  Core det: {np.prod(core_evs):.4f}")

# Check: does the core carry the golden polynomial?
# The golden eigenvalues of the full graph are 1/phi and -phi
phi = (1 + np.sqrt(5)) / 2
print(f"\n  Golden check on the core:")
print(f"  1/phi = {1/phi:.6f}, -phi = {-phi:.6f}")
golden_present = any(abs(e - 1/phi) < 0.01 for e in core_evs) and \
                 any(abs(e + phi) < 0.01 for e in core_evs)
print(f"  Golden pair in core spectrum: {golden_present}")

# §2 THE REVERSE FLOW: RECONSTRUCT THE FULL SPECTRUM
print("\n\n§2 REVERSE FLOW: CAN THE CORE RECONSTRUCT THE FULL SPECTRUM?")
print("-" * 60)

# The full matrix has block structure:
# B = [[B_cc, B_cs], [B_sc, B_ss]]
# where c = core, s = shed
B_cs = B_np[np.ix_(core_idx, shed_vertices)]
B_sc = B_np[np.ix_(shed_vertices, core_idx)]
B_ss = B_np[np.ix_(shed_vertices, shed_vertices)]

print(f"  B_core (12x12): trace = {np.trace(B_core):.0f}")
print(f"  B_shed (3x3): trace = {np.trace(B_ss):.0f}")
print(f"  B_cs shape: {B_cs.shape}, nonzero entries: {np.count_nonzero(B_cs)}")
print(f"  B_sc shape: {B_sc.shape}, nonzero entries: {np.count_nonzero(B_sc)}")

# The shed-core coupling
print(f"\n  Core-shed coupling matrix B_cs:")
print(f"  {B_cs}")
print(f"\n  Shed-core coupling matrix B_sc:")
print(f"  {B_sc}")
print(f"\n  Shed self-interaction B_ss:")
print(f"  {B_ss}")

# §3 THE SCHUR COMPLEMENT: THE CORE'S EFFECTIVE OPERATOR
print("\n\n§3 SCHUR COMPLEMENT: THE CORE'S EFFECTIVE OPERATOR")
print("-" * 60)

# The effective operator on the core, after integrating out the shed:
# B_eff = B_core + B_cs (zI - B_ss)^{-1} B_sc
# At z = 3 (the Perron eigenvalue):
z = 3.0
zI_minus_Bss = z * np.eye(3) - B_ss
try:
    inv_term = np.linalg.solve(zI_minus_Bss, B_sc)
    B_eff_correction = B_cs @ inv_term
    B_eff = B_core + B_eff_correction

    eff_evs = sorted(np.linalg.eigvalsh(B_eff), reverse=True)
    print(f"  B_eff eigenvalues at z=3:")
    print(f"  {[f'{e:.4f}' for e in eff_evs]}")
    print(f"  Perron of B_eff: {eff_evs[0]:.6f}")
    print(f"  Does Perron = 3? {abs(eff_evs[0] - 3.0) < 0.01}")
except Exception as ex:
    print(f"  Schur computation failed: {ex}")

# Try at different z values
print(f"\n  Perron of B_eff(z) at various z:")
print(f"  {'z':>6s} {'Perron(B_eff)':>14s} {'= z?':>6s}")
print("  " + "-" * 30)

for z in [2.0, 2.5, 2.9, 3.0, 3.1, 3.5, 4.0, 5.0]:
    try:
        zI_Bss = z * np.eye(3) - B_ss
        if abs(np.linalg.det(zI_Bss)) < 1e-10:
            print(f"  {z:>6.1f}   (singular)")
            continue
        inv_t = np.linalg.solve(zI_Bss, B_sc)
        B_eff_z = B_core + B_cs @ inv_t
        evs_z = sorted(np.linalg.eigvalsh(B_eff_z), reverse=True)
        match = abs(evs_z[0] - z) < 0.01
        print(f"  {z:>6.1f} {evs_z[0]:>14.6f} {'YES' if match else 'no':>6s}")
    except:
        print(f"  {z:>6.1f}   (failed)")

# §4 THE FIXED POINT: z WHERE Perron(B_eff(z)) = z
print("\n\n§4 THE FIXED POINT: z WHERE Perron(B_eff(z)) = z")
print("-" * 60)

# This is the REVERSE of the alpha Banach iteration!
# The alpha iteration: beta -> 137 + resolvent(beta) has fixed point at alpha^{-1}
# Here: z -> Perron(B_eff(z)) should have fixed point at q+1 = 3

# Iterate: z_{n+1} = Perron(B_eff(z_n))
z = 2.5  # start below
print(f"  Iterating z -> Perron(B_eff(z)), starting at z = {z}")
for step in range(20):
    try:
        zI_Bss = z * np.eye(3) - B_ss
        if abs(np.linalg.det(zI_Bss)) < 1e-10:
            print(f"    Step {step}: z = {z:.10f} (singular)")
            break
        inv_t = np.linalg.solve(zI_Bss, B_sc)
        B_eff_z = B_core + B_cs @ inv_t
        evs_z = sorted(np.linalg.eigvalsh(B_eff_z), reverse=True)
        z_new = evs_z[0]
        converged = abs(z_new - z) < 1e-12
        print(f"    Step {step:>2d}: z = {z:.10f} -> Perron = {z_new:.10f} (delta = {z_new-z:+.2e})")
        if converged:
            print(f"    CONVERGED at z = {z_new:.10f}")
            break
        z = z_new
    except Exception as ex:
        print(f"    Step {step}: failed ({ex})")
        break

print(f"\n  Fixed point: z* = {z:.10f}")
print(f"  q + 1 = 3.0")
print(f"  z* = q + 1? {abs(z - 3.0) < 0.001}")

# §5 THE REVERSE FLOW AT EVERY FRAMEWORK PRIME
print("\n\n§5 FIXED POINT z* AT EVERY FRAMEWORK PRIME")
print("-" * 60)

framework_primes = [23, 67, 107, 167, 197, 263, 349]

for p in framework_primes:
    try:
        BM_p = BrandtModule(p)
        B_p = BM_p.hecke_matrix(2)
        n = B_p.nrows()
        B_p_np = np.array(matrix(ZZ, n, n, lambda i,j: B_p[i,j]), dtype=float)

        # Find the Perron eigenvector
        evals, evecs = np.linalg.eigh(B_p_np)
        perron_idx = np.argmax(evals)
        perron_vec = evecs[:, perron_idx]

        # Identify the "shed" as the vertices with smallest Perron weight
        # (the vertices the Ricci flow would strip)
        abs_weights = np.abs(perron_vec)
        n_shed = max(1, n - int(round(n * 0.8)))  # strip ~20%

        # Sort by weight, take the lowest as shed
        sorted_idx = np.argsort(abs_weights)
        shed_idx = list(sorted_idx[:n_shed])
        core_idx_p = list(sorted_idx[n_shed:])

        if len(shed_idx) == 0 or len(core_idx_p) < 2:
            continue

        B_core_p = B_p_np[np.ix_(core_idx_p, core_idx_p)]
        B_cs_p = B_p_np[np.ix_(core_idx_p, shed_idx)]
        B_sc_p = B_p_np[np.ix_(shed_idx, core_idx_p)]
        B_ss_p = B_p_np[np.ix_(shed_idx, shed_idx)]

        # Iterate to fixed point
        z = 2.5
        for step in range(30):
            try:
                zI_Bss = z * np.eye(len(shed_idx)) - B_ss_p
                if abs(np.linalg.det(zI_Bss)) < 1e-10:
                    break
                inv_t = np.linalg.solve(zI_Bss, B_sc_p)
                B_eff_z = B_core_p + B_cs_p @ inv_t
                evs_z = sorted(np.linalg.eigvalsh(B_eff_z), reverse=True)
                z_new = evs_z[0]
                if abs(z_new - z) < 1e-10:
                    z = z_new
                    break
                z = z_new
            except:
                break

        print(f"  p = {p:>3d}: H = {n:>2d}, core = {len(core_idx_p):>2d}, shed = {len(shed_idx):>2d}, "
              f"z* = {z:.6f}, = q+1? {abs(z - 3.0) < 0.01}")

    except Exception as ex:
        print(f"  p = {p:>3d}: failed ({ex})")

# §6 WHAT THIS MEANS
print("\n\n§6 INTERPRETATION")
print("-" * 60)
print("""
  The Schur complement B_eff(z) = B_core + B_cs(zI - B_ss)^{-1}B_sc
  is the EFFECTIVE OPERATOR on the core after integrating out the shed
  at spectral parameter z.

  The fixed point z* where Perron(B_eff(z*)) = z* is the eigenvalue
  that the core RECONSTRUCTS when the shed is integrated out.

  If z* = q+1 = 3 at every level, this means:
  The reverse Ricci flow (expanding from the core back to the full graph)
  ALWAYS reconstructs the photon at q+1 = 3. The photon eigenvalue is
  a FIXED POINT of the core-shed reconstruction — it cannot drift.

  This is the dynamical statement of Goldstone protection:
  - Forward flow: compress 15 → 12, photon deforms but stays positive (PF)
  - Reverse flow: expand 12 → 15, photon returns to q+1 = 3 (fixed point)
  - The photon is trapped at q+1 by the fixed-point structure of the
    core-shed Schur complement

  For RH: if the photon is TRAPPED at q+1 under both forward and reverse
  flow at every level, then ζ's Eisenstein eigenvalue is locked, and the
  Ihara zeta's photon factor (1-u)(1-qu) with zeros at u=1 and u=1/q
  is forced — the photon cannot acquire new zeros off the critical circle.
""")
