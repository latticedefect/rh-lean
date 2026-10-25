# =============================================================================
# Receipt 238a: Core-restricted magnetic-current correlator
# =============================================================================
#
# Ch10 §10.4.1 computes M_k = -(B^k)_{00} at vertex 0 (a shed vertex) and gets
# framework integers: {1, 1, 3, 5, 15, 29, 91, 189}.
#
# Vertex 0 is SHED by the Ricci flow. What happens when we compute the same
# correlator at the core vertices? Specifically:
#   - Vertex 14 (the unique core vertex with a surviving self-loop, Tr(core) = 1)
#   - The average over all 12 core vertices
#   - The max over core vertices
#
# If the core-vertex walks give a different integer sequence, that IS the
# IR effective Lagrangian — the low-energy theory with UV kinematics
# integrated out.
# =============================================================================

from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()  # 15

# The 12-core vertices (from receipt 236i)
core = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
shed = [0, 11, 12]

print("=" * 80)
print("RECEIPT 238a: CORE-RESTRICTED MAGNETIC-CURRENT CORRELATOR")
print("=" * 80)
print()

# ── Part 1: Walk counts (B^k)_{vv} at each vertex ────────────────────────────
print("Part 1: Diagonal walk counts (B^k)_{vv} for k = 0..10")
print("=" * 80)
print()

max_k = 10
B_powers = [Matrix(ZZ, identity_matrix(n))]
for k in range(1, max_k + 1):
    B_powers.append(B_powers[-1] * B)

# Header
header = f"{'v':>4} | {'type':>6} |"
for k in range(max_k + 1):
    header += f" {'k='+str(k):>6}"
print(header)
print("-" * len(header))

for v in range(n):
    vtype = "CORE" if v in core else "SHED"
    row = f"{v:4d} | {vtype:>6} |"
    for k in range(max_k + 1):
        val = int(B_powers[k][v, v])
        row += f" {val:6d}"
    print(row)

print()

# ── Part 2: The ch10 correlator M_k = -(B^k)_{00} ───────────────────────────
print("Part 2: Ch10 correlator M_k = -(B^k)_{00} at vertex 0 (shed)")
print("-" * 60)
print()
print("  k | M_k = -(B^k)_{00} | ch10 reading")
print("  --|-------------------|-------------")
readings = ['trivial', 'self-loop', '-n_c', '-S', '-H(167)', '-m_8', '-b·N_+', '-n_c³·b', '', '', '']
for k in range(max_k + 1):
    val = -int(B_powers[k][0, 0])
    reading = readings[k] if k < len(readings) else ''
    print(f"  {k} | {val:18d} | {reading}")

print()

# ── Part 3: Correlator at vertex 14 (surviving self-loop in core) ─────────────
print("Part 3: Correlator at vertex 14 (unique core self-loop, Tr(core)=1)")
print("-" * 60)
print()
print("  k | -(B^k)_{14,14} | ratio to M_k(v=0) | framework?")
print("  --|----------------|--------------------|-----------")
for k in range(max_k + 1):
    val14 = -int(B_powers[k][14, 14])
    val0 = -int(B_powers[k][0, 0])
    if val0 != 0:
        ratio = float(val14) / float(val0)
        ratio_str = f"{ratio:.4f}"
    else:
        ratio_str = "---"
    print(f"  {k} | {val14:14d} | {ratio_str:>18} |")

print()

# ── Part 4: Average correlator over all core vertices ─────────────────────────
print("Part 4: Average (B^k)_{vv} over the 12-core vertices")
print("-" * 60)
print()
print("  k | Σ (B^k)_{vv} (core) | avg (core) | Σ (B^k)_{vv} (shed) | ratio core/total")
print("  --|---------------------|------------|---------------------|------------------")
for k in range(max_k + 1):
    core_sum = sum(int(B_powers[k][v, v]) for v in core)
    shed_sum = sum(int(B_powers[k][v, v]) for v in shed)
    total = core_sum + shed_sum  # = Tr(B^k) = σ_k
    avg_core = float(core_sum) / 12.0
    if total != 0:
        ratio = float(core_sum) / float(total)
    else:
        ratio = 0.0
    print(f"  {k} | {core_sum:19d} | {avg_core:10.4f} | {shed_sum:19d} | {ratio:.6f}")

print()
print("  Note: Σ(B^k)_{vv} over all v = Tr(B^k) = σ_k")
print(f"  σ₁ = {int(B.trace())} = Tr(B) (check: 4)")
print(f"  σ₂ = {int((B*B).trace())} (check: 50)")
print(f"  σ₃ = {int((B*B*B).trace())} (check: 34)")
print()

# ── Part 5: The core walk-sum as potential IR effective action ─────────────────
print("Part 5: Core trace walk-sum (the IR effective action's resolvent trace)")
print("-" * 60)
print()
print("  The resolvent trace at the Banach fixed point β* = 137.036:")
print("  Tr[B(β*I - B)⁻¹] = Σ_k σ_k/β*^k")
print()
print("  For the CORE-restricted trace:")
print("  Tr_core[B^k] = Σ_{v∈core} (B^k)_{vv}")
print()

beta_star = 137.035999084
print(f"  β* = {beta_star}")
print()

# Full resolvent trace
full_resolvent = sum(int((B_powers[k]).trace()) / beta_star**k for k in range(1, max_k + 1))
core_resolvent = sum(sum(int(B_powers[k][v, v]) for v in core) / beta_star**k for k in range(1, max_k + 1))
shed_resolvent = sum(sum(int(B_powers[k][v, v]) for v in shed) / beta_star**k for k in range(1, max_k + 1))

print(f"  Full resolvent trace (all 15):  {full_resolvent:.10f}")
print(f"  Core resolvent trace (12-core): {core_resolvent:.10f}")
print(f"  Shed resolvent trace (3-shed):  {shed_resolvent:.10f}")
print(f"  Ratio core/full:                {core_resolvent/full_resolvent:.10f}")
print(f"  Ratio shed/full:                {shed_resolvent/full_resolvent:.10f}")
print()

# ── Part 6: Does vertex 14 give integer sequences? ────────────────────────────
print("Part 6: Walk-count sequences at each core vertex (looking for integers)")
print("-" * 60)
print()
print("  Vertex 14 sequence (B^k)_{14,14} for k=0..10:")
seq14 = [int(B_powers[k][14, 14]) for k in range(max_k + 1)]
print(f"    {seq14}")
print()

# Check which core vertices give "nice" sequences
print("  Checking all core vertices for framework-integer patterns:")
print()
framework_ints = {1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19,
                  20, 21, 24, 25, 27, 29, 30, 34, 36, 42, 47, 48, 50, 54,
                  72, 91, 107, 120, 133, 137, 144, 167, 189, 214, 240, 273}

for v in core:
    seq = [int(B_powers[k][v, v]) for k in range(max_k + 1)]
    fw_count = sum(1 for x in seq if abs(x) in framework_ints)
    print(f"    v={v:2d}: {seq}  (framework hits: {fw_count}/{max_k+1})")

print()
print("=" * 80)
print("ANALYSIS")
print("=" * 80)
print()
print("The key question: does the 12-core carry its own 'effective action'")
print("distinct from the full B₂(167)? If the core traces give a different")
print("converging resolvent, that's the IR Lagrangian — the theory AFTER the")
print("Ricci flow has run, with the UV kinematic structure (vertices 0,11,12)")
print("integrated out.")
