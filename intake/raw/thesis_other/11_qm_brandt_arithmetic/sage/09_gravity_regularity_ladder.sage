"""
09_gravity_regularity_ladder.sage
Hecke regularity / trace / Laplacian-gap / eigenvalues at the four framework Hecke
frequencies, and the regularity ladder trace(q) = reg(next q): 3 -> 4 -> 6 -> 8 -> 14.
At gravity (q=7), reg x trace = 8 x 14 = 112 = 2*56 (the bridge number) -- NOT 8*pi.
The Einstein coupling 8*pi*G is NOT derived here and remains open (Ch11 §11.6.8 / §11.9).
2026-06-29.
"""

M = BrandtModule(167)

print("Force  q  reg  trace  det       eigenvalues(L_q)")
print("-" * 70)

for q_val in [2, 3, 5, 7]:
    B_q = M.hecke_matrix(q_val)
    H = B_q.nrows()
    reg = int(q_val + 1)

    rs = set(int(sum(B_q[i,j] for j in range(H))) for i in range(H))
    assert rs == {reg}, f"FAIL: q={q_val} row sums={rs}"

    tr = int(B_q.trace())
    det_val = int(B_q.det())

    L_q = reg * matrix.identity(ZZ, H) - B_q
    l_eigs = sorted([RR(e) for e in L_q.eigenvalues()])
    gap = min(e for e in l_eigs if e > 0.01)

    force = {2: "EM", 3: "strong", 5: "weak", 7: "grav"}[q_val]
    print(f"{force:6s} {q_val:2d}  {reg:3d}  {tr:5d}  {det_val:9d}   gap={gap:.4f}")

# Regularity ladder
print("\nRegularity ladder:")
traces = {}
for q_val in [2, 3, 5, 7]:
    B_q = M.hecke_matrix(q_val)
    traces[q_val] = int(B_q.trace())
    print(f"  q={q_val}: reg={q_val+1}, trace={traces[q_val]}")

# Check: each trace = next regularity
print("\nTrace(q) = reg(next q)?")
pairs = [(2,3), (3,5), (5,7)]
for q1, q2 in pairs:
    match = traces[q1] == q2 + 1
    print(f"  trace(T_{q1})={traces[q1]}, reg(T_{q2})={q2+1}, match={match}")

# Gravity product: reg × trace at q=7
B7 = M.hecke_matrix(7)
reg7 = 8
tr7 = int(B7.trace())
prod = reg7 * tr7
print(f"\nGravity: reg×trace = {reg7}×{tr7} = {prod}")
assert prod == 112

# L_7 diagonal (non-uniform due to self-loops)
L7 = 8 * matrix.identity(ZZ, 15) - B7
diag_L7 = [int(L7[i,i]) for i in range(15)]
print(f"\nL_7 diagonal: {diag_L7}")
print(f"L_7 row sums: {set(int(sum(L7[i,j] for j in range(15))) for i in range(15))}")

# Full eigenvalue spectrum of B_7
eigs_B7 = sorted([RR(e) for e in B7.eigenvalues()], reverse=True)
print(f"\nB_7(167) eigenvalues:")
for i, e in enumerate(eigs_B7):
    print(f"  λ_{i:2d} = {e:+10.4f}")

n_pos = sum(1 for e in eigs_B7 if e > 0)
n_neg = sum(1 for e in eigs_B7 if e < 0)
print(f"\nB_7 Krein: ({n_pos}+, {n_neg}-), index={n_pos-n_neg}")

print("\nDone.")
