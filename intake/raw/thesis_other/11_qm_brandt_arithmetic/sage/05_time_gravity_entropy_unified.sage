"""
05_time_gravity_entropy_unified.sage
Ward identity, Krein signature, Atkin-Lehner decomposition, and
tower entropy across all four framework levels. 2026-06-29.
"""

M = BrandtModule(167)
B = M.hecke_matrix(2)
eigenvalues = sorted([RR(e) for e in B.eigenvalues()], reverse=True)

# §1 Ward identity: row sums at all four levels
print("§1 Ward identity (row sums)")
for p in [167, 197, 263, 349]:
    Mp = BrandtModule(p)
    Bp = Mp.hecke_matrix(2)
    H = Bp.nrows()
    rs = set(int(sum(Bp[i,j] for j in range(H))) for i in range(H))
    print(f"  p={p}: H={H:2d}, row_sums={rs}")
    assert rs == {3}, f"FAIL at p={p}"

# §2 Krein signature
n_pos = sum(1 for e in eigenvalues if e > 0)
n_neg = sum(1 for e in eigenvalues if e < 0)
n_zero = sum(1 for e in eigenvalues if e == 0)
print(f"\n§2 Krein signature")
print(f"  positive: {n_pos}")
print(f"  negative: {n_neg}")
print(f"  zero: {n_zero}")
print(f"  index: {n_pos - n_neg}")
print(f"  product: {n_pos * n_neg}")
assert n_pos == 8 and n_neg == 7 and n_zero == 0

# §3 Eigenvalue table
print(f"\n§3 Eigenvalues")
for i, e in enumerate(eigenvalues):
    print(f"  λ_{i:2d} = {e:+10.6f}")

# §4 Atkin-Lehner decomposition at all four levels
print(f"\n§4 Atkin-Lehner N+/N- at each level")
total_Nm = 0
total_Np = 0
for p in [167, 197, 263, 349]:
    Mp = BrandtModule(p)
    Wp = Mp.hecke_matrix(p)
    Hp = Wp.nrows()
    W_eigs = [int(round(RR(e))) for e in Wp.eigenvalues()]
    nm = sum(1 for e in W_eigs if e == -1)
    np_ = sum(1 for e in W_eigs if e == 1)
    total_Nm += nm
    total_Np += np_
    asym = np_ - nm
    print(f"  p={p}: N+={np_:2d}, N-={nm:2d}, N+-N-={asym:+3d}")

print(f"\n  sum(N-) = {total_Nm}")
print(f"  sum(N+) = {total_Np}")
assert total_Nm == 24
assert total_Np == 60

# §5 Perfect-square orbit radii at cascade rungs
print(f"\n§5 Perfect-square orbit radii")
print(f"  {'d':>4s}  {'S':>4s}  {'(S+1)^2':>8s}  {'(2S+1)^2':>9s}  {'1/(S+1)':>10s}")
for d in [8, 16, 24, 32]:
    S = (d - 2) // 2
    ps = (S + 1)**2
    isco = (2*S + 1)**2
    ent = RR(1) / (S + 1)
    print(f"  {d:4d}  {S:4d}  {ps:8d}  {isco:9d}  {ent:10.6f}")

# §6 Commutativity check [W, B] = 0
W167 = M.hecke_matrix(167)
commutes = (W167 * B == B * W167)
W_sq = (W167 * W167 == matrix.identity(ZZ, 15))
print(f"\n§6 Atkin-Lehner properties at p=167")
print(f"  W^2 = I: {W_sq}")
print(f"  [W, T_2] = 0: {commutes}")

# §7 Simultaneous W and sign classification of eigenvalues
print(f"\n§7 Eigenvalue sign × W eigenvalue cross-table")
# Diagonalize B to get eigenvectors, check W action on each
B_RR = Matrix(RR, B)
evals_vecs = B_RR.eigenvectors_right()
W_RR = Matrix(RR, W167)
krein_pos_w_pos = 0; krein_pos_w_neg = 0
krein_neg_w_pos = 0; krein_neg_w_neg = 0
for ev, vecs, mult in evals_vecs:
    for v in vecs:
        wv = W_RR * v
        # Check if Wv = +v or -v
        if (wv - v).norm() < 0.01:
            w_sign = +1
        elif (wv + v).norm() < 0.01:
            w_sign = -1
        else:
            w_sign = 0
        if ev > 0 and w_sign == 1: krein_pos_w_pos += 1
        elif ev > 0 and w_sign == -1: krein_pos_w_neg += 1
        elif ev < 0 and w_sign == 1: krein_neg_w_pos += 1
        elif ev < 0 and w_sign == -1: krein_neg_w_neg += 1

print(f"           W=+1  W=-1")
print(f"  Krein+:  {krein_pos_w_pos:4d}  {krein_pos_w_neg:4d}")
print(f"  Krein-:  {krein_neg_w_pos:4d}  {krein_neg_w_neg:4d}")

print(f"\nDone.")
