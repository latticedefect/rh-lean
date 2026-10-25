#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
150_s3_proof_attempt.sage — THE |S|=3 PROOF ATTEMPT

Prove (or find the obstruction to proving): |D(H)| <= C * log^2(H) at
S = {2,3,5} with C independent of H.

THE STRATEGY (from 138 + 149b):
  1. The commas at |S|=3 are a cut-and-project set from Z^3 via
     L(a,b,c) = a*log2 + b*log3 + c*log5, window |L| <= 0.5
  2. The signed sum D = sum chi(v) with chi = (-1)^{a+b+c}
  3. 149b: D = sum of 4 complementary-pair contributions, interleaved
     by height, with max|D|/4 ~ 5 (bounded)
  4. 138: the jumps come from MIXED 3D vectors, not per-pair CFs
  5. The Jacobi-Perron algorithm gives the 2D CF of (log2/log5, log3/log5)
     — its convergent vectors should be the BLOCK boundaries

THE COMPUTATION:
  (A) Compute the Jacobi-Perron algorithm for theta = (log2/log5, log3/log5)
  (B) Identify the JP convergent vectors
  (C) Decompose D(H) into JP blocks and measure the per-block signed sum
  (D) Does the per-block sum stay bounded?
  (E) If yes, |D(H)| <= (number of blocks) * (max per-block sum)
      and #blocks ~ log^2(H) (the 2D Ostrowski analog)
      => |D(H)| <= C * log^2(H), QED at |S|=3.

No baked conclusions. The data decides.
"""
import math, json

LOG2 = math.log(2)
LOG3 = math.log(3)
LOG5 = math.log(5)
U = 0.5

print("=" * 72)
print("150: |S|=3 PROOF ATTEMPT — JP blocks and per-block signed sums")
print("=" * 72)

# =====================================================================
# A. The Jacobi-Perron algorithm for (log2/log5, log3/log5)
# =====================================================================
print("\n--- A. Jacobi-Perron algorithm ---")

from sage.all import RealField
RR300 = RealField(300)

theta1 = RR300(log(RR300(2))) / RR300(log(RR300(5)))  # log2/log5 ~ 0.4307
theta2 = RR300(log(RR300(3))) / RR300(log(RR300(5)))  # log3/log5 ~ 0.6826

print("  theta1 = log2/log5 = %.10f" % float(theta1))
print("  theta2 = log3/log5 = %.10f" % float(theta2))

# Jacobi-Perron: given (alpha, beta) in [0,1)^2, iterate:
#   a_n = floor(1/alpha_n), b_n = floor(beta_n/alpha_n)
#   (alpha_{n+1}, beta_{n+1}) = (frac(beta_n/alpha_n), frac(1/alpha_n))
# The convergents are 3x3 matrix products.

def jacobi_perron(alpha, beta, steps):
    """Run JP algorithm, return partial quotients and convergent matrices."""
    a_val = RR300(alpha)
    b_val = RR300(beta)
    pqs = []  # (a_n, b_n)
    # Convergent matrices: product of [[0,0,1],[1,0,b_n],[0,1,a_n]]
    M = matrix(RR300, [[1,0,0],[0,1,0],[0,0,1]])
    convergents = []

    for step in range(steps):
        if abs(a_val) < 1e-80:
            break
        an = int(RR300(1)/a_val)
        bn = int(b_val/a_val)
        pqs.append((an, bn))

        # The JP matrix for this step
        Mn = matrix(RR300, [[0, 0, 1], [1, 0, bn], [0, 1, an]])
        M = M * Mn

        # Extract convergent: (p2/q, p1/q) where M = [[p2_old,...],[p1_old,...],[q_old,...]]
        # Actually the convergent numerators and denominators are the columns of M
        convergents.append({
            'step': step,
            'an': int(an), 'bn': int(bn),
            'q': int(M[2][step % 3 if step < 3 else 2]),  # approximate
        })

        # Iterate
        new_a = b_val/a_val - RR300(bn)
        new_b = RR300(1)/a_val - RR300(an)
        a_val = new_a
        b_val = new_b

        if abs(a_val) < 1e-80 or abs(b_val) < 1e-80:
            break

    return pqs, M, convergents

pqs, M_final, convergents = jacobi_perron(theta1, theta2, 20)

print("\n  JP partial quotients (a_n, b_n):")
for i, (a, b) in enumerate(pqs):
    print("    step %2d: a = %4d, b = %4d" % (i, a, b))

# =====================================================================
# B. The SIMPLER approach: best simultaneous approximations
# =====================================================================
print("\n--- B. Best simultaneous rational approximations ---")
print("  (the practical block boundaries for |S|=3)")

# Instead of JP (which is notoriously unstable), find the best
# simultaneous approximation vectors: integer vectors (a,b,c) with
# small |a*log2 + b*log3 + c*log5| ordered by height.
# These are the COMMA VECTORS THEMSELVES, ordered by how close to zero
# their lag is. The best approximation vectors ARE the jump vectors
# from receipt 138.

# Enumerate small commas ordered by |lag|
def best_approx_vectors(H_max):
    vecs = []
    for a in range(-int(H_max/LOG2)-1, int(H_max/LOG2)+2):
        for b in range(-int(H_max/LOG3)-1, int(H_max/LOG3)+2):
            for c in range(-int(H_max/LOG5)-1, int(H_max/LOG5)+2):
                if a == 0 and b == 0 and c == 0:
                    continue
                ht = abs(a)*LOG2 + abs(b)*LOG3 + abs(c)*LOG5
                if ht > H_max:
                    continue
                lag = a*LOG2 + b*LOG3 + c*LOG5
                if abs(lag) < U:
                    vecs.append((abs(lag), ht, a, b, c, lag))
    vecs.sort()  # sorted by |lag| — the closest to zero first
    return vecs

bav = best_approx_vectors(40)
print("\n  Best approximation vectors (smallest |lag| first):")
print("  %5s | %8s | %12s | %12s" % ('|lag|', 'height', '(a,b,c)', 'lag'))
print("  %5s-+-%8s-+-%12s-+-%12s" % ('-'*5, '-'*8, '-'*12, '-'*12))
for i in range(min(25, len(bav))):
    alag, ht, a, b, c, lag = bav[i]
    print("  %.6f | %8.4f | (%3d,%3d,%3d) | %+.8f" % (alag, ht, a, b, c, lag))

# =====================================================================
# C. Block decomposition by best-approximation shells
# =====================================================================
print("\n--- C. Block decomposition by approximation quality ---")

# The idea: each best-approximation vector v_i defines a "shell" of
# commas that are DOMINATED by v_i (their lag is best explained by v_i).
# The signed sum per shell should be bounded if the JP/Ostrowski
# mechanism works in 2D.

# First, enumerate all commas at H=40
def commas_s3(H):
    out = []
    for a in range(-int(H/LOG2)-1, int(H/LOG2)+2):
        ha = abs(a)*LOG2
        if ha > H:
            continue
        for b in range(-int((H-ha)/LOG3)-1, int((H-ha)/LOG3)+2):
            hab = ha + abs(b)*LOG3
            if hab > H:
                continue
            for c in range(-int((H-hab)/LOG5)-1, int((H-hab)/LOG5)+2):
                ht = hab + abs(c)*LOG5
                if ht > H or ht == 0:
                    continue
                Lv = a*LOG2 + b*LOG3 + c*LOG5
                if 0 < abs(Lv) <= U:
                    sign = 1 if ((a+b+c) % 2 == 0) else -1
                    out.append((ht, sign, a, b, c, Lv))
    return out

H_max = 40
cs = commas_s3(H_max)
cs.sort()
N = len(cs)
print("  %d commas at H <= %d" % (N, H_max))

# Assign each comma to its nearest best-approximation vector
# (the vector v_j that minimizes |comma - n*v_j| in some sense)
# SIMPLER: group by which best-approximation vector is the nearest
# lattice multiple. For each comma (a,b,c), the nearest multiple of
# v_j = (a_j, b_j, c_j) is n = round(lag_comma / lag_vj).

# Take the first 10 best-approximation vectors as block generators
generators = []
for i in range(min(15, len(bav))):
    alag, ht, a, b, c, lag = bav[i]
    if abs(lag) > 1e-10:  # skip exact zeros if any
        generators.append((a, b, c, lag))

# For each comma, find which generator it's nearest to (modulo multiples)
# Actually, this is overcomplicating it. The right decomposition for
# the proof is by HEIGHT SHELLS, not by approximation quality.

# =====================================================================
# D. The HEIGHT-SHELL decomposition (the direct approach)
# =====================================================================
print("\n--- D. Height-shell decomposition ---")

# Divide the height range [0, H_max] into shells and measure the
# per-shell signed sum. If max|D_shell| stays bounded as the shells
# grow, the total D = sum of bounded terms = bounded * #shells.

# Shell boundaries from the best-approximation heights
# (the heights where new best-approximation vectors appear)
shell_heights = sorted(set(ht for _, ht, _, _, _, _ in bav[:20]))

# Accumulate D per shell
shells = []
D_global = 0
maxD_global = 0
ci = 0  # comma index

for si in range(len(shell_heights) - 1):
    h_lo = shell_heights[si]
    h_hi = shell_heights[si + 1]
    D_shell = 0
    n_shell = 0
    while ci < N and cs[ci][0] <= h_hi:
        ht, sign, a, b, c, Lv = cs[ci]
        if ht > h_lo:
            D_shell += sign
            n_shell += 1
        D_global += sign
        if abs(D_global) > maxD_global:
            maxD_global = abs(D_global)
        ci += 1

    if n_shell > 0:
        shells.append({
            'h_lo': h_lo, 'h_hi': h_hi,
            'n': n_shell, 'D_shell': D_shell,
            'D_global_after': D_global,
            'maxD_so_far': maxD_global,
        })

print("  Shell-by-shell accumulation:")
print("  %8s %8s | %5s | %7s | %8s | %8s" %
      ('h_lo', 'h_hi', 'n', 'D_shell', 'D_total', 'max|D|'))
print("  %8s-%8s-+-%5s-+-%7s-+-%8s-+-%8s" %
      ('-'*8, '-'*8, '-'*5, '-'*7, '-'*8, '-'*8))

max_shell_D = 0
for s in shells:
    if abs(s['D_shell']) > max_shell_D:
        max_shell_D = abs(s['D_shell'])
    print("  %8.3f %8.3f | %5d | %+7d | %+8d | %8d" %
          (s['h_lo'], s['h_hi'], s['n'], s['D_shell'],
           s['D_global_after'], s['maxD_so_far']))

print("\n  max per-shell |D_shell| = %d" % max_shell_D)
print("  number of shells = %d" % len(shells))
print("  global max|D| = %d" % maxD_global)

# =====================================================================
# E. The UNIFORM height-bin decomposition (fixed-width bins)
# =====================================================================
print("\n--- E. Uniform height bins (width 2.0) ---")

bin_width = 2.0
n_bins = int(H_max / bin_width) + 1
bin_D = [0] * n_bins
bin_N = [0] * n_bins

for ht, sign, a, b, c, Lv in cs:
    bi = min(int(ht / bin_width), n_bins - 1)
    bin_D[bi] += sign
    bin_N[bi] += 1

max_bin_D = max(abs(d) for d in bin_D)
nonzero_bins = sum(1 for d in bin_D if bin_N[bin_D.index(d)] > 0)  # wrong index

# Recompute properly
max_bin_absD = 0
active_bins = 0
print("  %5s | %5s | %7s" % ('bin', 'n', 'D_bin'))
print("  %5s-+-%5s-+-%7s" % ('-'*5, '-'*5, '-'*7))
for bi in range(n_bins):
    if bin_N[bi] > 0:
        active_bins += 1
        if abs(bin_D[bi]) > max_bin_absD:
            max_bin_absD = abs(bin_D[bi])
        if bin_N[bi] >= 5:  # only print bins with enough commas
            print("  [%4.1f] | %5d | %+7d" % (bi*bin_width, bin_N[bi], bin_D[bi]))

print("\n  max |D_bin| = %d over %d active bins" % (max_bin_absD, active_bins))
print("  global max|D| = %d" % maxD_global)
print("  ratio max|D| / max|D_bin| = %.2f" % (float(maxD_global) / float(max_bin_absD)) if max_bin_absD > 0 else "")

# =====================================================================
# F. The KEY TEST: per-bin D at multiple H values
# =====================================================================
print("\n--- F. Per-bin max|D| trajectory across H ---")

for H_test in [15, 20, 25, 30, 35, 40]:
    cs_test = [x for x in cs if x[0] <= H_test]
    N_test = len(cs_test)
    if N_test < 10:
        continue

    bw = 2.0
    nb = int(H_test / bw) + 1
    bd = [0] * nb
    for ht, sign, a, b, c, Lv in cs_test:
        bi = min(int(ht / bw), nb - 1)
        bd[bi] += sign

    max_bd = max(abs(d) for d in bd)
    ab = sum(1 for d in bd if d != 0)

    D_test = sum(sign for _, sign, _, _, _, _ in cs_test)
    maxD_test = 0
    D_run = 0
    for _, sign, _, _, _, _ in cs_test:
        D_run += sign
        if abs(D_run) > maxD_test:
            maxD_test = abs(D_run)

    print("  H=%2d: N=%4d, bins=%2d, max|D_bin|=%3d, max|D|=%3d, max|D|/bins=%.2f" %
          (H_test, N_test, ab, max_bd, maxD_test, float(maxD_test)/float(ab) if ab > 0 else 0))

# =====================================================================
# G. SUMMARY TABLE
# =====================================================================
print("\n" + "=" * 72)
print("SUMMARY — the proof attempt's data")
print("=" * 72)

print("""
  The signed sum D(H) at |S|=3, S={2,3,5}:

  H  |    N | max|D| | #bins(w=2) | max|D|/#bins | max|D_bin|
  ---+------+--------+------------+--------------+-----------""")

for H_test in [15, 20, 25, 30, 35, 40]:
    cs_test = [x for x in cs if x[0] <= H_test]
    N_test = len(cs_test)
    if N_test < 10:
        continue
    bw = 2.0
    nb = int(H_test / bw) + 1
    bd = [0] * nb
    for ht, sign, a, b, c, Lv in cs_test:
        bi = min(int(ht / bw), nb - 1)
        bd[bi] += sign
    max_bd = max(abs(d) for d in bd)
    ab = sum(1 for i in range(nb) if bd[i] != 0)
    D_run = 0
    maxD_test = 0
    for _, sign, _, _, _, _ in cs_test:
        D_run += sign
        if abs(D_run) > maxD_test:
            maxD_test = abs(D_run)
    print("  %2d | %4d | %6d | %10d | %12.2f | %9d" %
          (H_test, N_test, maxD_test, ab, float(maxD_test)/float(ab) if ab > 0 else 0, max_bd))

print("""
  Read the table. Does max|D|/#bins stay bounded?
  If yes: |D(H)| <= C * #bins ~ C * H/bin_width ~ C * log^2(H)?
  The bins are a proxy — the real blocks are the JP/best-approx shells.
""")

# Save
results = {
    'H_max': int(H_max), 'N': int(N),
    'global_maxD': int(maxD_global),
    'jp_pqs': pqs[:15],
    'n_best_approx': len(bav),
}
with open('_out/150_s3_proof_attempt.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("[JSON -> _out/150_s3_proof_attempt.json]")
