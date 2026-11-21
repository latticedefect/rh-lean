# Quick test (Tom 2026-11-21, "Yes, up the tower"): writes the LMFDB SQL for the joint Satake-angle fit up the icosian tower.
# Tower K_n = Q(zeta_{5^{n+1}})^+ over F = Q(sqrt 5), [K_n : F] = 5^n. A prime q of F above the rational prime l has residue
# degree f_n(q) in K_n/F = (order of l in (Z/5^{n+1})^x / {+-1}) / (residue degree of l in F); f_n = 1 at the ramified 5.
# A Hilbert newform over F base-changed to K_n has angle f_n * theta_q at the prime above q, of norm N(q)^{f_n}; zeta's angle
# at that norm is f_n * gamma * log N(q). Fit at layer n over the first k primes of F (as LMFDB orders them):
#   D_k = max_{i<k} | cos(f_n * arccos(a_i / (2 sqrt N_i))) - cos(f_n * gamma * log N_i) |.
# Forms: LMFDB hmf_forms over 2.2.5.1, weight [2, 2], dimension 1 (rational eigenvalues), level norm prime to the norms of
# the primes used (so none of them divides the level).
import math
P = [(0, 4, 2), (1, 5, 5), (2, 9, 3), (3, 11, 11), (4, 11, 11), (5, 19, 19), (6, 19, 19), (7, 29, 29)]  # (index, norm, l)
def order_pm(l, m):
    x, k = l % m, 1
    while x not in (1, m - 1): x, k = x * l % m, k + 1
    return k
def fdeg(l, n):
    if l == 5: return 1
    fF = 1 if l % 5 in (1, 4) else 2
    return order_pm(l, 5 ** (n + 1)) // fF
targets = [('zero1', 14.134725141734693), ('zero2', 21.022039638771555), ('zero3', 25.010857580145688),
           ('ctrl15', 15.0), ('ctrl20', 20.0)]
rows = []
for name, g in targets:
    for n in range(4):
        for i, N, l in P:
            f = fdeg(l, n)
            rows.append(f"('{name}',{n},{i},{f},{math.cos(f * g * math.log(N))!r})")
bad = sorted({l for _, _, l in P})
sql = f"""WITH forms AS (SELECT f.label, f.level_norm, h.hecke_eigenvalues AS ev FROM hmf_forms f JOIN hmf_hecke h ON h.label = f.label
 WHERE f.field_label = '2.2.5.1' AND f.weight = '[2, 2]' AND f.dimension = 1 AND {' AND '.join(f'f.level_norm % {l} <> 0' for l in bad)}),
P(i, nrm) AS (VALUES {','.join(f'({i},{N})' for i, N, l in P)}),
T(tgt, layer, i, fdeg, c) AS (VALUES {','.join(rows)}),
d AS (SELECT fo.label, fo.level_norm, T.tgt, T.layer, T.i,
  abs(cos(T.fdeg * acos(least(1.0, greatest(-1.0, (fo.ev->>T.i)::float / (2 * sqrt(P.nrm)))))) - T.c) AS dev
  FROM forms fo JOIN T ON T.i < 8 JOIN P ON P.i = T.i),
dk AS (SELECT label, level_norm, tgt, layer, i + 1 AS k,
  max(dev) OVER (PARTITION BY label, tgt, layer ORDER BY i ROWS UNBOUNDED PRECEDING) AS dk FROM d)
SELECT tgt, layer, k, count(*) AS nforms, min(level_norm) FILTER (WHERE dk < 0.2) AS lvl_02,
  min(level_norm) FILTER (WHERE dk < 0.1) AS lvl_01, round(min(dk)::numeric, 4) AS best,
  (array_agg(label ORDER BY dk))[1] AS best_form
FROM dk GROUP BY tgt, layer, k ORDER BY tgt, layer, k"""
print(sql)
