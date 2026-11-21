# Quick test, part B (Tom 2026-11-21, "Yes, up the tower"): the joint fit at the primes of F = Q(sqrt 5) that split
# completely in layer n of the tower (rational l = +-1 mod 5^{n+1}); there the base-changed angle is the angle over F and the
# norm is l, so the target is cos(gamma log l). LMFDB indices of these primes (hmf_fields 2.2.5.1, 0-based):
#   layer 1 (l = 101, 149, 151, 199): 24 25 32 33 34 35 43 44;  layer 2 (251, 499, 751, 1249): 53 54 94 95 131 132 199 200;
#   layer 3 (1249, 4999, 7499): 199 200 662 663 950 951.
# Forms: hmf_forms over 2.2.5.1, weight [2, 2], dimension 1, level norm prime to every l used. D_k as in part A with f = 1.
import math
S = {1: [(24, 101), (25, 101), (32, 149), (33, 149), (34, 151), (35, 151), (43, 199), (44, 199)],
     2: [(53, 251), (54, 251), (94, 499), (95, 499), (131, 751), (132, 751), (199, 1249), (200, 1249)],
     3: [(199, 1249), (200, 1249), (662, 4999), (663, 4999), (950, 7499), (951, 7499)]}
targets = [('zero1', 14.134725141734693), ('zero2', 21.022039638771555), ('zero3', 25.010857580145688),
           ('ctrl15', 15.0), ('ctrl20', 20.0)]
rows = []
for name, g in targets:
    for n, ps in S.items():
        for j, (idx, l) in enumerate(ps):
            rows.append(f"('{name}',{n},{j},{idx},{l},{math.cos(g * math.log(l))!r})")
bad = sorted({l for ps in S.values() for _, l in ps})
sql = f"""WITH forms AS (SELECT f.label, f.level_norm, f.is_base_change AS bc, h.hecke_eigenvalues AS ev FROM hmf_forms f JOIN hmf_hecke h ON h.label = f.label
 WHERE f.field_label = '2.2.5.1' AND f.weight = '[2, 2]' AND f.dimension = 1 AND {' AND '.join(f'f.level_norm % {l} <> 0' for l in bad)}),
T(tgt, layer, j, idx, nrm, c) AS (VALUES {','.join(rows)}),
d AS (SELECT fo.label, fo.level_norm, fo.bc, T.tgt, T.layer, T.j,
  abs(least(1.0, greatest(-1.0, (fo.ev->>T.idx)::float / (2 * sqrt(T.nrm)))) - T.c) AS dev
  FROM forms fo JOIN T ON T.j < 8),
dk AS (SELECT label, level_norm, bc, tgt, layer, j + 1 AS k,
  max(dev) OVER (PARTITION BY label, tgt, layer ORDER BY j ROWS UNBOUNDED PRECEDING) AS dk FROM d)
SELECT tgt, layer, k, count(*) AS nforms, min(level_norm) FILTER (WHERE dk < 0.2) AS lvl_02,
  count(*) FILTER (WHERE dk < 0.2) AS nfit, count(*) FILTER (WHERE dk < 0.2 AND bc = 'yes') AS nfit_bc,
  count(*) FILTER (WHERE bc = 'yes') AS nbc
FROM dk WHERE k <= 6 GROUP BY tgt, layer, k ORDER BY tgt, layer, k"""
print(sql)  # part B2: how many fits are base changes from Q
