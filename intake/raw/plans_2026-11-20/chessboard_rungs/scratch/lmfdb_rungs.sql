-- Quick test (not a receipt), 2026-11-20, run through the LMFDB read-only SQL mirror.
-- For every prime level 2 < q <= 10000 with cusp forms: the trace of T_2 and of T_4 on S_2(Gamma_0(q)) (LMFDB column
-- mf_newspaces.traces, the traces of a_n on the newspace) against the record's coin formulas
--   tr B_2(q)   = (1/2)(1 - chi_{-8}(q)) + (1 - chi_{-7}(q)) + (1/2)(1 - chi_{-4}(q))          (HeckeTwoTrace.traceTwo_q)
--   12 tr B_2^2 = (q-1) + 9(1 - chi_{-4}) + 24(1 - chi_{-15}) + 16(1 - chi_{-3}) + 12(1 - chi_{-7}) + 24 n   (traceSq_q)
-- with n = dim S_2 + 1 the dimension of the Brandt module, tr B_2 = 3 + tr a_2, tr B_2^2 = 9 + tr a_4 + 2 dim S_2.
-- Also: the ranges of the traces of a_2, a_4, a_8, a_16, a_32 (the rungs of degree 3, 6, 12, 24, 48), their sums over
-- the levels, and their largest ratio to the Ramanujan bound dim * (k+1) * 2^(k/2).
WITH s AS (
  SELECT level AS q, dim, traces[2]::numeric AS t2, traces[4]::numeric AS t4, traces[8]::numeric AS t8, traces[16]::numeric AS t16, traces[32]::numeric AS t32,
    CASE level % 4 WHEN 1 THEN 1 WHEN 3 THEN -1 ELSE 0 END AS c4,
    CASE WHEN level % 8 IN (1,3) THEN 1 WHEN level % 8 IN (5,7) THEN -1 ELSE 0 END AS c8,
    CASE WHEN level % 7 IN (1,2,4) THEN 1 WHEN level % 7 IN (3,5,6) THEN -1 ELSE 0 END AS c7,
    CASE level % 3 WHEN 1 THEN 1 WHEN 2 THEN -1 ELSE 0 END AS c3,
    CASE WHEN level % 5 IN (1,4) THEN 1 WHEN level % 5 IN (2,3) THEN -1 ELSE 0 END AS c5
  FROM mf_newspaces WHERE weight = 2 AND char_orbit_index = 1 AND level_is_prime AND level > 2 AND level <= 10000 AND dim > 0)
SELECT count(*) AS levels, min(q) AS qmin, max(q) AS qmax,
  sum(CASE WHEN 2*t2 = -2 - c8 - 2*c7 - c4 THEN 0 ELSE 1 END) AS rung1_mismatch,
  sum(CASE WHEN 12*(9 + t4 + 2*dim) = (q-1) + 9*(1-c4) + 24*(1-c3*c5) + 16*(1-c3) + 12*(1-c7) + 24*(dim+1) THEN 0 ELSE 1 END) AS rung2_mismatch,
  max(abs(t2)/(dim*2*sqrt(2.0))) AS r1, max(abs(t4)/(dim*3*2.0)) AS r2, max(abs(t8)/(dim*4*sqrt(8.0))) AS r3,
  max(abs(t16)/(dim*5*4.0)) AS r4, max(abs(t32)/(dim*6*sqrt(32.0))) AS r5,
  sum(t2) AS s1, sum(t4 - dim) AS s2c, sum(t8) AS s3, sum(t16 - dim) AS s4c, sum(t32) AS s5,
  min(t2) AS t2min, max(t2) AS t2max, min(t8) AS t8min, max(t8) AS t8max, min(t32) AS t32min, max(t32) AS t32max,
  min(t4-dim) AS t4cmin, max(t4-dim) AS t4cmax, min(t16-dim) AS t16cmin, max(t16-dim) AS t16cmax
FROM s
