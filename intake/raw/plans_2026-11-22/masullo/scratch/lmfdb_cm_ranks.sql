-- Quick test (masullo, the multiplicity half of the multiple-zeros step): central orders of Hecke L-functions of Q(i) and
-- Q(sqrt -3), read as analytic ranks of elliptic curves over Q with CM by orders of those fields (L(E, s) = L(s - 1/2, psi)).
-- Run against the LMFDB mirror (MCP run_sql), 2026-11-24.
SELECT cm, analytic_rank, COUNT(*) AS n, MIN(conductor) AS min_conductor FROM ec_curvedata
  WHERE cm IN (-3, -12, -27, -4, -16) GROUP BY cm, analytic_rank ORDER BY cm, analytic_rank;
SELECT lmfdb_label, conductor, cm, rank, analytic_rank, ainvs FROM ec_curvedata
  WHERE cm IN (-3, -4) AND analytic_rank = 3 ORDER BY conductor;
