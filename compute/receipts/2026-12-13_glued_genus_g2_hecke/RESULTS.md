# glued_genus_g2_hecke — results (2026-12-13)

VERDICT: positive

| quantity | value |
|---|---|
| coroot (1, 0, -1): <2rho,lam>, |W lam|, degree | (10, 6, 'q^10 + q^9 + q^8 + q^7 + q^6 + q^5') |
| coroot (2/3, -1/3, -1/3): <2rho,lam>, |W lam|, degree | (6, 6, 'q^6 + q^5 + q^4 + q^3 + q^2 + q') |
| dim V (orbit of the small coroot and 0) | 7 |
| <lam, rho> (small coroot) | 3 |
| q^<lam,rho> chi_V(trivial) | q^6 + q^5 + q^4 + q^3 + q^2 + q + 1 |
| q^<lam,rho> chi_V(trivial) - degree | 1 |
| Gross mass |zeta(-1) zeta(-5)| / 4 | 1/12096 |
| |G2(F_2)| | 12096 |
| g2Degree p (OctGenus.lean formula) | {2: 126, 3: 1092, 5: 19530, 7: 137256, 11: 1948716, 13: 5229042} |
| degree at p (Macdonald) | {2: 126, 3: 1092, 5: 19530, 7: 137256, 11: 1948716, 13: 5229042} |

| check | holds |
|---|---|
| (a) small coroot: <2rho,lam> = 6, orbit 6, degree q + ... + q^6 | True |
| (a) other coroot: <2rho,lam> = 10, degree q^5 + ... + q^10 | True |
| (b) q^3 chi_7 = 1 + q + ... + q^6 = degree + 1 | True |
| (c) mass = 1/12096 = 1/|G2(F_2)| | True |
| (d) g2Degree agrees with Macdonald's degree | True |
