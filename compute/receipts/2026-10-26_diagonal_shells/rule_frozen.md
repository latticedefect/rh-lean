# Zero rule, frozen 2026-10-26 13:30:06 after reading only 167, 1013, 5003 (phaseA.log, mech_5003.log), before any other level is analysed.
On the square j, m in V = {values <= 100 of primitive disc -108 forms}:
  c_jm = 0  <=>  (2 | j and 2 | m)  or  (9 | j and 9 | m)  or  j = 27  or  m in {16, 49, 64, 81}.
Diagonal consequence: c_jj != 0 exactly for j in {1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97} (j coprime to 6, j != 49).
Mechanism to be checked at every level: every zero has all nine pair sums P_ab nonzero or absent and Q_0 = Q_1 = Q_2 (Q_k = sum of P_ab over b - a = k mod 3),
i.e. the zero comes only from 1 + zeta3 + zeta3^2 = 0 (class-blind shells).
Hecke reading of the m = 49 column, to test beyond 100 at 5003 (j <= 28): column m = l^2 (l = 1 mod 3 prime) vanishes iff 2 is not a cube mod l:
  predicted zero columns m = 169 (l = 13), 361 (l = 19); predicted nonzero column m = 961 (l = 31, 2 = 4^3 mod 31).
