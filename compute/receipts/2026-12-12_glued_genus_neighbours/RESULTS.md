# glued_genus_neighbours — results (2026-12-12)

VERDICT: positive

| quantity | value |
|---|---|
| |Aut E8| | 696729600 |
| theta E8 (norm 2, 4, 6) | [240, 2160, 6720] |
| |Aut E8+E8| | 970864271032320000 |
| theta E8+E8 (norm 2, 4, 6) | [480, 61920, 1050240] |
| |Aut D16+| | 685597979049984000 |
| theta D16+ (norm 2, 4, 6) | [480, 61920, 1050240] |
| 2-neighbours of E8 | 135 |
| 2-neighbours of E8 by class | {'E8': 135} |
| root counts among neighbours of E8 | [240] |
| 2-neighbours of E8+E8 | 32895 |
| 2-neighbours of E8+E8 by class | {'E8+E8': 14670, 'D16+': 18225} |
| root counts among neighbours of E8+E8 | [480] |
| 2-neighbours of D16+ | 32895 |
| 2-neighbours of D16+ by class | {'E8+E8': 12870, 'D16+': 20025} |
| root counts among neighbours of D16+ | [480] |
| n(E8+E8 -> D16+) * |Aut D16+| | 12495023168185958400000 |
| n(D16+ -> E8+E8) * |Aut E8+E8| | 12495023168185958400000 |
| T_2 rows (E8+E8, D16+), columns (E8+E8, D16+) | [[14670, 18225], [12870, 20025]] |
| T_2 eigenvalues | [1800, 32895] |

| check | holds |
|---|---|
| (b) |Aut E8| = 696729600 | True |
| (b) |Aut E8+E8| = 2*696729600^2 | True |
| (b) |Aut D16+| = 2^15*16! | True |
| (e) theta E8 = 240, 2160, 6720 | True |
| (e) theta E8+E8 = 480, 61920, 1050240 | True |
| (e) theta D16+ = 480, 61920, 1050240 | True |
| (a) E8 has 135 2-neighbours, all E8 | True |
| (a) every rank-16 class has 32895 2-neighbours, all classified | True |
| (c) n(i,j)|Aut j| = n(j,i)|Aut i| | True |
| (d) T_2 eigenvalues 1800 and 32895 | True |
