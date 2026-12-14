# e8_anisotropy — results (2026-12-14)

VERDICT: positive

| quantity | value |
|---|---|
| E8 shell 1: #S, sum y_1^8 (doubled), sum x_1^8, round, D | [240, 7296, '57/2', '30', '-3/2'] |
| E8 shell 2: #S, sum y_1^8 (doubled), sum x_1^8, round, D | [2160, 1115136, '4356', '4320', '36'] |
| E8 shell 3: #S, sum y_1^8 (doubled), sum x_1^8, round, D | [6720, 17321472, '67662', '68040', '-378'] |
| E8 shell 4: #S, sum y_1^8 (doubled), sum x_1^8, round, D | [17520, 144089088, '562848', '560640', '2208'] |
| E8 D(n)/tau(n), n = 1..10 | ['-3/2', '-3/2', '-3/2', '-3/2', '-3/2', '-3/2', '-3/2', '-3/2', '-3/2', '-3/2'] |
| rank 16 shell 1: #S, sum x_1^4 (E8+E8, D16+), D (E8+E8, D16+) | [480, '36', '60', '16', '40'] |
| rank 16 shell 2: #S, sum x_1^4 (E8+E8, D16+), D (E8+E8, D16+) | [61920, '9936', '9360', '-384', '-960'] |
| rank 16 shell 3: #S, sum x_1^4 (E8+E8, D16+), D (E8+E8, D16+) | [1050240, '397872', '403920', '4032', '10080'] |
| rank 16 shell 4: #S, sum x_1^4 (E8+E8, D16+), D (E8+E8, D16+) | [7926240, '5260608', '5225280', '-23552', '-58880'] |
| rank 16 shell 5: #S, sum x_1^4 (E8+E8, D16+), D (E8+E8, D16+) | [37500480, '39140280', '39256200', '77280', '193200'] |
| rank 16 shell 6: #S, sum x_1^4 (E8+E8, D16+), D (E8+E8, D16+) | [135480960, '203124672', '202979520', '-96768', '-241920'] |
| rank 16 shell 7: #S, sum x_1^4 (E8+E8, D16+), D (E8+E8, D16+) | [395301120, '806805216', '806403360', '-267904', '-669760'] |

| check | holds |
|---|---|
| (b) #S_n = 240 sigma_3(n), n = 1..4 | True |
| (b) Lean numbers (#S_n, sum y_1^8) for n = 1, 2, 3 | True |
| (a) D(n) = -(3/2) tau(n), n = 1..10 | True |
| counted and enumerated E8 shells agree (#S_n, sum x_1^8), n = 1..4 | True |
| (c) #S_n = 480 sigma_7(n) for both, n = 1..7 | True |
| (c) D = 16 tau(n) (E8+E8) and 40 tau(n) (D16+), n = 1..7 | True |
