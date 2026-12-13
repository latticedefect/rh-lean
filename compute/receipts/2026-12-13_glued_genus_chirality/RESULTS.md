# glued_genus_chirality — results (2026-12-13)

VERDICT: positive

| quantity | value |
|---|---|
| unit icosians fixed by sigma (of 120) | 24 |
| sigma(U) closed under multiplication, norm 1 | True |
| sigma(J) = J as Z-lattices | False |
| E8 forms (alpha, beta) on J | [('1', '0'), ('1', '1'), ('2', '-1')] |
| E8 forms (alpha, beta) on sigma(J) | [('1', '0'), ('1', '1'), ('2', '-1')] |
| J with form (1,0), glued by h (left) | ['Leech (196560 vectors of norm 4)', 'Leech (196560 vectors of norm 4)', 'Leech (196560 vectors of norm 4)'] |
| sigma(J) glued by sigma(h) (left), by form | {"('1', '0')": ['Leech (196560 vectors of norm 4)', 'Leech (196560 vectors of norm 4)', 'Leech (196560 vectors of norm 4)']} |
| golden theta D(1) | 360 |
| FFT max distance from an integer (4 theta runs) | [0.01256627543705857, 0.03328663003293052, 0.012576028924002619, 0.03328663003293052] |
| normalized a at p11, p11', p19, p19' | {'p11': '252', "p11'": '252', 'p19': '-220', "p19'": '-220'} |
| D_sigma(I) = D(sigma(I)) at every ideal within the trace bound | True |

| check | holds |
|---|---|
| (a) sigma does not preserve the 120 unit icosians | True |
| (a) sigma(J) != J as Z-lattices | True |
| (b) sigma(J) is E8 for some form of the family | True |
| (c) sigma(h) glues three sigma(J) to Leech (every h, some E8 form of sigma(J)) | True |
| (d) a(p11) = a(p11') = 252 | True |
| (d) a(p19) = a(p19') = -220 | True |
| (d) D_sigma(I) = D(sigma(I)) | True |
