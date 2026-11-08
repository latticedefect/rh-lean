# magic_transport_untapered — results

VERDICT: negative

overlap >= 0.1 at a level: the taper confound, no selection rule (S refuted).

| gate | pass |
|---|---|
| G2 | True |
| G3 | True |
| G4 | True |
| G1 control x=5 | True |
| G1 control x=13 | True |

| x | transport | W | overlap with v | overlap with m0 | capture | max single mode |
|---|---|---|---|---|---|---|
| 5 | control | 0.639084 | 7.37288e-05 | 0.36 | 0.2223 | 0.6091 |
| 5 | untapered | 0.00756669 | 0.995013 | 0.7095 | 0.9992 | 0.9091 |
| 13 | control | 0.185332 | 0.00268141 | 0.5563 | 0.9475 | 0.6409 |
| 13 | untapered | 0.00305799 | 0.987695 | 0.5268 | 0.9968 | 0.7595 |

G2 (continuation vs Laplace route, u > 2): max diff 2.3e-29; G3 g(1e-4) = 0.9997300422; G4 g(4) = -1.5e-126, g(6) = -8e-128, g(2 - 1e-6) = 8.3333544e-09, g(2 + 1e-6) = -8.3333123e-09.
