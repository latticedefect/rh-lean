# breathing_ladder_2 — results (2026-11-12)

VERDICT: mixed (Part A: negative; Part B: positive)

Controls: C1_rung2_x3 2.5e-05, C1_rung2_x4 2.8e-05, C1_rung2_x5 3.1e-06, C1_rung2_x6 2.0e-04, C1_rung1_x3 1.6e-04, C2_lam_rel 3.2e-03, C2_zero_abs 4.9e-03, C3_archchi 1.7e-69, C4_L_zero 0.0e+00, C5_repro 0.0e+00 (PASS); C6 True, C7 True

**Part A.** H1 (≥ 2 avoided crossings with a handoff on rung 2): False (1). H2 (ζ's zeros below 26 tracked on rung 2): True (tracked ζ zeros: [14.1347, 21.022, 25.0109, 30.4249, 32.9351, 37.5862]). H3 (|S(13,14)| ≥ 2|S(12,13)|): False (S(12,13) = -1.9365, S(13,14) = -1.6099). R1: False. R2: False. R3: True.

**Part B.** H4 (D_PL < D_ST at every p, D_ST(2) > D_ST(13)): True. R4 (D_PL(2) ≥ D_ST(2)): False.

| p | angles | D_ST (Sato–Tate) | D_PL (Plancherel) |
|---|---|---|---|
| 2 | 1166 | 0.0958 | 0.0073 |
| 3 | 1166 | 0.0693 | 0.0108 |
| 5 | 1166 | 0.0424 | 0.0118 |
| 7 | 1166 | 0.0344 | 0.0108 |
| 11 | 1166 | 0.0265 | 0.0110 |
| 13 | 1166 | 0.0221 | 0.0096 |

## Rung 2 (ℚ(i))

721 levels 2.0 … 20.0; swaps 2; minimum consecutive self-overlap 0.0097; avoided crossings 14, with a handoff 1.

Slope of log λ₁ on unit intervals: [2-3] -0.493, [3-4] -0.041, [4-5] -0.197, [5-6] -1.217, [6-7] -1.376, [7-8] -1.464, [8-9] -1.407, [9-10] -1.132, [10-11] -1.010, [11-12] -1.311, [12-13] -1.936, [13-14] -1.610, [14-15] -1.358, [15-16] -1.072, [16-17] -1.348, [17-18] -1.199, [18-19] -1.049, [19-20] -0.930

Tracks (rank, family, zero: x_start → x_end, levels, max distance):

- rank 3, zeta 32.9351: 2.3500 → 2.5500 (9 levels, max 0.0349)
- rank 4, zeta 32.9351: 2.5500 → 2.8000 (11 levels, max 0.0359)
- rank 4, zeta 25.0109: 5.3750 → 6.1500 (32 levels, max 0.0486)
- rank 3, zeta 25.0109: 6.1750 → 8.5000 (94 levels, max 0.0499)
- rank 3, L 29.6564: 6.9000 → 7.4750 (24 levels, max 0.0490)
- rank 1, L 6.0209: 7.1250 → 20.0000 (516 levels, max 0.0488)
- rank 2, zeta 25.0109: 7.3500 → 7.6000 (11 levels, max 0.0489)
- rank 2, L 21.4506: 7.8250 → 8.1250 (13 levels, max 0.0475)
- rank 2, zeta 14.1347: 7.9500 → 8.2000 (11 levels, max 0.0495)
- rank 4, zeta 14.1347: 8.1750 → 8.7250 (23 levels, max 0.0425)
- rank 4, zeta 25.0109: 8.1750 → 12.4500 (172 levels, max 0.0493)
- rank 4, L 29.6564: 8.3500 → 9.7250 (56 levels, max 0.0494)
- rank 1, L 10.2438: 8.5750 → 20.0000 (458 levels, max 0.0499)
- rank 1, L 21.4506: 8.5750 → 8.8000 (10 levels, max 0.0471)
- rank 3, L 29.6564: 8.7500 → 9.4500 (29 levels, max 0.0495)
- rank 3, zeta 32.9351: 8.9000 → 9.3000 (17 levels, max 0.0489)
- rank 4, zeta 32.9351: 8.9000 → 9.3750 (20 levels, max 0.0496)
- rank 3, zeta 37.5862: 9.6750 → 10.4500 (32 levels, max 0.0496)
- rank 2, zeta 25.0109: 9.7250 → 9.9250 (9 levels, max 0.0447)
- rank 2, L 21.4506: 10.8500 → 11.2000 (15 levels, max 0.0495)
- rank 3, L 32.5922: 10.8500 → 11.0750 (10 levels, max 0.0483)
- rank 4, zeta 32.9351: 10.9000 → 12.2000 (53 levels, max 0.0494)
- rank 4, L 29.6564: 11.0250 → 12.7500 (70 levels, max 0.0498)
- rank 2, L 18.292: 11.2250 → 11.4500 (10 levels, max 0.0477)
- rank 1, L 21.4506: 11.8250 → 12.1750 (15 levels, max 0.0478)
- rank 3, L 21.4506: 11.8500 → 12.5000 (27 levels, max 0.0496)
- rank 4, zeta 37.5862: 12.0500 → 12.3500 (13 levels, max 0.0489)
- rank 1, L 25.7288: 12.2000 → 12.4000 (9 levels, max 0.0497)
- rank 2, L 6.0209: 12.3250 → 20.0000 (308 levels, max 0.0491)
- rank 3, zeta 25.0109: 12.3500 → 12.7500 (17 levels, max 0.0491)
- rank 2, zeta 21.022: 12.4500 → 12.7750 (14 levels, max 0.0464)
- rank 3, L 29.6564: 12.5500 → 12.8000 (11 levels, max 0.0488)
- rank 1, L 12.9881: 12.6750 → 20.0000 (294 levels, max 0.0499)
- rank 1, zeta 30.4249: 12.8750 → 13.1750 (13 levels, max 0.0496)
- rank 3, L 21.4506: 13.4250 → 14.0750 (27 levels, max 0.0491)
- rank 1, zeta 32.9351: 13.5000 → 13.9000 (17 levels, max 0.0484)
- rank 1, zeta 14.1347: 13.5250 → 20.0000 (260 levels, max 0.0500)
- rank 1, L 16.3426: 13.7250 → 20.0000 (252 levels, max 0.0488)
- rank 2, L 10.2438: 13.7500 → 20.0000 (251 levels, max 0.0494)
- rank 1, L 18.292: 13.9500 → 20.0000 (243 levels, max 0.0496)
- rank 1, L 28.3596: 14.0000 → 14.3500 (15 levels, max 0.0497)
- rank 1, L 23.2784: 14.4000 → 15.9000 (61 levels, max 0.0497)
- rank 2, L 21.4506: 14.4000 → 14.7500 (15 levels, max 0.0473)
- rank 2, L 25.7288: 14.4250 → 14.6500 (10 levels, max 0.0465)
- rank 4, L 38.5119: 14.5000 → 14.7750 (12 levels, max 0.0483)
- rank 3, L 10.2438: 14.6250 → 16.8500 (90 levels, max 0.0499)
- rank 2, zeta 30.4249: 15.0000 → 15.2750 (12 levels, max 0.0471)
- rank 3, zeta 30.4249: 15.0000 → 15.3250 (14 levels, max 0.0461)
- rank 4, L 21.4506: 15.2750 → 16.3500 (44 levels, max 0.0496)
- rank 2, zeta 32.9351: 15.4750 → 15.9500 (20 levels, max 0.0497)
- rank 4, L 23.2784: 15.4750 → 16.1500 (28 levels, max 0.0445)
- rank 3, zeta 32.9351: 15.8000 → 16.1750 (16 levels, max 0.0473)
- rank 4, L 36.1429: 15.9000 → 16.1500 (11 levels, max 0.0459)
- rank 2, L 28.3596: 16.3000 → 16.8000 (21 levels, max 0.0497)
- rank 3, L 23.2784: 16.5250 → 17.0500 (22 levels, max 0.0484)
- rank 2, L 12.9881: 16.6250 → 20.0000 (136 levels, max 0.0489)
- rank 1, zeta 32.9351: 16.7250 → 17.2000 (20 levels, max 0.0495)
- rank 2, L 32.5922: 16.7750 → 17.0750 (13 levels, max 0.0492)
- rank 1, L 25.7288: 17.4250 → 17.6250 (9 levels, max 0.0442)
- rank 2, L 16.3426: 17.4250 → 20.0000 (104 levels, max 0.0494)
- rank 2, L 18.292: 17.4500 → 20.0000 (103 levels, max 0.0494)
- rank 2, L 23.2784: 17.4750 → 19.1500 (68 levels, max 0.0496)
- rank 4, zeta 30.4249: 17.4750 → 17.8000 (14 levels, max 0.0453)
- rank 1, L 38.5119: 17.6500 → 17.8750 (10 levels, max 0.0443)
- rank 2, zeta 14.1347: 17.6500 → 20.0000 (95 levels, max 0.0499)
- rank 3, zeta 32.9351: 18.0250 → 18.6000 (24 levels, max 0.0494)
- rank 2, L 29.6564: 18.1750 → 18.3750 (9 levels, max 0.0485)
- rank 1, L 34.2: 18.3250 → 18.5250 (9 levels, max 0.0453)
- rank 4, L 10.2438: 18.5250 → 20.0000 (60 levels, max 0.0495)
- rank 1, L 32.5922: 18.6250 → 19.0250 (17 levels, max 0.0478)
- rank 4, zeta 32.9351: 18.6750 → 20.0000 (54 levels, max 0.0493)
- rank 1, L 28.3596: 18.8250 → 19.9000 (44 levels, max 0.0498)
- rank 3, L 10.2438: 18.9500 → 20.0000 (43 levels, max 0.0500)
- rank 3, L 38.5119: 19.0000 → 19.2250 (10 levels, max 0.0447)
- rank 1, L 36.1429: 19.0250 → 19.2250 (9 levels, max 0.0489)
- rank 2, zeta 32.9351: 19.2250 → 19.7750 (23 levels, max 0.0498)
- rank 2, zeta 30.4249: 19.3500 → 19.5750 (10 levels, max 0.0478)
- rank 3, L 28.3596: 19.7000 → 20.0000 (13 levels, max 0.0483)

Avoided crossings with a handoff:

- x = 2.5500, ranks [3, 4], gap 4.312e-03: [{'zero': 32.9351, 'family': 'zeta', 'from': 3, 'to': 4}]

Swaps:

- 2.5250 → 2.5500: (0, 1, 3, 2) (overlaps [0.9986, 0.9998, 0.755, 0.7454])
- 2.9250 → 2.9500: (0, 2, 1, 3) (overlaps [0.9996, 0.7099, 0.7053, 0.9987])

## Rung 1 (ζ)

201 levels 1.5 … 4.0; swaps 0; minimum consecutive self-overlap 0.9760; avoided crossings 7, with a handoff 0.

Slope of log λ₁ on unit intervals: [1-2] -1.360, [2-3] -6.394, [3-4] -9.228

Tracks (rank, family, zero: x_start → x_end, levels, max distance):

- rank 1, zeta 14.1347: 2.8375 → 4.0000 (94 levels, max 0.0456)
- rank 1, zeta 21.022: 3.1875 → 4.0000 (66 levels, max 0.0496)
- rank 1, zeta 25.0109: 3.4375 → 4.0000 (46 levels, max 0.0477)
- rank 2, zeta 14.1347: 3.4625 → 4.0000 (44 levels, max 0.0500)
- rank 2, zeta 21.022: 3.8500 → 4.0000 (13 levels, max 0.0464)
- rank 1, zeta 30.4249: 3.9000 → 4.0000 (9 levels, max 0.0470)

Avoided crossings with a handoff:


Swaps:


