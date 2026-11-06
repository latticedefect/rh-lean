# horn_levinson post hoc: the even Maass form near r = 24.112 (NOT registered; written after the run)

## (1) The extra N-sector state near 24.12 (last box state below 24.3 at each n), fit r(n) = r_inf + a/n^2

- n=96: 24.246262
- n=128: 24.159770
- n=192: 24.132417
- n=256: 24.123515
- fit from n = 192, 256: r_inf = 24.11207, a = 750.1, a / r_inf^2 = 1.290 (horn_dissolve E2b: 1.2-1.6 near r = 24)
- fit from n = 128, 256: r_inf = 24.11143, a = 792.0, a / r_inf^2 = 1.362 (horn_dissolve E2b: 1.2-1.6 near r = 24)
- fit from n = 96, 256: r_inf = 24.10343, a = 1316.3, a / r_inf^2 = 2.266 (horn_dissolve E2b: 1.2-1.6 near r = 24)

## (2) Hejhal candidates in 23.9 < r < 24.3 in the horn_dissolve data files (r, residual, third column as stored)

- hej_Y0.6_M20_23.json even: [24.10921145006097, 1.54313714450427e-12, 1.965362986288217e-05]
- hej_Y0.7_M18_23.json even: [23.909745096806546, 3.8363780066852545e-11, 0.0002890668735180421]
- hej_Y0.7_M18_23.json even: [24.11235272980497, 5.593127592761106e-11, 0.0036595982370191803]
- hej_Y0.7_M18_23.json odd: [24.28266504079381, 5.14529829939563e-13, 0.0013227957746067085]
- hej_Y0.8_M16_23.json even: [24.11235272980497, 3.576527019509008e-11, 0.002404744694530213]
- hej_Y0.8_M16_23.json even: [24.184318128230583, 2.4627684059172328e-12, 0.004010984944491375]
- hej_Y0.8_M16_23.json odd: [24.12521304985618, 2.1884324173826928e-11, 0.003135587733509969]
- in maass_psl2z.json (the consensus list used by horn_dissolve): even [], odd []

## (3) horn_dissolve's PSL2(Z) side with the even form r = 24.11235 added

### as in horn_dissolve

- S_inf, c0 = 0.5: [2,30] mean -0.208; [6,24] mean -0.001; [6,30] mean -0.244; [24.2,30] mean -0.985
- S_inf, c0 = 0.25: [2,30] mean +0.042; [6,24] mean +0.249; [6,30] mean +0.006; [24.2,30] mean -0.735
- n=24: RMS D_n [6,24] 0.562, [6,30] 0.806; n=64: RMS D_n [6,24] 0.445, [6,30] 0.701; n=96: RMS D_n [6,24] 0.372, [6,30] 0.660; n=128: RMS D_n [6,24] 0.342, [6,30] 0.623; n=192: RMS D_n [6,24] 0.313, [6,30] 0.596; n=256: RMS D_n [6,24] 0.303, [6,30] 0.585

### with 24.11235 added

- S_inf, c0 = 0.5: [2,30] mean +0.002; [6,24] mean -0.001; [6,30] mean +0.002; [24.2,30] mean +0.015
- S_inf, c0 = 0.25: [2,30] mean +0.252; [6,24] mean +0.249; [6,30] mean +0.252; [24.2,30] mean +0.265
- n=24: RMS D_n [6,24] 0.562, [6,30] 0.656; n=64: RMS D_n [6,24] 0.445, [6,30] 0.505; n=96: RMS D_n [6,24] 0.372, [6,30] 0.436; n=128: RMS D_n [6,24] 0.342, [6,30] 0.376; n=192: RMS D_n [6,24] 0.313, [6,30] 0.332; n=256: RMS D_n [6,24] 0.303, [6,30] 0.312

