# letter_trial_distance — results (2026-11-16)

VERDICT: positive (part T positive; part F positive)

Controls: C1_resid 4.5944e-50, C2_d_abs 0.0, C3_rel 0.0, C5_abs 0.0, C6_rel 3.0843e-50, C4 {"3.0000": {"gram_norm2_as_stored": "1.0", "stored_zero": 14.134771381254685, "sign_change": true}, "4.0000": {"gram_norm2_as_stored": "1.0", "stored_zero": 14.134725143042509, "sign_change": true}} (PASS: C1_pass True, C2_pass True, C3_pass True, C4_pass True, C5_pass True, C6_pass True)

## Part T (the trial function against the ground state)

Hd True (max d on [2, 4] = 0.0144722; slope of log d = -4.5818); HD True (slope of log D = -3.8469); Rd False. Ground state even at every level: True.

## Part F (Fact 6.4 on the 93 points)

HF True (slope of log R = -1.3920; R(2) = 0.247618, R(4) = 0.0924367); RF False.

## Levels (every fifth level; all 201 in data/levels.jsonl)

| x | d | d_even | o | D | mu1 | mu2 | eta_min | eta_min/mu1 | E | R |
|---|---|---|---|---|---|---|---|---|---|---|
| 1.5000 | 1.2032e-01 | 1.1394e-01 | 3.8919e-02 | 8.4790e-02 | 9.0280e-02 | 6.2116e-01 | 7.6857e-03 | 8.5132e-02 | 8.0851e-02 | 4.6855e-01 |
| 1.5625 | 9.7818e-02 | 9.3644e-02 | 2.8395e-02 | 7.3060e-02 | 6.0688e-02 | 5.2421e-01 | 4.4352e-03 | 7.3082e-02 | 6.6070e-02 | 4.2114e-01 |
| 1.6250 | 7.7086e-02 | 7.4351e-02 | 2.0408e-02 | 6.0644e-02 | 3.9608e-02 | 4.3882e-01 | 2.3722e-03 | 5.9892e-02 | 5.2168e-02 | 3.8139e-01 |
| 1.6875 | 5.8912e-02 | 5.6860e-02 | 1.5440e-02 | 4.8570e-02 | 2.4856e-02 | 3.6266e-01 | 1.1724e-03 | 4.7168e-02 | 3.9373e-02 | 3.4679e-01 |
| 1.7500 | 4.3636e-02 | 4.1735e-02 | 1.2749e-02 | 3.7545e-02 | 1.4832e-02 | 2.9404e-01 | 5.3165e-04 | 3.5844e-02 | 2.8630e-02 | 3.1728e-01 |
| 1.8125 | 3.1256e-02 | 2.9331e-02 | 1.0804e-02 | 2.7967e-02 | 8.3240e-03 | 2.3167e-01 | 2.1819e-04 | 2.6212e-02 | 1.9731e-02 | 2.9263e-01 |
| 1.8750 | 2.1641e-02 | 1.9820e-02 | 8.6909e-03 | 2.0078e-02 | 4.3862e-03 | 1.7455e-01 | 7.9692e-05 | 1.8169e-02 | 1.2966e-02 | 2.7312e-01 |
| 1.9375 | 1.5142e-02 | 1.3271e-02 | 7.2900e-03 | 1.4528e-02 | 2.2615e-03 | 1.2190e-01 | 2.7430e-05 | 1.2129e-02 | 8.8324e-03 | 2.5873e-01 |
| 2.0000 | 1.3764e-02 | 9.9820e-03 | 9.4767e-03 | 1.3627e-02 | 1.3293e-03 | 7.3104e-02 | 1.3597e-05 | 1.0229e-02 | 7.4718e-03 | 2.4762e-01 |
| 2.0625 | 1.3571e-02 | 1.1474e-02 | 7.2462e-03 | 1.3837e-02 | 7.9286e-04 | 4.5921e-02 | 8.3110e-06 | 1.0482e-02 | 7.6092e-03 | 2.3431e-01 |
| 2.1250 | 1.1135e-02 | 9.6738e-03 | 5.5149e-03 | 1.1672e-02 | 4.5843e-04 | 2.9709e-02 | 3.6269e-06 | 7.9115e-03 | 6.6607e-03 | 2.2256e-01 |
| 2.1875 | 8.6559e-03 | 7.5811e-03 | 4.1776e-03 | 9.3136e-03 | 2.5935e-04 | 1.9237e-02 | 1.4219e-06 | 5.4826e-03 | 5.4638e-03 | 2.1210e-01 |
| 2.2500 | 6.4938e-03 | 5.6803e-03 | 3.1470e-03 | 7.1620e-03 | 1.4334e-04 | 1.2345e-02 | 5.1453e-07 | 3.5895e-03 | 4.2662e-03 | 2.0272e-01 |
| 2.3125 | 4.7533e-03 | 4.1287e-03 | 2.3554e-03 | 5.3669e-03 | 7.7220e-05 | 7.7974e-03 | 1.7443e-07 | 2.2589e-03 | 3.1942e-03 | 1.9423e-01 |
| 2.3750 | 3.4521e-03 | 2.9747e-03 | 1.7515e-03 | 3.9857e-03 | 4.0473e-05 | 4.8200e-03 | 5.6957e-08 | 1.4073e-03 | 2.3506e-03 | 1.8650e-01 |
| 2.4375 | 2.5667e-03 | 2.2157e-03 | 1.2956e-03 | 3.0272e-03 | 2.0633e-05 | 2.9003e-03 | 1.8971e-08 | 9.1946e-04 | 1.7833e-03 | 1.7940e-01 |
| 2.5000 | 2.0600e-03 | 1.8251e-03 | 9.5530e-04 | 2.4795e-03 | 1.0264e-05 | 1.6903e-03 | 7.1292e-09 | 6.9457e-04 | 1.5025e-03 | 1.7286e-01 |
| 2.5625 | 1.8984e-03 | 1.7634e-03 | 7.0312e-04 | 2.3299e-03 | 5.0325e-06 | 9.5007e-04 | 3.4057e-09 | 6.7674e-04 | 1.4891e-03 | 1.6678e-01 |
| 2.6250 | 2.0406e-03 | 1.9743e-03 | 5.1581e-04 | 2.5517e-03 | 2.4819e-06 | 5.1403e-04 | 2.1301e-09 | 8.5827e-04 | 1.6975e-03 | 1.6112e-01 |
| 2.6875 | 2.3976e-03 | 2.3680e-03 | 3.7535e-04 | 3.0522e-03 | 1.2697e-06 | 2.6883e-04 | 1.5380e-09 | 1.2113e-03 | 2.0561e-03 | 1.5583e-01 |
| 2.7500 | 2.8125e-03 | 2.7995e-03 | 2.7012e-04 | 3.6428e-03 | 6.9289e-07 | 1.3833e-04 | 1.0887e-09 | 1.5713e-03 | 2.4469e-03 | 1.5087e-01 |
| 2.8125 | 3.0377e-03 | 3.0316e-03 | 1.9389e-04 | 4.0004e-03 | 4.0149e-07 | 7.2881e-05 | 6.6884e-10 | 1.6659e-03 | 2.6599e-03 | 1.4622e-01 |
| 2.8750 | 2.7058e-03 | 2.7021e-03 | 1.4119e-04 | 3.6207e-03 | 2.3133e-07 | 4.1527e-05 | 3.0233e-10 | 1.3069e-03 | 2.3764e-03 | 1.4185e-01 |
| 2.9375 | 1.6063e-03 | 1.6030e-03 | 1.0194e-04 | 2.1829e-03 | 1.1658e-07 | 2.5917e-05 | 6.6566e-11 | 5.7100e-04 | 1.4116e-03 | 1.3773e-01 |
| 3.0000 | 1.0727e-03 | 1.0700e-03 | 7.6311e-05 | 1.4798e-03 | 5.5369e-08 | 1.4933e-05 | 1.7120e-11 | 3.0920e-04 | 9.4351e-04 | 1.3387e-01 |
| 3.0625 | 1.0002e-03 | 9.9876e-04 | 5.2712e-05 | 1.3997e-03 | 2.8150e-08 | 8.1241e-06 | 8.0984e-12 | 2.8769e-04 | 8.8235e-04 | 1.3021e-01 |
| 3.1250 | 9.2890e-04 | 9.2819e-04 | 3.6211e-05 | 1.3183e-03 | 1.4045e-08 | 4.4045e-06 | 3.7883e-12 | 2.6973e-04 | 8.2089e-04 | 1.2675e-01 |
| 3.1875 | 9.1338e-04 | 9.1304e-04 | 2.4899e-05 | 1.3140e-03 | 6.9712e-09 | 2.3526e-06 | 1.9568e-12 | 2.8070e-04 | 8.0784e-04 | 1.2347e-01 |
| 3.2500 | 9.4378e-04 | 9.4362e-04 | 1.7338e-05 | 1.3757e-03 | 3.4683e-09 | 1.2388e-06 | 1.1003e-12 | 3.1726e-04 | 8.3483e-04 | 1.2036e-01 |
| 3.3125 | 1.0006e-03 | 1.0005e-03 | 1.2406e-05 | 1.4773e-03 | 1.7439e-09 | 6.4543e-07 | 6.4442e-13 | 3.6952e-04 | 8.8477e-04 | 1.1740e-01 |
| 3.3750 | 1.0566e-03 | 1.0565e-03 | 9.2017e-06 | 1.5794e-03 | 8.9264e-10 | 3.3480e-07 | 3.7276e-13 | 4.1759e-04 | 9.3376e-04 | 1.1458e-01 |
| 3.4375 | 1.0811e-03 | 1.0811e-03 | 7.0217e-06 | 1.6358e-03 | 4.6643e-10 | 1.7456e-07 | 2.0349e-13 | 4.3627e-04 | 9.5483e-04 | 1.1190e-01 |
| 3.5000 | 1.0369e-03 | 1.0369e-03 | 5.3919e-06 | 1.5874e-03 | 2.4689e-10 | 9.2469e-08 | 9.9156e-14 | 4.0162e-04 | 9.1514e-04 | 1.0934e-01 |
| 3.5625 | 9.0074e-04 | 9.0073e-04 | 4.0620e-06 | 1.3948e-03 | 1.2998e-10 | 5.0160e-08 | 4.0591e-14 | 3.1228e-04 | 7.9442e-04 | 1.0689e-01 |
| 3.6250 | 6.7977e-04 | 6.7976e-04 | 2.9435e-06 | 1.0644e-03 | 6.6118e-11 | 2.7804e-08 | 1.2817e-14 | 1.9385e-04 | 5.9913e-04 | 1.0455e-01 |
| 3.6875 | 4.4442e-04 | 4.4442e-04 | 2.0341e-06 | 7.0352e-04 | 3.1661e-11 | 1.5477e-08 | 3.0507e-15 | 9.6356e-05 | 3.9145e-04 | 1.0232e-01 |
| 3.7500 | 3.1942e-04 | 3.1942e-04 | 1.3599e-06 | 5.1103e-04 | 1.4283e-11 | 8.3442e-09 | 8.4988e-16 | 5.9504e-05 | 2.8113e-04 | 1.0017e-01 |
| 3.8125 | 3.9079e-04 | 3.9079e-04 | 9.3245e-07 | 6.3172e-04 | 6.3970e-12 | 4.1873e-09 | 6.3851e-16 | 9.9814e-05 | 3.4365e-04 | 9.8121e-02 |
| 3.8750 | 6.2077e-04 | 6.2077e-04 | 6.9858e-07 | 1.0137e-03 | 3.0994e-12 | 1.9479e-09 | 7.4944e-16 | 2.4180e-04 | 5.4538e-04 | 9.6150e-02 |
| 3.9375 | 7.7314e-04 | 7.7314e-04 | 5.2184e-07 | 1.2750e-03 | 1.5742e-12 | 9.3513e-10 | 5.5802e-16 | 3.5449e-04 | 6.7866e-04 | 9.4256e-02 |
| 4.0000 | 7.7945e-04 | 7.7945e-04 | 3.5774e-07 | 1.2979e-03 | 7.5660e-13 | 4.7688e-10 | 2.8927e-16 | 3.8232e-04 | 6.8366e-04 | 9.2437e-02 |

## Post hoc (computed after the verdict; not part of it)

The fitted slope hides the shape. The distance falls steeply from level 1.5 to level 3 and then levels off:

| range | slope of log d | slope of log D | min d | median d | max d |
|---|---|---|---|---|---|
| [2, 3] | -5.477 | -4.666 | 9.861e-04 | 2.883e-03 | 1.447e-02 |
| [3, 4] | -2.826 | -2.174 | 3.167e-04 | 9.164e-04 | 1.081e-03 |
| [2.5, 4] | -3.767 | -3.081 | 3.167e-04 | 1.001e-03 | 3.038e-03 |

* `d` is not monotone: it rises between consecutive levels 60 times out of 160 on `[2, 4]`.
  On `[3, 4]` it moves between `3.2e-04` and `1.1e-03` with median `9.2e-04`; `D` is about
  `1.3·10⁻³` to `1.6·10⁻³` at `x = 3, 3.25, 3.5, 4` and `5·10⁻⁴` at `3.75`. The slope on `[3, 4]` alone is still negative, on a
  range where the scatter is as large as the fall.
* The levelling-off is not the accuracy of the stored ground states. The same ground state from the earlier run's 80-function
  basis (`conv.jsonl`) is at distance `1.5e-05`, `2.4e-06`, `4.2e-06` from the 64-function one at
  `x = 2, 3, 4`: one to two orders below `d`.
* `E`, the difference of the two transforms on the 93 points relative to their size, follows `d` (about `0.9 d`): at levels 3 to 4
  the ground state's transform and the trial function's agree to about one part in a thousand off the line, up to height 30.
* `R` falls slowly (`0.25` at level 2, `0.13` at 3, `0.092` at 4): at level 4 the trial function's transform, normalised at
  `s = ¾`, is still 9 per cent from `ξ` at the worst of the 93 points. So of the two halves of the convergence input, the half
  with the primes in it (ground state against trial function) is the close one on this range, and the half without primes
  (trial function against `ξ`) is the slow one.
* Control C6 gives `T k(¾)/ξ(¾) = 1/4` exactly: with the paper's `h` (its (13)) and `ξ` (its (6)) the transform of `k = ℰ(h)` is
  `ξ/4`. By hand: `ζ(s) ∫ h(u) u^(s−1) du = ζ(s) · (1/8) s(s−1) π^(−s/2) Γ(s/2)`. The Lean statement `RH.Letter.Fact62` had no
  factor and is corrected.

## What this does and does not say
* Registered verdict: positive on both parts, all six controls passing.
* The door needs `D → 0` as the level grows without bound. On `[1.5, 3]` `D` falls by a factor of about 60; on `[3, 4]` it does
  not clearly fall. The stored ground states stop at level 4, so whether `D` resumes falling is not known from this run.
* The numbers are for one trial function (the paper's) against a 64-function double-precision ground state. They are not the
  hypotheses of any door.
