
### basis = thesis

Full forms (min generalized eigenvalue; all six/sixteen eigenvalues positive unless a count is shown)

| p | N | L | M | cond(N_gram) | W_eta min | W_0 min | W_joint min | W_c (cell trace) min | 3W_c - W_joint: (#+,#-) | pole 2 M0^T N^-1 M0 |
|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | 3.8286 | 6 | 2.2e+07 | +3.938e-04 | +8.465e-01 | +2.194e+00 | +1.549e+00 | (3, 3) | 9.7213 |
| 20021 | 185 | 5.2204 | 6 | 8.7e+06 | +1.288e-06 | +4.404e-03 | +5.152e-01 | +3.650e-03 | (3, 3) | 17.3823 |
| 50021 | 463 | 6.1377 | 6 | 5.2e+06 | +2.121e-07 | +1.856e-04 | +1.053e-01 | +2.976e-04 | (3, 3) | 25.5201 |

Near/far split at tau0 = 6.28984 (thesis). Entries: min eigenvalue [# negative eigenvalues].

| p | N | NearB_eta | Pole_0 + 2NearB_eta | Joint NearB | Joint NearB w/o pole | pole-blind Joint NearB | NearA_eta | Pole_0 + 2NearA_eta | Joint NearA | pole-blind Joint NearA | Kfar = FarA | FarB_eta | Joint FarB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | -1.024e-02 [1] | -2.038e-02 [1] | +5.182e-03 [0] | -7.830e+00 [1] | +8.074e-03 | -6.459e-01 [2] | -1.233e+00 [1] | -1.333e+00 [1] | -1.314e+00 | +3.513e-06 [0] | +3.916e-06 [0] | +1.190e-05 [0] |
| 20021 | 185 | -1.934e-01 [2] | -3.509e-01 [1] | -1.827e-01 [1] | -1.677e+01 [1] | +3.086e-01 | -8.455e-01 [1] | -1.520e+00 [1] | -6.262e-01 [1] | -1.863e-01 | +3.664e-09 [0] | +4.331e-09 [0] | +1.132e-08 [0] |
| 50021 | 463 | -1.796e-01 [1] | -3.399e-01 [1] | -4.501e-01 [1] | -2.415e+01 [2] | -3.853e-01 | -3.747e-01 [1] | -5.753e-01 [1] | -4.294e-01 [1] | -2.761e-01 | +9.751e-12 [0] | +4.873e-12 [0] | +1.724e-11 [0] |

Pole multiple c* needed so that (Joint Near without pole) + c* Pole_0 is PSD at tau0 = 6.28984 (thesis) (actual pole: c = 1; inf = negative on M0-perp):

| p | N | c* NearB_0 alone | c* Joint NearB | c* NearA_0 alone | c* Joint NearA |
|---|---|---|---|---|---|
| 5003 | 46 | inf | +9.460e-01 | inf | inf |
| 20021 | 185 | inf | +1.026e+00 | inf | inf |
| 50021 | 463 | inf | inf | inf | inf |

Pole against the eta deficit at tau0 = 6.28984 (thesis): pole Rayleigh quotient on the lowest eigenvector of Near_eta; pole multiple c* making c*Pole_0 + 2 Near_eta PSD (inf = impossible: 2 Near_eta is negative on M0-perp).

| p | B: lowest eig NearB_eta | B: 2(M0.v)^2 | B: c* | B: pole-blind min 2NearB_eta | A: lowest eig NearA_eta | A: 2(M0.v)^2 | A: c* | A: pole-blind min 2NearA_eta |
|---|---|---|---|---|---|---|---|---|
| 5003 | -1.024e-02 | 0.0334 | inf | -2.038e-02 | -6.459e-01 | 0.4351 | inf | -1.224e+00 |
| 20021 | -1.934e-01 | 1.5457 | inf | -3.501e-01 | -8.455e-01 | 1.8167 | inf | -1.504e+00 |
| 50021 | -1.796e-01 | 1.1250 | inf | -3.396e-01 | -3.747e-01 | 5.4790 | inf | -5.709e-01 |

Near/far split at tau0_108 = 0.67804 (root of k_108). Entries: min eigenvalue [# negative eigenvalues].

| p | N | NearB_eta | Pole_0 + 2NearB_eta | Joint NearB | Joint NearB w/o pole | pole-blind Joint NearB | NearA_eta | Pole_0 + 2NearA_eta | Joint NearA | pole-blind Joint NearA | Kfar = FarA | FarB_eta | Joint FarB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | -5.628e-01 [1] | -3.783e-05 [1] | -3.666e+00 [1] | -1.282e+01 [2] | -1.996e-01 | -1.890e+00 [4] | -3.682e+00 [3] | -5.994e+00 [3] | -5.451e+00 | +3.572e-01 [0] | +3.333e-01 [0] | +5.523e+00 [0] |
| 20021 | 185 | -3.831e-02 [2] | -6.616e-02 [1] | -4.560e+00 [2] | -1.983e+01 [3] | -1.168e-01 | -3.531e+00 [4] | -7.013e+00 [3] | -9.764e+00 [3] | -9.671e+00 | +1.557e-01 [0] | -5.335e-02 [1] | +2.120e+00 [0] |
| 50021 | 463 | -2.306e-01 [1] | -2.299e-04 [1] | -3.470e+00 [2] | -2.636e+01 [2] | -3.414e-02 | -2.936e+00 [4] | -5.655e+00 [3] | -8.230e+00 [3] | -8.186e+00 | +8.969e-02 [0] | -2.594e-01 [1] | +8.247e-01 [0] |

Pole multiple c* needed so that (Joint Near without pole) + c* Pole_0 is PSD at tau0_108 = 0.67804 (root of k_108) (actual pole: c = 1; inf = negative on M0-perp):

| p | N | c* NearB_0 alone | c* Joint NearB | c* NearA_0 alone | c* Joint NearA |
|---|---|---|---|---|---|
| 5003 | 46 | inf | inf | inf | inf |
| 20021 | 185 | inf | inf | inf | inf |
| 50021 | 463 | inf | inf | inf | inf |

Pole against the eta deficit at tau0_108 = 0.67804 (root of k_108): pole Rayleigh quotient on the lowest eigenvector of Near_eta; pole multiple c* making c*Pole_0 + 2 Near_eta PSD (inf = impossible: 2 Near_eta is negative on M0-perp).

| p | B: lowest eig NearB_eta | B: 2(M0.v)^2 | B: c* | B: pole-blind min 2NearB_eta | A: lowest eig NearA_eta | A: 2(M0.v)^2 | A: c* | A: pole-blind min 2NearA_eta |
|---|---|---|---|---|---|---|---|---|
| 5003 | -5.628e-01 | 9.7200 | inf | -3.338e-05 | -1.890e+00 | 0.3661 | inf | -3.648e+00 |
| 20021 | -3.831e-02 | 0.7769 | inf | -6.602e-02 | -3.531e+00 | 0.1928 | inf | -6.996e+00 |
| 50021 | -2.306e-01 | 22.6462 | inf | -2.224e-04 | -2.936e+00 | 1.3589 | inf | -5.617e+00 |

### basis = cosine

Full forms (min generalized eigenvalue; all six/sixteen eigenvalues positive unless a count is shown)

| p | N | L | M | cond(N_gram) | W_eta min | W_0 min | W_joint min | W_c (cell trace) min | 3W_c - W_joint: (#+,#-) | pole 2 M0^T N^-1 M0 |
|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | 3.8286 | 16 | 4.7e+01 | +3.010e-04 | +5.283e-01 | +2.161e+00 | +1.357e+00 | (7, 6) | 9.8708 |
| 20021 | 185 | 5.2204 | 16 | 1.7e+01 | +5.835e-10 | +1.424e-05 | +5.037e-01 | +1.624e-04 | (9, 7) | 17.5557 |
| 50021 | 463 | 6.1377 | 16 | 1.1e+01 | -3.385e-14 | +4.645e-10 | +8.334e-03 | +7.503e-10 | (8, 8) | 25.7086 |

Near/far split at tau0 = 6.28984 (thesis). Entries: min eigenvalue [# negative eigenvalues].

| p | N | NearB_eta | Pole_0 + 2NearB_eta | Joint NearB | Joint NearB w/o pole | pole-blind Joint NearB | NearA_eta | Pole_0 + 2NearA_eta | Joint NearA | pole-blind Joint NearA | Kfar = FarA | FarB_eta | Joint FarB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | -1.563e-02 [2] | -3.059e-02 [1] | -4.334e-08 [1] | -8.038e+00 [1] | -1.163e-08 | -1.660e+00 [7] | -3.310e+00 [7] | -4.202e+00 [6] | -4.200e+00 | +9.992e-09 [0] | +1.063e-08 [0] | +3.466e-08 [0] |
| 20021 | 185 | -2.008e-01 [3] | -3.655e-01 [2] | -2.028e-01 [2] | -1.691e+01 [3] | -2.155e-02 | -3.586e+00 [6] | -7.153e+00 [6] | -6.554e+00 [6] | -6.497e+00 | +3.122e-12 [0] | +2.919e-12 [0] | +6.571e-12 [0] |
| 50021 | 463 | -1.801e-01 [4] | -3.442e-01 [3] | -6.882e-01 [2] | -2.438e+01 [3] | -6.608e-01 | -3.728e+00 [6] | -7.328e+00 [6] | -7.933e+00 [6] | -7.916e+00 | -2.197e-13 [0] | -3.288e-02 [1] | -5.383e-12 [0] |

Pole multiple c* needed so that (Joint Near without pole) + c* Pole_0 is PSD at tau0 = 6.28984 (thesis) (actual pole: c = 1; inf = negative on M0-perp):

| p | N | c* NearB_0 alone | c* Joint NearB | c* NearA_0 alone | c* Joint NearA |
|---|---|---|---|---|---|
| 5003 | 46 | inf | +1.038e+00 | inf | inf |
| 20021 | 185 | inf | inf | inf | inf |
| 50021 | 463 | inf | inf | inf | inf |

Pole against the eta deficit at tau0 = 6.28984 (thesis): pole Rayleigh quotient on the lowest eigenvector of Near_eta; pole multiple c* making c*Pole_0 + 2 Near_eta PSD (inf = impossible: 2 Near_eta is negative on M0-perp).

| p | B: lowest eig NearB_eta | B: 2(M0.v)^2 | B: c* | B: pole-blind min 2NearB_eta | A: lowest eig NearA_eta | A: 2(M0.v)^2 | A: c* | A: pole-blind min 2NearA_eta |
|---|---|---|---|---|---|---|---|---|
| 5003 | -1.563e-02 | 0.1539 | inf | -3.059e-02 | -1.660e+00 | 0.0397 | inf | -3.307e+00 |
| 20021 | -2.008e-01 | 1.5189 | inf | -3.647e-01 | -3.586e+00 | 0.0633 | inf | -7.145e+00 |
| 50021 | -1.801e-01 | 1.0558 | inf | -3.440e-01 | -3.728e+00 | 0.5626 | inf | -7.291e+00 |

Near/far split at tau0_108 = 0.67804 (root of k_108). Entries: min eigenvalue [# negative eigenvalues].

| p | N | NearB_eta | Pole_0 + 2NearB_eta | Joint NearB | Joint NearB w/o pole | pole-blind Joint NearB | NearA_eta | Pole_0 + 2NearA_eta | Joint NearA | pole-blind Joint NearA | Kfar = FarA | FarB_eta | Joint FarB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | -5.710e-01 [1] | -4.064e-05 [1] | -3.668e+00 [1] | -1.294e+01 [2] | -2.083e-01 | -2.060e+00 [9] | -4.007e+00 [8] | -6.080e+00 [8] | -5.506e+00 | +3.494e-01 [0] | +3.306e-01 [0] | +5.321e+00 [0] |
| 20021 | 185 | -3.870e-02 [2] | -6.720e-02 [1] | -4.561e+00 [1] | -1.994e+01 [2] | -1.217e-01 | -3.859e+00 [9] | -7.662e+00 [8] | -1.005e+01 [9] | -9.930e+00 | +1.534e-01 [0] | -5.574e-02 [1] | +2.048e+00 [0] |
| 50021 | 463 | -2.333e-01 [1] | -2.346e-04 [1] | -3.470e+00 [1] | -2.648e+01 [2] | -3.488e-02 | -4.629e+00 [8] | -9.166e+00 [7] | -1.134e+01 [8] | -1.134e+01 | +8.870e-02 [0] | -2.743e-01 [1] | +3.556e-02 [0] |

Pole multiple c* needed so that (Joint Near without pole) + c* Pole_0 is PSD at tau0_108 = 0.67804 (root of k_108) (actual pole: c = 1; inf = negative on M0-perp):

| p | N | c* NearB_0 alone | c* Joint NearB | c* NearA_0 alone | c* Joint NearA |
|---|---|---|---|---|---|
| 5003 | 46 | inf | inf | inf | inf |
| 20021 | 185 | inf | inf | inf | inf |
| 50021 | 463 | inf | inf | inf | inf |

Pole against the eta deficit at tau0_108 = 0.67804 (root of k_108): pole Rayleigh quotient on the lowest eigenvector of Near_eta; pole multiple c* making c*Pole_0 + 2 Near_eta PSD (inf = impossible: 2 Near_eta is negative on M0-perp).

| p | B: lowest eig NearB_eta | B: 2(M0.v)^2 | B: c* | B: pole-blind min 2NearB_eta | A: lowest eig NearA_eta | A: 2(M0.v)^2 | A: c* | A: pole-blind min 2NearA_eta |
|---|---|---|---|---|---|---|---|---|
| 5003 | -5.710e-01 | 9.8691 | inf | -3.586e-05 | -2.060e+00 | 0.3942 | inf | -3.964e+00 |
| 20021 | -3.870e-02 | 0.7545 | inf | -6.707e-02 | -3.859e+00 | 0.1981 | inf | -7.640e+00 |
| 50021 | -2.333e-01 | 22.8849 | inf | -2.270e-04 | -4.629e+00 | 0.3885 | inf | -9.139e+00 |

### Collapsed multipliers m_r(tau) = k_108(tau) - 2 D_r(tau) on [0, tau0] (basis-free)

| p | N | min m_eta (at tau) | abs{m_eta<0} | min m_0 (at tau) | abs{m_0<0} | min m_joint (at tau) | abs{m_joint<0} | L abs{m_joint<0}/(2 pi) |
|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | -3.863 (1.632) | 1.520 | -30.113 (0.000) | 2.500 | -37.188 (0.000) | 2.103 | 1.281 |
| 20021 | 185 | -5.085 (5.285) | 2.338 | -57.940 (0.000) | 2.762 | -56.851 (0.000) | 2.026 | 1.683 |
| 50021 | 463 | -4.658 (5.316) | 2.412 | -82.789 (0.000) | 2.732 | -87.970 (0.000) | 2.080 | 2.032 |
