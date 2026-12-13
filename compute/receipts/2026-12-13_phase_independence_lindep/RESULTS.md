# phase_independence_lindep — results (2026-12-13)

VERDICT: positive

| quantity | value |
|---|---|
| lindep_300_log10_max_coeff | 43.35 |
| lindep_300_log10_value_at_double_precision | -219.04 |
| angles_degrees | [71.79, 79.33, 143.61, 71.7, 94.01] |
| lindep_600_log10_max_coeff | 81.69 |
| lindep_600_log10_value_at_double_precision | -411.36 |
| a=20,N=4 | {'disc': -231, 'p': 2, 'order': '+Infinity', 'valuations': [-6, 6]} |
| a=90,N=9 | {'disc': -11, 'p': 3, 'order': '+Infinity', 'valuations': [-6, 6]} |
| a=-90,N=5 | {'disc': -11, 'p': 5, 'order': '+Infinity', 'valuations': [3, -3]} |
| a=252,N=11 | {'disc': -5807, 'p': 11, 'order': '+Infinity', 'valuations': [-5, 5]} |
| a=-220,N=19 | {'disc': -2463999, 'p': 19, 'order': '+Infinity', 'valuations': [-5, 5]} |
| primes_p_j | [2, 3, 5, 11, 19] |
| primes_distinct | True |
| lindep_spurious_at_both_precisions | True |
| no_multiplicative_relation_exact | True |

Reading: (a) is numerical evidence only (lindep's vector is spurious: its height grows with the precision and it does not vanish at twice the precision). (b)+(c) are exact: e^(2 i theta_j) = beta_j/conj(beta_j) has nonzero valuation at a prime above p_j and is a unit at every prime above the other p_k, so a relation prod e^(i theta_j)^(n_j) = +-1 forces every n_j = 0 (take valuations of its square), and by RH.PhaseIndependence.relation_iff_multiplicative no integer relation n_0 pi + sum n_j theta_j = 0 with n != 0 exists. That is the linear-independence hypothesis of RH.PhaseIndependence.holonomy_of_logIndependence for these five angles, checked here in Sage, not in Lean.
