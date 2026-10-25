# Null-model harness results (2026-10-18)

Vocabulary: 243 entries from script 13 §7, 6 marked '?'. Atoms for levels 2–3: 39 named integers. Runtime 2.1 s.

## Controls

- Planted proton: stored digits [37, -86, -37, 37, 119, 55, -120, 35], recomputed from the stored target [37, -86, -37, 37, 119, 55, -120, 35], match = True; all nine integers named at level 0 = False.
- Planted prime backbone 2003: level 3 (criterion: unnamed at the two-term level) → control PASS. First positive integer unnamed at each level: {'L1': 10, 'L2': 177, 'L3': 2486}; integers below 10000 unnamed at the three-term level: 2580.

## Naming capacity of the vocabulary (fraction of integers in [−L, L] that are nameable)

| L | exact vocab | atoms | two-term | three-term |
|---|---|---|---|---|
| 120 | 0.685 | 0.286 | 1.000 | 1.000 |
| 500 | 0.225 | 0.079 | 0.690 | 1.000 |
| 1700 | 0.070 | 0.023 | 0.293 | 1.000 |
| 5000 | 0.024 | 0.008 | 0.123 | 0.942 |

## Real particles (nine integers each: backbone + eight RHS)

| particle | bb | level-0 named | ≤ two-term | ≤ three-term | levels |
|---|---|---|---|---|---|
| alpha | 137 | 9/9 | 9/9 | 9/9 | [0, 0, 0, 0, 0, 0, 0, 0, 0] |
| pion | 273 | 8/9 | 8/9 | 9/9 | [3, 0, 0, 0, 0, 0, 0, 0, 0] |
| proton | 1836 | 7/9 | 9/9 | 9/9 | [2, 0, 0, 0, 0, 0, 0, 2, 0] |
| neutron | 1839 | 8/9 | 8/9 | 9/9 | [3, 0, 0, 0, 0, 0, 0, 0, 0] |
| Z | 97 | 7/9 | 9/9 | 9/9 | [0, 0, 0, 0, 0, 2, 0, 2, 0] |
| Higgs | 133 | 8/9 | 9/9 | 9/9 | [0, 0, 0, 0, 2, 0, 0, 0, 0] |
| Lambda | 2183 | 3/9 | 7/9 | 9/9 | [3, 0, 0, 3, 2, 2, 0, 2, 2] |
| Xi0 | 2573 | 5/9 | 7/9 | 9/9 | [3, 0, 0, 3, 2, 0, 0, 2, 0] |
| Omega | 3273 | 4/9 | 6/9 | 9/9 | [3, 0, 0, 3, 3, 2, 0, 0, 2] |
| Kaon | 966 | 5/9 | 6/9 | 9/9 | [3, 0, 0, 2, 3, 0, 0, 0, 3] |
| Jpsi | 6060 | 5/9 | 8/9 | 9/9 | [3, 0, 0, 2, 2, 0, 0, 2, 0] |
| up | 50/13 | 5/9 | 6/9 | 8/9 | [9, 0, 0, 3, 3, 0, 2, 0, 0] |
| down | 9 | 6/9 | 7/9 | 9/9 | [0, 0, 0, 3, 3, 0, 0, 2, 0] |
| strange | 184 | 5/9 | 8/9 | 9/9 | [2, 2, 0, 3, 0, 0, 2, 0, 0] |
| bottom | 8180 | 5/9 | 7/9 | 8/9 | [9, 0, 0, 3, 2, 2, 0, 0, 0] |

Means over the 15 particles: level-0 6.00, ≤ two-term 7.60, ≤ three-term 8.87.

## N1: random targets

| batch | N | level-0 mean (95%) | ≤ two-term mean (95%) | ≤ three-term mean (95%) |
|---|---|---|---|---|
| A_me_anchor_base240 | 2000 | 3.47 (1–6) | 6.97 (5–9) | 8.97 (8–9) |
| B_mp_anchor_base240 | 500 | 3.49 (1–6) | 7.30 (5–9) | 9.00 (9–9) |
| C_mp_anchor_base12 | 500 | 8.03 (6–9) | 8.98 (9–9) | 9.00 (9–9) |

Random targets anchored on m_e: backbone nameable at ≤ two-term in 62.8% of cases, ≤ three-term in 96.8%.

## N2: shuffled vocabulary

Real vocabulary names 90 of 135 real integers at level 0. Two hundred random vocabularies of the same size and digit-length distribution name on average 31.9 (95% range 23–40).

## N3: swapped prime (backbones of the 14 integer-backbone particles)

| p | H | σ₁..σ₄ | NB₆ | det | Q_b′(1) | named ≤ two-term | ≤ three-term | unnamed at two-term |
|---|---|---|---|---|---|---|---|---|
| 167 | 15 | [4, 50, 34, 278] | 144 | -27 | 54 | 7/14 | 13/14 | ['neutron', 'Lambda', 'Xi0', 'Omega', 'Kaon', 'Jpsi', 'bottom'] |
| 163 | 14 | [1, 47, 7, 271] | 117 | 0 | None | 7/14 | 13/14 | ['neutron', 'Lambda', 'Xi0', 'Omega', 'Kaon', 'Jpsi', 'bottom'] |
| 173 | 15 | [3, 49, 21, 277] | 159 | -75 | None | 7/14 | 13/14 | ['neutron', 'Lambda', 'Xi0', 'Omega', 'Kaon', 'Jpsi', 'bottom'] |
| 181 | 15 | [3, 47, 33, 251] | 141 | -81 | None | 7/14 | 14/14 | ['neutron', 'Lambda', 'Xi0', 'Omega', 'Kaon', 'Jpsi', 'bottom'] |
| 191 | 17 | [2, 58, 20, 326] | 160 | -123 | -615 | 6/14 | 13/14 | ['pion', 'neutron', 'Lambda', 'Xi0', 'Omega', 'Kaon', 'Jpsi', 'bottom'] |
| 251 | 22 | [3, 75, 33, 427] | 189 | -768 | -576 | 7/14 | 14/14 | ['neutron', 'Lambda', 'Xi0', 'Omega', 'Kaon', 'Jpsi', 'bottom'] |

## N4: digit-free lepton equation on random targets

| arm | N | fraction of random targets whose best fraction (q ≤ 50) lands within the real residual | median best residual (ppm) | 10%–90% |
|---|---|---|---|---|
| muon_263_k3 | 300 | 0.033 (real 9.1 ppm) | 164.0 | 32.2–738.1 |
| tau_349_k6 | 300 | 0.373 (real 132.4 ppm) | 185.5 | 28.9–607.2 |
