# shtuka_three — results (2026-12-14)

VERDICT: positive

The Lean table `nbr24Two` is Chenevier–Lannes' `p = 2` table entry for entry; every exact check holds; the odd-prime
tables at `p = 3, …, 31` satisfy `NiemeierOdd`; and 2-neighbours built from scratch from `D₂₄⁺` fall into the 24
classes with the table's frequencies, with no neighbour ever in a class where the table has 0.

## Part A: exact checks on the source file

| check | result |
|---|---|
| source file | 199552 bytes, sha256 `842980b8…627ef` (as in RUN.md) |
| Lean literal `nbr24TwoL` = source `p = 2` entries | equal, all 576 |
| (a) row sums = `photonCount 24 2 = 8390655` | all 24 |
| (b) `N(L, M)·|Aut M| = N(M, L)·|Aut L|`, `|Aut|` from Conway–Sloane Table 16.1 | all 576 |
| (c) characteristic polynomial = `∏ (X − λ)` over Nebe–Venkov's 24 eigenvalues | equal |
| trace / trace of the square | `17924625 = Σλ`, `94261092915285 = Σλ²` |
| the Lean eigenvectors `nvVecL`: `B₂ eₖ = λₖ eₖ` | all 24 |
| (d) Leech row | `8292375` to `A₁²⁴`, `98280` to `Λ`, nothing else; `A₁²⁴ → Λ`: `4096` |
| `p = 3, 5, …, 31`: row sums `photonCount 24 p`, reciprocity, `T_p T₂ = T₂ T_p`, diagonal on the 24 `eₖ` | all true at all ten primes |

## Part B: independent Monte Carlo (seed 20261214, 10000 neighbours per class)

| quantity | value |
|---|---|
| `D₂₄⁺` built from `D₂₄` and `(½)²⁴` | det 1, 1104 roots, one component: class 1 |
| classes reached by 2-neighbour steps | 24 of 24 (Leech first from `A₁²⁴`), no extra draws needed |
| neighbours constructed and classified | 240000 |
| neighbours in a class where the table has 0 | 0 |
| entries with expected count ≥ 5 | 168; worst \|z\| = 3.05 (row 16, `A₇²D₅² → A₇²D₅²`: 1157 against 1062.9); χ² = 133.5 |
| entries with expected count < 5, pooled | 45 observed against 47.4 expected |
| wall time | 716 s |

All 24 rows with observed and expected counts are in log.txt. For 168 roughly normal entries a largest \|z\| near 3 is
what chance gives; χ² = 133.5 is in line with about 144 degrees of freedom (168 entries less one constraint per row).
Two rows worth naming: `Λ`: 9880 neighbours `A₁²⁴` (expected 9882.9), 120 `Λ` (117.1); `A₁²⁴`: 6 neighbours `Λ`
(expected 4.9), the Leech lattice reached as a 2-neighbour.

Read: the table in the tree is the published one, and independently of the publication it is the 2-neighbour matrix
of the Niemeier genus to the resolution of 240000 samples: every nonzero entry with expected count ≥ 5 is confirmed to
a few percent, every zero entry is consistent (no hits), and the classes are in the tree's order (the identification
is by root system, which the script computes). What this run does not do: recompute the 576 counts exactly from the
lattices (an orbit computation on `L/2L` under `Aut L`); the exact statement in the Lean rests on the cited table plus
its kernel checks.
