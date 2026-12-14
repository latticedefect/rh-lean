# lucas_diophantine — 2026-12-14

Tom, 2026-12-14: "I think we'll find fibonachi, lacus numbers and diophonatine here", then "Yes, build it".

The Lean is `Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean` (`RH.LucasDiophantine`): the Hecke harmonics are
Lucas sequences `U_{k+1}(λ, q)`, the boost invariant is the norm equation `V_k² − (λ² − 4q) U_k² = 4q^k`, the photon ladder
`R_m(q) = (q^m − 1)/(q − 1) = U_m(q + 1, q)` is a strong divisibility sequence, the shtuka's photon count factors as
`photonCount(8k, p) = R_{4k}(p) · (p^{4k−1} + 1)` (`photonCount_shtuka`), and `U_n(1, 2) = ±1` gives `x² + 7 = 2^{n+2}`
(`ramanujan_nagell_of_unit`). This run asks two Diophantine questions the Lean does not settle. Earlier runs: none (no
receipt in `compute/receipts/` touches Goormaghtigh, Nagell, repunits or Lucas sequences).

## Proposal A: photon-ladder coincidences (written before the run)
- QUESTION: Which solutions does `R_a(p) = R_b(r)`, `R_a(x) = (x^a − 1)/(x − 1)`, have with `p ≠ r` prime, `a, b ≥ 3`,
  `p, r ≤ 10⁴` and value `≤ 10¹⁸` (the Goormaghtigh equation with prime bases)? The same with `p, r ≤ 10⁶` (extension).
  And the shtuka's own photon counts `photonCount(8k, p) = Σ_{j < 8k−1} p^j + p^{4k−1}`, `k ≥ 1`, `p ≤ 10⁶` prime, value
  `≤ 10¹⁸`: (i) does `photonCount(8k, p) = photonCount(8k', r)` ever hold with `p ≠ r` (same or different ranks)?
  (ii) does a photon count ever equal a prime-base repunit `R_b(r)`, `b ≥ 3`, `r ≤ 10⁶`?
- CONTROL: the same search over every integer base `2 ≤ x ≤ 10⁴` (not only primes), `a, b ≥ 3`, value `≤ 10¹⁸`, must find
  the two known Goormaghtigh solutions `31 = R_5(2) = R_3(5)` and `8191 = R_13(2) = R_3(90)`; if it does not, the search
  is broken (stop).
- HYPOTHESIS: with prime bases the only solution in range is `31 = R_5(2) = R_3(5)` (8191 needs the base 90); no two
  photon counts of different primes coincide, at any ranks; no photon count is a prime-base repunit with `b ≥ 3`.
- REFUTES: any prime-base solution other than 31; any photon–photon or photon–repunit coincidence.
- STOP (a Lean statement contradicted): `photonCount(8k, p) ≠ R_{4k}(p)(p^{4k−1} + 1)` (`photonCount_shtuka`);
  `R_m(q) ∤ R_{mk}(q)` (`ladder_dvd`); `gcd(R_m(q), R_n(q)) ≠ R_{gcd(m,n)}(q)` (`ladder_gcd`); `R_m(q) ≠ U_m(q + 1, q)`
  (`lucasU_vacuum`); checked on all `q ≤ 50`, `m, n, k ≤ 30`.
- Context, not a claim: Goormaghtigh's conjecture says 31 and 8191 are the only solutions over all bases; it is open in
  general. This is a search in a box, not a proof.

## Proposal B: Ramanujan–Nagell and its relatives (written before the run)
- QUESTION: For `q = 2`, `λ = ±1` (`D = −7`), which `n ≤ 10⁴` have `|U_n(λ, 2)| = 1`? For every prime `q ≤ 100` and every
  integer `λ` with `λ² < 4q` (Ramanujan's bound, matter), which `n ≤ 2000` have `|U_n(λ, q)| = 1`, and what is the largest
  such `n` per pair?
- Classes fixed now: the pair is *degenerate* when `α/β` is a root of unity, which for prime `q` and `λ² < 4q` is exactly
  `λ = 0`, `(q, |λ|) = (2, 2)` or `(3, 3)` (`λ²/q ∈ {0, 1, 2, 3}`); every other pair has `gcd(λ, q) = 1`, `λ ≠ 0` and is a
  Lucas pair in the sense of Bilu–Hanrot–Voutier (BHV 2001: for `n > 30` the term `U_n` of a Lucas pair has a primitive
  prime divisor, so `|U_n| ≥ 2`).
- HYPOTHESIS: (1) at `q = 2`, `λ = ±1` the set is exactly `{1, 2, 3, 5, 13}` (Ramanujan–Nagell: `x² + 7 = 2^m` at
  `m = 3, 4, 5, 7, 15`); (2) every hit satisfies `V_n² + (4q − λ²) = 4qⁿ` (`nagell_type`); (3) in every non-degenerate pair
  the largest hit is `≤ 30`; (4) in the degenerate pairs `|U_n| = 1` only at `n = 1`.
- REFUTES: (1) fails.
- STOP: a non-degenerate hit with `n > 30` (contradicts BHV, so the script is wrong); a hit violating (2) (contradicts the
  Lean); `U_n(1, 2)` at `n = 1, 2, 3, 5, 13` not `1, 1, −1, −1, −1` or `V_n` not `1, −3, −5, 11, −181` (`nagell_units`,
  `nagell_traces`).
- NODES: (none)

Extras written into the script before the run, outside both hypotheses and reported apart: photon counts against
repunits of every integer base `≤ 10⁴` (`b ≥ 3`); a direct count of `x² + 7 = 2^m` for `3 ≤ m ≤ 200`; the histogram of the
largest hit per non-degenerate pair; the symmetry `λ ↦ −λ` of the hit sets.

## Run
- command: `sage -python compute/sage/lucas_diophantine/lucas_diophantine.py > compute/receipts/2026-12-14_lucas_diophantine/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9); exact integer arithmetic only (Python ints), no floating point
- repo commit: f09471d6d182435a8327c2857d621b8a9f43b8bb (script, Lean module and this file uncommitted at the run)
- parameters: value bound `10¹⁸`; repunit tables built by `R_{a+1}(x) = x R_a(x) + 1` from `a = 3`; primes by a sieve to
  `10⁶`; the Lean checks on `q ≤ 50`, `m, n, k ≤ 30` and `lucas_norm` on `|P|, |Q| ≤ 12`, `n ≤ 40` (125 534 checks)
- wall time: 6.5 s (7.1 s with Python start-up); run once
- log: log.txt
