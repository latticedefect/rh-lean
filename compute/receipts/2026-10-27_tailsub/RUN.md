# tailsub -- 2026-10-27

## Proposal
- QUESTION: Does the statement `TailSubordinate` (new-physics openai-math `OAI/Bridge/LeeYangPrimes.lean` l.140-155; hypothesis of `LevelTower.riemannHypothesis_of_level_boxes`) look true at the five cached photon levels p = 5003, 10007, 20021, 50021, 100019: for omega in {0.05, 0.1, 0.25, 0.5}, does R_k (read as R_py/E, and literally R_py) have no zero in box(1/2+omega, 0, sqrt(5 log N_k)), is M_k(omega) = max |1/R_k| e^{-(Im w)^2/2} bounded and near the target's value, and at which height and p does the box first reach a zero of zeta*L(chi_-3)? (quick test, 2026-10-27)
- HYPOTHESIS: no zero in any box (winding -1 = the pole at s = 1); M_k(omega) bounded in k and converging to the target's value, max at low height; the box reaches 8.04 at p about 4.4e7 and 14.13 at p about 2.4e19; the content of TailSubordinate lies at p far beyond computation.
- REFUTES: a zero of R_k in a box, or M_k(omega) growing with k / not approaching the target.
- NODES: (none)

Full proposal: `proposal.md` (written before any run). Results, run record (command lines, repairs, versions, sha256): `RESULTS.md`. Script `tailsub.py`; numbers `results.json`; log `tailsub.log`.
