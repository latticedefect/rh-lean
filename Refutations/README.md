# Refutations/

A disproof is a first-class outcome. `R_<id>.lean` holds `theorem refutation : ¬ <the statement of Theorems/Thm_<id>.lean>`
in `namespace P2MR.R_<id>`, generated like a solution, on its own `refute/<id>` branch, with the same gates. A refuted
node stays in `Theorems/` (frozen) and in `dag/nodes.yaml`; the refutation is what the frontier shows for it. On
Prove2me the same move is `proof_type=disprove` (the negation of the whole quantified statement).
