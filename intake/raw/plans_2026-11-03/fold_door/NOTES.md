# fold_door (2026-11-03)

Tom: "RH will be solved when we continually fold ... the zeros/primes can't fold the cusps";
"D gives you the spin axes 8 = 7/2, 4 = 3/2, 2 = 1/2"; "spin planes is (D-1)/2 and you can have half".
File: `FoldDoor.lean` (Mathlib only; standard axioms; one named open Prop, `FoldStep`).

## The spin-axis dictionary

S = (D - 1)/2 spin planes (half-integers allowed). Lean: `spinAxis`.

| D | S = (D-1)/2 | zero lines of M_D | midpoint D/4 |
|---|---|---|---|
| 24 (Leech) | 23/2 | 1/2, 23/2 | 6 |
| 16 | 15/2 | 1/2, 15/2 | 4 |
| 8 (E8) | 7/2 | 1/2, 7/2 | 2 |
| 4 | 3/2 | 1/2, 3/2 | 1 |
| 2 | 1/2 | merged at 1/2 | 1/2 |

* Rung function M_D(w) = zeta(w) * zeta(w - D/2 + 1). The shift is D/2 - 1 = S - 1/2
  (`spinAxis_shift`, `rungM_eq_spin`), so the second copy is zeta(w - (S - 1/2)): a zero rho of zeta
  gives zeros rho and rho + (S - 1/2) of M_D (`rungM_copy_zero`), on Re = 1/2 and, under RH, on Re = S.
* The midpoint of the lines {1/2, S} is (1/2 + S)/2 = D/4 (`spinAxis_midpoint`).
* The photon-free multiplier of `attack_curves/Rung.lean` (D = 8m, w = 2m + it) is
  (2 pi)^(-w) Gamma(w) M_D(w); on Re w = D/4 > 0 it vanishes iff M_D does
  (`rungDefinite_iff_completed`). The sign (-1)^m there is a statement about its value, not its zeros.

## What is proved

* `rungDefinite_iff`: RungDefinite D <-> for all t, zeta(D/4 + it) != 0 and zeta(1 - D/4 + it) != 0.
* Base. NOT true for every D > 4: at D = 8n + 12 (12, 20, 28, ...), t = 0, the second factor is
  zeta(-2(n+1)) = 0, the trivial zero landing exactly on the midpoint. Exact statement:
  `rungDefinite_gt_four_iff` : for 4 < D, RungDefinite D <-> for all n, D != 8n + 12.
  `rungDefinite_of_gt_four` takes that hypothesis; on (4, 5] it is unconditional
  (`rungDefinite_of_mem_Ioc_four_five`); `not_rungDefinite_twelve_add` is the failure.
* D = 4 (midpoint Re = 1, the second factor is zeta(it)) is covered by the (2, 4] clause below.
* `zeta_ne_zero_of_re_nonpos`: zeta has no zero in Re <= 0 except -2(n+1) (via the functional equation and
  `cos_eq_zero_iff`); `zeta_ne_zero_of_rh`.
* `rh_of_rungDefinite` : (for all D in (2, 4], RungDefinite D) -> RiemannHypothesis (a zero with
  1/2 < Re <= 1 is M_D(D/4 + it) = 0 at D = 4 Re; Re < 1/2 reflects by the functional equation).
  `rungDefinite_of_rh` is the converse.
* `rh_of_foldStep`, `foldStep_of_rh`, `foldStep_iff_rh`: the door is exactly RH-strength, both ways.
  The downward induction is a real sup argument: the bad set N in (2, 4], s = sup N, everything above s
  is definite ((4, 5] by the base), FoldStep at s gives a definite interval (s - eps, s], contradiction.

## A correction to the literal statement

The pointwise form "all D' in (D, 5] definite => D definite" (`FoldStepPointwise`) does not give an
induction over the reals (a bad set like (2, 3) satisfies it vacuously at every point). So `FoldStep` is the
epsilon form: all rungs above D definite => a whole interval (D - eps, D] just below is definite.
`foldStepPointwise_of_foldStep` shows the pointwise form follows from it; it is the weaker one.

## What FoldStep asks in words

As the packed holes spin down (S descends from 2 to 1/2 = from D = 5 to D = 2), no zero leaves the two lines
{1/2, S}: once every rung above D is definite (no zero of M_D on the midpoint), the next rungs below stay
definite for a little while; the fold never opens a zero onto the midpoint. At D = 2 the line S meets 1/2.
In zeta terms, definiteness of D is "no zero of zeta on Re s = D/4", so the bad rungs are exactly D = 4 beta
for beta a real part of an off-line zero; FoldStep says that set has no top point approached from below with
clean ground above, and this is equivalent to RH (`foldStep_iff_rh`). Nothing here proves it: the step is the
open content.
