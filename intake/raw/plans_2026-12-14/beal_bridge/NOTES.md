# beal_bridge: Beal on the Frey chain and on the absolute shtuka

Tom, 2026-12-15: "Yes, wire both", for the two uses proposed after the Beal port (`../beal_port/`): close the Frey chain
with no hypothesis, and state Beal in leg form on the shtuka.

Module: `Vendor/Whole/Dec14/BealBridge/BealBridge.lean`, namespace `RH.BealBridge`, 12 theorems, standard axioms
(`axioms.out`), no sorry, no native_decide. No receipt: a bridge between statements. It compiled on the first build with
no warnings.

## 1. The Frey chain, with no hypothesis

The tree's Frey route ends in `RH.FreyStitch.no_freyPackage_of_modularity`, which takes semistable modularity and
Mazur–Ribet as hypotheses (with `S₂(Γ₀(2)) = 0` proved, `noLevelTwo`).
- `fermatLastTheorem`: Mathlib's `FermatLastTheorem`, from OpenAI's Beal.
- `fermatLastTheoremWith_int`: over `ℤ` at every `n ≥ 3`, by Mathlib's `fermatLastTheoremWith_nat_int_rat_tfae`.
- `no_freyPackage`, `isEmpty_freyPackage`: there is no Frey package (FLT tree's `FreyPackage`: nonzero integers with
  `a ^ p + b ^ p = c ^ p`, `p ≥ 5` prime), with no hypothesis.
- `two_roads`: the modularity road (hypotheses) and Beal's road (none) both empty `FreyPackage`.

## 2. The shtuka: perfect powers sit on Szpiro's line, and Beal empties it

For the Frey modification `Δℤ ⊆ ℤ` of a coprime `A + B = C` (`RH.AbsoluteShtuka.freyMod`, `Δ = 16 (ABC)²`, legs the
primes of `ABC`), with `A = x ^ i`, `B = y ^ j`, `C = z ^ k` and `i, j, k ≥ 3`:
- `three_le_factorization_pow`, `six_le_factorization_freyDisc`: every leg has `v_p(Δ) ≥ 6`.
- `six_log_le_localDeg`: every leg has local degree at least `6 log p`.
- `freyMod_on_szpiro_line`: the change of degree is at least `6 Σ_legs log p`. Szpiro in leg form
  (`frey_szpiro_legs`, `≤ (6 + ε) Σ_legs log p + log K`, `K` not effective) cannot exclude this.
- `beal_freyMod`: Beal does: no such coprime triple exists.
- `beal_on_shtuka`: the three together (the line, Beal on it, no Frey package).

The line statements (`six_le_factorization_freyDisc`, `six_log_le_localDeg`, `freyMod_on_szpiro_line`) do not use
Beal; only `beal_freyMod`, `no_freyPackage` and what depends on them do.

## Not done here

- An explicit Szpiro-type constant for powerful triples (the paper's Theorem 1.2) is not extracted: the Lean proof
  differs from the paper's and was not read for one.
- The tree's modularity and Mazur–Ribet statements stay hypotheses; Beal makes them unnecessary for FLT, not proved.
