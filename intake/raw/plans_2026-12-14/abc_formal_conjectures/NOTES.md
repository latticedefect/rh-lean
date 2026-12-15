# abc_formal_conjectures: Levent Alpöge's bridge to the Formal Conjectures abc statements

Tom, 14 Dec 2026: "levetns abc", with the bridge file pasted in chat.

Module: `Vendor/Whole/Dec14/AbcFormalConjectures/AbcFormalConjectures.lean`, namespace `RH.AbcFormalConjectures`,
15 theorems, standard axioms (`axioms.out`), no sorry, no native_decide. No receipt: this is a bridge between
statements with nothing to compute.

## What was pasted

A bridge file with three parts:
- `FC.ABC`: copies of the Formal Conjectures abc statements (`FormalConjectures/Wikipedia/ABC.lean`: `ABC.abc`,
  `ABC.abc.variants.lt_constant_mul`, `ABC.abc.variants.quality`), each turned into a `def … : Prop`.
- `AbcInequalityRationals`: a copy of Alpöge's `Statement` (`statements_only/AbcInequalityRationals.lean`), abc over ℚ
  with the explicit constant `tower 3 (12n + 90)` at `ε = 1/(n+1)`.
- `ABCBridge`: Alpöge's `Statement` implies each of the three Formal Conjectures statements.

## How it went in

- Ported raw under `RH.AbcFormalConjectures`. The three `#print axioms` lines are dropped (the axiom check is
  `Axioms.lean`), and the mis-decoded UTF-8 (`AlpÃ¶ge`, `â„•`, `Îµ`, …) is restored. The proofs compiled unchanged.
- `statement_iff_port`: the bridge's copy of Alpöge's `Statement` is the tree's port of it
  (`Alpoge.AbcInequalityRationals.Statement`, `Vendor/Whole/Dec13/AlpogeStatements`), so the copy is faithful.
  `tower_eq_port` is the step for the recursive `tower`.
- `radical_eq_oai`, `quality_eq_oai`: the bridge's radical and quality are OpenAI's (`rfl`).

## What it adds to the tree

- `fc_lt_constant_mul`, `fc_abc`, `fc_quality`, `fc_all`: the three Formal Conjectures abc statements hold.
  OpenAI's `Ports/OpenaiErh/OAI/NumberTheory/ABC/Main.lean` is the Formal Conjectures file (Apache header,
  "This file was modified") with the proofs filled in, so each is OpenAI's theorem of the same name, read through
  the bridge's `def`s.
- `fc_all_of_port`: the bridge with the tree's Alpöge port as hypothesis.

## Where Alpöge's statement stands

His explicit constant `tower 3 (12n + 90)` is not proved in the tree. Over ℚ the tree has:
- his statement implies OpenAI's (`RH.AbcRow.abc_of_alpoge`), and now Formal Conjectures' three as well (this bridge);
- OpenAI's gives his inequality with some constant (`RH.AbcRow.naturalInequalityAt_exists`) and his height form
  (`RH.AbcRow.abc_iff_height_rat`).

So the bridge's direction is the only one here that uses his statement as a hypothesis. Proving his explicit constant
would need a bound on the constant in OpenAI's proof (`Rational.reduction finite_obstruction`), and nobody has
extracted that bound.

## Since 14 Dec: the hypothesis is verified outside the tree

Sutherland's report lists the Alpöge statement this module takes as hypothesis among the 41 proved in the
Alpöge–Anonymous–Claude projects (Lean v4.34.1, not in this tree). `RH.AlpogeVerified` bundles the verified statements
as one hypothesis, `Verified`, and states what they close; the record with hashes is
`intake/raw/plans_2026-12-14/alpoge_verified/NOTES.md`.
