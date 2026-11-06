/-
Backport for the Mathlib pin 0df444a (Lean v4.33.1): `dite_eq_left` (used by Sphere-Packing-Lean's
`ModularForms/Derivative.lean`) is absent from this pin; it is `dif_pos` in lemma form.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

theorem dite_eq_left {α : Sort _} {p : Prop} [Decidable p] (hp : p) {t : p → α} {e : ¬p → α} :
    dite p t e = t hp :=
  dif_pos hp
