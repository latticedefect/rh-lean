/-! PORT: not part of grh-compact. `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right`, the later names of
`if_pos`, `if_neg`, `dif_pos`, `dif_neg`, stated exactly as `OAI.PortShim` states them (same binders, same universe name
`u_1`), so that a module importing both ports sees one declaration of each: Lean merges identical theorems on import and
rejects differing ones. `Sort*` is Mathlib notation, so the universe is named by hand. Moved here from `Lib.General.LinearAlgebra.Base` on 2026-12-14, when the GRH root was closed
beside the RH root (there the file's variables made the universe `u_4`). Core only. -/

universe u_1

-- PORT: their `ite_eq_left`, our `if_pos`.
theorem ite_eq_left {α : Sort u_1} {c : Prop} {inst : Decidable c} {t e : α} (h : c) : @ite α c inst t e = t :=
  @if_pos c inst h α t e

-- PORT: their `ite_eq_right`, our `if_neg`.
theorem ite_eq_right {α : Sort u_1} {c : Prop} {inst : Decidable c} {t e : α} (h : ¬c) : @ite α c inst t e = e :=
  @if_neg c inst h α t e

-- PORT: their `dite_eq_left`, our `dif_pos`.
theorem dite_eq_left {α : Sort u_1} {c : Prop} {inst : Decidable c} {t : c → α} {e : ¬c → α} (h : c) :
    @dite α c inst t e = t h := @dif_pos c inst h α t e

-- PORT: their `dite_eq_right`, our `dif_neg`.
theorem dite_eq_right {α : Sort u_1} {c : Prop} {inst : Decidable c} {t : c → α} {e : ¬c → α} (h : ¬c) :
    @dite α c inst t e = e h := @dif_neg c inst h α t e
