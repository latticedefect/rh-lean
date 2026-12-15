-- MOVED from intake/raw/plans_2026-11-18/brandt_primes/ColourCells.lean@b75b7a677 (whole file, raw).
import Definitions.Def_RH_Tower_FillM8

/-!
# The special cells of the Brandt levels 167, 191, 193, 197, 199 and 23, 29, 31

A level `c : BrandtCert n` lists, for the `n` classes of level `q`, the Brandt matrix `B` of `T₂`, the masses
`12/|Aut|` and the Fricke involution. Four kinds of class are picked out by the masses and the diagonal of `B`:
* the `ω` cell: a class of mass `2`;
* the `i` cell: a class of mass `3` with one self-loop;
* the `√−7` cell: a class with two self-loops;
* the `√−2` cell: a class of mass `6` with one self-loop.

`CellRule c q` says, at level `q`:
* each cell is present exactly when `x² + d ≡ 0 (mod q)` has no solution, for `d = 3, 1, 7, 2` respectively;
* there is at most one class of each kind, and the `ω` cell has no self-loop;
* every self-loop sits at the `i`, `√−7` or `√−2` cell;
* so `tr B = [i] + 2·[√−7] + [√−2]`, where `[·]` is `1` when the cell is present.

`Residues q` says the four conditions on `q` are `q ≡ 2 (mod 3)`, `q ≡ 3 (mod 4)`, `q ≡ 3, 5, 6 (mod 7)` and
`q ≡ 5, 7 (mod 8)`. Together with `CellRule`, a level's cells depend only on `q mod 168`.

Proved at `q = 167, 191, 193, 197, 199, 23, 29, 31` (`cells167` … `cells31`), each with its cell pattern and
`tr B`:
* `167`: all four cells, `tr B = 4`;
* `191`: `ω`, `i`, `√−2`, `tr B = 2`;
* `193`: no cell, `tr B = 0`;
* `197`: `ω`, `√−2`, `tr B = 1`;
* `199`: `i`, `√−7`, `√−2`, `tr B = 4`.

`parallel168`: `191, 197, 199 ≡ 23, 29, 31 (mod 168)`, and each has the cells of its residue.

Not proved here:
* that the cells are the classes with `j = 0, 1728, −3375, 8000` (CM by `ℤ[ω]`, `ℤ[i]`, `ℤ[(1+√−7)/2]`, `ℤ[√−2]`,
  Deuring's criterion);
* the rule at the other levels, and that the pattern depends only on `q mod 168` for every `q` (quadratic
  reciprocity).

On the proof path: these are the levels the Brandt doors take as `BrandtCert` data
(`RH.BrandtSites.rh_of_brandtCert_ferromagnets`, `RH.FillM8.BrandtCert.Eisenstein.rh_of_congruence_banach`). The
statements say which special classes each level carries, and that they fix `tr T₂`.
-/

namespace RH.ColourCells

open RH.FillM8

/-- `x² + d ≡ 0 (mod q)` has no solution `x < q`, so `−d` is not a square mod `q`. On the Brandt doors' levels:
the condition for each cell. -/
def NoRoot (q d : ℕ) : Prop := ∀ x ∈ List.range q, (x * x + d) % q ≠ 0

instance (q d : ℕ) : Decidable (NoRoot q d) := by unfold NoRoot; infer_instance

variable {n : ℕ}

/-- The number of self-loops of `T₂` at a level, `tr B`. On the Brandt doors' levels: the trace the cells fix. -/
def loops (c : BrandtCert n) : ℤ := ∑ i, c.B i i

/-- The cell rule at level `q`:
* the `ω` cell (mass `2`), the `i` cell (mass `3`, one loop), the `√−7` cell (two loops) and the `√−2` cell (mass `6`,
  one loop) are each present exactly when `x² + d ≡ 0 (mod q)` has no solution, for `d = 3, 1, 7, 2`;
* there is at most one class of each kind, and the `ω` cell has no loop;
* every class with a loop is one of the other three cells;
* `tr B` counts them: `[i] + 2·[√−7] + [√−2]`.

On the Brandt doors' levels: which special classes the level carries. -/
def CellRule (c : BrandtCert n) (q : ℕ) : Prop :=
  ((∃ i, c.mass i = 2) ↔ NoRoot q 3) ∧
  ((∃ i, c.mass i = 3 ∧ c.B i i = 1) ↔ NoRoot q 1) ∧
  ((∃ i, c.B i i = 2) ↔ NoRoot q 7) ∧
  ((∃ i, c.mass i = 6 ∧ c.B i i = 1) ↔ NoRoot q 2) ∧
  (∀ i j, c.mass i = 2 → c.mass j = 2 → i = j) ∧
  (∀ i j, c.mass i = 3 → c.mass j = 3 → i = j) ∧
  (∀ i j, c.B i i = 2 → c.B j j = 2 → i = j) ∧
  (∀ i j, c.mass i = 6 → c.B i i = 1 → c.mass j = 6 → c.B j j = 1 → i = j) ∧
  (∀ i, c.mass i = 2 → c.B i i = 0) ∧
  (∀ i, c.B i i ≠ 0 → (c.mass i = 3 ∧ c.B i i = 1) ∨ c.B i i = 2 ∨ (c.mass i = 6 ∧ c.B i i = 1)) ∧
  loops c = (if NoRoot q 1 then 1 else 0) + 2 * (if NoRoot q 7 then 1 else 0) + (if NoRoot q 2 then 1 else 0)

set_option synthInstance.maxSize 1024 in
instance (c : BrandtCert n) (q : ℕ) : Decidable (CellRule c q) := by unfold CellRule; infer_instance

/-- The four cell conditions on `q` as congruences: no root of `x² + 3` exactly when `q ≡ 2 (mod 3)`, of `x² + 1`
when `q ≡ 3 (mod 4)`, of `x² + 7` when `q ≡ 3, 5, 6 (mod 7)`, of `x² + 2` when `q ≡ 5, 7 (mod 8)`. On the Brandt
doors' levels: why the cells repeat with `q mod 168`. -/
def Residues (q : ℕ) : Prop :=
  (NoRoot q 3 ↔ q % 3 = 2) ∧ (NoRoot q 1 ↔ q % 4 = 3) ∧
  (NoRoot q 7 ↔ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)) ∧ (NoRoot q 2 ↔ (q % 8 = 5 ∨ q % 8 = 7))

instance (q : ℕ) : Decidable (Residues q) := by unfold Residues; infer_instance

/-- The cells a level has, in the order `ω, i, √−7, √−2`. On the Brandt doors' levels: the level's cell pattern. -/
def pattern (c : BrandtCert n) : Bool × Bool × Bool × Bool :=
  (decide (∃ i, c.mass i = 2), decide (∃ i, c.mass i = 3 ∧ c.B i i = 1), decide (∃ i, c.B i i = 2),
    decide (∃ i, c.mass i = 6 ∧ c.B i i = 1))

/-- Level `167`: the cell rule holds, the level has all four cells and `tr B = 4`. On the Brandt doors' levels: the
level with every cell. -/
theorem cells167 : CellRule c167 167 ∧ Residues 167 ∧ pattern c167 = (true, true, true, true) ∧ loops c167 = 4 := by
  decide +kernel

/-- Level `191`: the cell rule holds, the cells are `ω`, `i` and `√−2`, and `tr B = 2`. On the Brandt doors'
levels: the cells below `197`. -/
theorem cells191 : CellRule c191 191 ∧ Residues 191 ∧ pattern c191 = (true, true, false, true) ∧ loops c191 = 2 := by
  decide +kernel

/-- Level `193`: the cell rule holds, there is no cell and `tr B = 0`. On the Brandt doors' levels: the level between
`191` and `197` with no cell. -/
theorem cells193 : CellRule c193 193 ∧ Residues 193 ∧ pattern c193 = (false, false, false, false) ∧
    loops c193 = 0 := by
  decide +kernel

/-- Level `197`: the cell rule holds, the cells are `ω` and `√−2` (of `ω`, `i`, `√−7` only `ω`), and `tr B = 1`.
On the Brandt doors' levels: the level with the `ω` cell alone of the three. -/
theorem cells197 : CellRule c197 197 ∧ Residues 197 ∧ pattern c197 = (true, false, false, true) ∧ loops c197 = 1 := by
  decide +kernel

/-- Level `199`: the cell rule holds, the cells are `i`, `√−7` and `√−2`, and `tr B = 4`. On the Brandt doors'
levels: the cells above `197`. -/
theorem cells199 : CellRule c199 199 ∧ Residues 199 ∧ pattern c199 = (false, true, true, true) ∧ loops c199 = 4 := by
  decide +kernel

/-- Level `23`: the cell rule holds, the cells are `ω`, `i` and `√−2`, and `tr B = 2`. On the Brandt doors' levels:
the residue of `191` mod `168`. -/
theorem cells23 : CellRule c23 23 ∧ Residues 23 ∧ pattern c23 = (true, true, false, true) ∧ loops c23 = 2 := by
  decide +kernel

/-- Level `29`: the cell rule holds, the cells are `ω` and `√−2`, and `tr B = 1`. On the Brandt doors' levels: the
residue of `197` mod `168`. -/
theorem cells29 : CellRule c29 29 ∧ Residues 29 ∧ pattern c29 = (true, false, false, true) ∧ loops c29 = 1 := by
  decide +kernel

/-- Level `31`: the cell rule holds, the cells are `i`, `√−7` and `√−2`, and `tr B = 4`. On the Brandt doors'
levels: the residue of `199` mod `168`. -/
theorem cells31 : CellRule c31 31 ∧ Residues 31 ∧ pattern c31 = (false, true, true, true) ∧ loops c31 = 4 := by
  decide +kernel

/-- `191, 197, 199 ≡ 23, 29, 31 (mod 168)`, and each level has the cells and `tr B` of its residue. On the Brandt
doors' levels: the cells repeat with `q mod 168`. -/
theorem parallel168 : 191 % 168 = 23 ∧ 197 % 168 = 29 ∧ 199 % 168 = 31 ∧
    pattern c191 = pattern c23 ∧ pattern c197 = pattern c29 ∧ pattern c199 = pattern c31 ∧
    loops c191 = loops c23 ∧ loops c197 = loops c29 ∧ loops c199 = loops c31 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cells191.2.2.1, cells23.2.2.1]
  · rw [cells197.2.2.1, cells29.2.2.1]
  · rw [cells199.2.2.1, cells31.2.2.1]
  · rw [cells191.2.2.2, cells23.2.2.2]
  · rw [cells197.2.2.2, cells29.2.2.2]
  · rw [cells199.2.2.2, cells31.2.2.2]

end RH.ColourCells
