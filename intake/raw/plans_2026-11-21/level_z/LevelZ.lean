import Skeleton
import Mathlib.NumberTheory.SiegelsLemma

/-!
# LevelZ: an integer Stepanov system at a cyclic level, in the auxiliary slot of N4

Tom, 2026-11-21: "Build the Z skeleton" (after "the ihara determinate is zeta so see if you can use the stepanov").

An integer Stepanov system at the cyclic level of a primitive character `ψ`, a point `x` and a multiplicity `m`
(`IntSystem`): an integer matrix `A` with fewer rows than columns (the linear conditions on the auxiliary's integer
coefficients `t`), the integer `Z t` a solution produces, and primes `S` with exponents `mult` whose weighted count covers
`m` times the level's prime count. Three properties of the system:

* (a) `Collapse`: for every solution, `p^{mult p}` divides `Z t` for each `p ∈ S`;
* (b) `Nonzero`: a nonzero solution gives a nonzero integer;
* (c) `Size E`: a nonzero solution within Siegel's bound gives `log |Z t| ≤ m · levelMain + E`.

Siegel's lemma (Mathlib's `Int.Matrix.exists_ne_zero_int_vec_norm_le`) supplies the solution (`IntSystem.exists_siegel`);
with (a)–(c) it is an auxiliary integer (`IntSystem.levelAuxM`), so on windows with `E = m x^{1/2+ε}` the skeleton's doors give
the bound on windows, `EveryCharacter` (the GRH root's statement) and RH (`windowBound_of_systems`,
`everyCharacter_of_systems`, `riemannHypothesis_of_systems`). Conversely an auxiliary integer is the one-equation system
`t₀ = t₁` with `Z t = t₀ · Z₀` at excess `E + log 2` (`ofAux_collapse`, `ofAux_nonzero`, `ofAux_size`): a system is no stronger
than an auxiliary integer, and the content is in a construction of `A` and `Z` for which (a)–(c) are proved.

Node (`sorry`): `system_on_windows`.
-/

set_option autoImplicit false

namespace RH.LevelZ

open RH.AlpoSkeleton Matrix

attribute [local instance] Matrix.seminormedAddCommGroup

/-- **An integer Stepanov system** at the cyclic level of `ψ`, point `x`, multiplicity `m`: a matrix `A` over `ℤ` with
`0 < rows < cols`, the integer `Z t` built from a coefficient vector `t`, and primes `S` with exponents `mult` whose
`log`-weighted sum is at least `m` times the level count. On the proof path it is the shape of a Stepanov auxiliary over
`ℤ` whose integer fills the level's auxiliary slot. -/
structure IntSystem (ψ : PChar) (x : ℝ) (m : ℕ) where
  rows : ℕ
  cols : ℕ
  A : Matrix (Fin rows) (Fin cols) ℤ
  rows_pos : 0 < rows
  rows_lt : rows < cols
  Z : (Fin cols → ℤ) → ℤ
  S : Finset ℕ
  prime : ∀ p ∈ S, p.Prime
  mult : ℕ → ℕ
  count : (m : ℝ) * levelCount ψ x ≤ ∑ p ∈ S, (mult p : ℝ) * Real.log p

namespace IntSystem

variable {ψ : PChar} {x : ℝ} {m : ℕ} (I : IntSystem ψ x m)

/-- Siegel's bound `(cols · max 1 ‖A‖)^{rows/(cols − rows)}` for a nonzero integer solution of the system. -/
noncomputable def siegelBound : ℝ :=
  ((I.cols : ℝ) * max 1 ‖I.A‖) ^ ((I.rows : ℝ) / ((I.cols : ℝ) - I.rows))

/-- **(a) The collapse.** Every solution `t` of `A t = 0` gives an integer `Z t` divisible by `p^{mult p}` for each `p ∈ S`.
On the proof path it is the divisibility the auxiliary integer needs, the analogue over `ℤ` of Stepanov's vanishing to high
order at every point. -/
def Collapse : Prop :=
  ∀ t : Fin I.cols → ℤ, I.A *ᵥ t = 0 → ∀ p ∈ I.S, ((p ^ I.mult p : ℕ) : ℤ) ∣ I.Z t

/-- **(b) Nonvanishing.** A nonzero solution gives a nonzero integer. On the proof path it is the auxiliary's `Z ≠ 0`. -/
def Nonzero : Prop := ∀ t : Fin I.cols → ℤ, t ≠ 0 → I.A *ᵥ t = 0 → I.Z t ≠ 0

/-- **(c) The size.** A nonzero solution within Siegel's bound gives `log |Z t| ≤ m · levelMain ψ x + E`. On the proof path
it is the size the auxiliary integer needs, from the construction rather than from the count. -/
def Size (E : ℝ) : Prop :=
  ∀ t : Fin I.cols → ℤ, t ≠ 0 → I.A *ᵥ t = 0 → ‖t‖ ≤ I.siegelBound →
    Real.log |(I.Z t : ℝ)| ≤ (m : ℝ) * levelMain ψ x + E

/-- **Siegel's lemma for the system**: a nonzero integer solution within `siegelBound`. On the proof path it is the
existence step of the auxiliary over `ℤ`. -/
theorem exists_siegel : ∃ t : Fin I.cols → ℤ, t ≠ 0 ∧ I.A *ᵥ t = 0 ∧ ‖t‖ ≤ I.siegelBound := by
  have h := Int.Matrix.exists_ne_zero_int_vec_norm_le I.A (by simpa using I.rows_lt) (by simpa using I.rows_pos)
  simpa [siegelBound] using h

/-- **A system with (a)–(c) gives an auxiliary integer** of multiplicity `m` and excess `E`: Siegel's solution `t`, and
`Z = Z t`. On the proof path it fills the level's auxiliary slot. -/
theorem levelAuxM {E : ℝ} (ha : I.Collapse) (hb : I.Nonzero) (hc : I.Size E) :
    Nonempty (LevelAuxM ψ x m E) := by
  obtain ⟨t, ht0, hAt, ht⟩ := I.exists_siegel
  exact ⟨⟨I.S, I.prime, I.mult, I.Z t, hb t ht0 hAt, ha t hAt, I.count, hc t ht0 hAt ht⟩⟩

end IntSystem

/-! ## The doors to the bound on windows, `EveryCharacter` and RH -/

/-- At `x` there is a multiplicity `m > 0` and a system with (a)–(c) at excess `m x^{1/2+ε}`. -/
def SystemAt (ψ : PChar) (ε x : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ I : IntSystem ψ x m,
    I.Collapse ∧ I.Nonzero ∧ I.Size ((m : ℝ) * x ^ ((1 : ℝ) / 2 + ε))

/-- A system at `x` gives an auxiliary integer at `x` at the same excess. -/
theorem levelAux_of_systemAt {ψ : PChar} {ε x : ℝ} (h : SystemAt ψ ε x) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (LevelAuxM ψ x m (m * x ^ ((1 : ℝ) / 2 + ε))) := by
  obtain ⟨m, hm, I, ha, hb, hc⟩ := h
  exact ⟨m, hm, I.levelAuxM ha hb hc⟩

/-- **Door: systems on windows give the bound on windows (N4).** If for every primitive `ψ` and `ε > 0` the points
carrying a system with (a)–(c) at excess `m x^{1/2+ε}` have windows `[Y, Y^{3/2}]`, then `WindowBound`. On the proof path
it is the integer Stepanov route into N4, through `windowBound_of_levelAux`. -/
theorem windowBound_of_systems
    (h : ∀ ψ : PChar, ∀ ε : ℝ, 0 < ε → HasWindows {x | SystemAt ψ ε x} (3 / 2)) : WindowBound :=
  windowBound_of_levelAux fun ψ ε hε => (h ψ ε hε).mono (x0 := 0) fun _ _ hx => levelAux_of_systemAt hx

/-- **Door: systems on windows give `EveryCharacter`**, the GRH root's statement, through the proved windowed Landau step
`formB_strip_cyc`. -/
theorem everyCharacter_of_systems
    (h : ∀ ψ : PChar, ∀ ε : ℝ, 0 < ε → HasWindows {x | SystemAt ψ ε x} (3 / 2)) : RH.AlpoClose.EveryCharacter :=
  imprimitive (zeroFreeAll_of_windows formB_strip_cyc (windowBound_of_systems h))

/-- **Door: systems on windows give Mathlib's `RiemannHypothesis`**, by the sealed `AlpoClose` door. -/
theorem riemannHypothesis_of_systems
    (h : ∀ ψ : PChar, ∀ ε : ℝ, 0 < ε → HasWindows {x | SystemAt ψ ε x} (3 / 2)) : RiemannHypothesis :=
  RH.AlpoClose.riemannHypothesis_of_everyCharacter (everyCharacter_of_systems h)

/-! ## A system is no stronger than an auxiliary integer -/

/-- The one-equation system `t₀ − t₁ = 0` with `Z t = t₀ · Z₀` built from an auxiliary integer `Z₀`. -/
abbrev ofAux {ψ : PChar} {x : ℝ} {m : ℕ} {E : ℝ} (A0 : LevelAuxM ψ x m E) : IntSystem ψ x m where
  rows := 1
  cols := 2
  A := !![1, -1]
  rows_pos := one_pos
  rows_lt := one_lt_two
  Z := fun t => t 0 * A0.Z
  S := A0.S
  prime := A0.prime
  mult := A0.mult
  count := A0.count

theorem ofAux_solution {ψ : PChar} {x : ℝ} {m : ℕ} {E : ℝ} (A0 : LevelAuxM ψ x m E) (t : Fin 2 → ℤ)
    (hAt : (ofAux A0).A *ᵥ t = 0) : t 0 = t 1 := by
  have h0 := congrFun hAt 0
  simp [ofAux, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  linarith

/-- The auxiliary's divisibility is the system's collapse. -/
theorem ofAux_collapse {ψ : PChar} {x : ℝ} {m : ℕ} {E : ℝ} (A0 : LevelAuxM ψ x m E) : (ofAux A0).Collapse :=
  fun t _ p hp => Dvd.dvd.mul_left (A0.dvd p hp) (t 0)

/-- A nonzero solution of `t₀ = t₁` has `t₀ ≠ 0`, so `t₀ · Z₀ ≠ 0`. -/
theorem ofAux_nonzero {ψ : PChar} {x : ℝ} {m : ℕ} {E : ℝ} (A0 : LevelAuxM ψ x m E) : (ofAux A0).Nonzero := by
  intro t ht0 hAt
  have h01 := ofAux_solution A0 t hAt
  have hne : t 0 ≠ 0 := by
    intro h
    apply ht0
    funext i
    fin_cases i
    · simpa using h
    · simpa [← h01] using h
  exact mul_ne_zero hne A0.ne_zero

/-- Siegel's bound for `t₀ = t₁` is at most `2`, so `|t₀| ≤ 2` and the excess grows by at most `log 2`. -/
theorem ofAux_size {ψ : PChar} {x : ℝ} {m : ℕ} {E : ℝ} (A0 : LevelAuxM ψ x m E) :
    (ofAux A0).Size (E + Real.log 2) := by
  intro t ht0 hAt ht
  have hA : ‖(ofAux A0).A‖ ≤ 1 := by
    rw [Matrix.norm_le_iff zero_le_one]
    intro i j
    fin_cases i; fin_cases j <;> simp [ofAux]
  have hB : (ofAux A0).siegelBound = 2 := by
    have : max 1 ‖(ofAux A0).A‖ = 1 := max_eq_left hA
    simp only [IntSystem.siegelBound, this]
    norm_num [ofAux]
  rw [hB] at ht
  have h01 := ofAux_solution A0 t hAt
  have hne : t 0 ≠ 0 := by
    intro h
    apply ht0
    funext i
    fin_cases i
    · simpa using h
    · simpa [← h01] using h
  have ht2 : |((t 0 : ℤ) : ℝ)| ≤ 2 := by
    have := (norm_le_pi_norm t 0).trans ht
    simpa [Int.norm_eq_abs] using this
  have ht1 : (1 : ℝ) ≤ |((t 0 : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |t 0| := Int.one_le_abs hne
    exact_mod_cast this
  have hZ0 : ((A0.Z : ℤ) : ℝ) ≠ 0 := by exact_mod_cast A0.ne_zero
  show Real.log |((t 0 * A0.Z : ℤ) : ℝ)| ≤ (m : ℝ) * levelMain ψ x + (E + Real.log 2)
  rw [Int.cast_mul, abs_mul, Real.log_mul (by positivity) (abs_ne_zero.mpr hZ0)]
  have hl : Real.log |((t 0 : ℤ) : ℝ)| ≤ Real.log 2 := Real.log_le_log (by linarith) ht2
  have := A0.size
  linarith

/-! ## The node -/

/-- **Node: integer Stepanov systems on windows.** For every primitive `ψ` and `ε > 0`, the points `x` carrying a
multiplicity `m > 0` and an integer system at the cyclic level of `ψ` with the collapse (a), nonvanishing (b) and size (c)
at excess `m x^{1/2+ε}` have windows `[Y, Y^{3/2}]`. On the proof path it is the construction the auxiliary slot of N4 asks
for: divisibility by every counted prime below `x` to order about `m` times its weight, for a reason (the collapse mod
every prime at once), and a size from the construction (Siegel's bound), with `m` about `√x`. -/
theorem system_on_windows (ψ : PChar) (ε : ℝ) (hε : 0 < ε) : HasWindows {x | SystemAt ψ ε x} (3 / 2) := sorry

/-- `EveryCharacter` from the node. -/
theorem everyCharacter_levelZ : RH.AlpoClose.EveryCharacter := everyCharacter_of_systems system_on_windows

end RH.LevelZ

#print axioms RH.LevelZ.IntSystem.exists_siegel
#print axioms RH.LevelZ.IntSystem.levelAuxM
#print axioms RH.LevelZ.windowBound_of_systems
#print axioms RH.LevelZ.everyCharacter_of_systems
#print axioms RH.LevelZ.riemannHypothesis_of_systems
#print axioms RH.LevelZ.ofAux_collapse
#print axioms RH.LevelZ.ofAux_nonzero
#print axioms RH.LevelZ.ofAux_size
#print axioms RH.LevelZ.everyCharacter_levelZ
