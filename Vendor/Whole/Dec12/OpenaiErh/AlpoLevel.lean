-- Alpöge's cyclic level and its count `Gm`, as text from the record, so that the join can be stated against them here:
-- `plans_2026-11-20/alpo_skeleton/Skeleton.lean` lines 26–194 (namespace `RH.AlpoSkeleton`: `PChar`, `Gl`, `sumLamChi`,
-- `gChiL`, `Level`, `Level.Gm`, `Level.ofSub`, `Level.cyc`) and `plans_2026-11-20/gz_door/GzDoor.lean` lines 108–113
-- (namespace `RH.GzDoor`: `Sz`, `Gz`), unchanged; only the imports are Mathlib's (that skeleton's own imports need
-- LeanArchitect, which is not built in this checkout). Same namespaces and names as there, so the text can be diffed.
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.LSeries.Dirichlet

set_option autoImplicit false

noncomputable section

namespace RH.GzDoor

open scoped ArithmeticFunction

/-- `Σ_{n≤x} Λ(n)(x/n − 1)`. -/
def Sz (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (x / n - 1)

/-- **The Guinand–Weil sum** `Gz(x) = Σ_{n≤x} Λ(n)(x/n − 1) − x log x + (1 + γ)x`. On the proof path it is the quantity
whose one-sided growth the door turns into zero-freeness. -/
def Gz (x : ℝ) : ℝ := Sz x - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x

end RH.GzDoor

end

namespace RH.AlpoSkeleton

noncomputable section

/-! ## The primitive characters and the level -/

/-- A primitive Dirichlet character with its conductor. -/
structure PChar where
  N : ℕ
  [ne : NeZero N]
  χ : DirichletCharacter ℂ N
  prim : χ.IsPrimitive

attribute [instance] PChar.ne

namespace PChar

/-- The value at a natural number. -/
def val (ψ : PChar) (a : ℕ) : ℂ := ψ.χ (a : ZMod ψ.N)

/-- The trivial character of modulus 1. -/
def one : PChar := ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩

/-- The inverse character. -/
def inv (ψ : PChar) : PChar := ⟨ψ.N, ψ.χ⁻¹, (DirichletCharacter.conductor_inv ψ.χ).trans ψ.prim⟩

/-- The primitive character inducing `χ`. -/
def of {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : PChar :=
  @PChar.mk χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive

/-- The character takes real values. -/
def IsReal (ψ : PChar) : Prop := ∀ a : ZMod ψ.N, (ψ.χ a).im = 0

theorem mk_eq_of_changeLevel_eq {M d e : ℕ} [NeZero M] [NeZero d] [NeZero e] (χ : DirichletCharacter ℂ M)
    (ψ : DirichletCharacter ℂ d) (φ : DirichletCharacter ℂ e) (hd : d ∣ M) (he : e ∣ M) (hde : d = e)
    (hψ : DirichletCharacter.changeLevel hd ψ = χ) (hφ : DirichletCharacter.changeLevel he φ = χ)
    (p1 : ψ.IsPrimitive) (p2 : φ.IsPrimitive) : PChar.mk d ψ p1 = PChar.mk e φ p2 := by
  subst hde
  obtain rfl : ψ = φ := DirichletCharacter.changeLevel_injective hd (hψ.trans hφ.symm)
  rfl

theorem mk_eq_one {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (h : ψ.IsPrimitive) (he : d = 1) :
    PChar.mk d ψ h = PChar.one := by
  subst he
  obtain rfl := DirichletCharacter.level_one ψ
  rfl

/-- The primitive character inducing a primitive character is itself. -/
theorem of_self (ψ : PChar) : PChar.of ψ.χ = ψ := by
  obtain ⟨N, χ, prim⟩ := ψ
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact mk_eq_of_changeLevel_eq χ χ.primitiveCharacter χ χ.conductor_dvd_level dvd_rfl prim
    χ.changeLevel_primitiveCharacter (DirichletCharacter.changeLevel_self χ) _ _

/-- The trivial character of any modulus is induced by the trivial character of modulus 1. -/
theorem of_one (M : ℕ) [NeZero M] : PChar.of (1 : DirichletCharacter ℂ M) = PChar.one := by
  have : NeZero (1 : DirichletCharacter ℂ M).conductor := ⟨(1 : DirichletCharacter ℂ M).conductor_ne_zero⟩
  exact mk_eq_one _ _ DirichletCharacter.conductor_one

/-- Inducing commutes with inversion. -/
theorem of_inv {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) : PChar.of χ⁻¹ = (PChar.of χ).inv := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have : NeZero χ⁻¹.conductor := ⟨χ⁻¹.conductor_ne_zero⟩
  exact mk_eq_of_changeLevel_eq χ⁻¹ χ⁻¹.primitiveCharacter χ.primitiveCharacter⁻¹ χ⁻¹.conductor_dvd_level
    χ.conductor_dvd_level (DirichletCharacter.conductor_inv χ) χ⁻¹.changeLevel_primitiveCharacter
    (by rw [map_inv, DirichletCharacter.changeLevel_primitiveCharacter]) _ _

/-- A primitive character other than the trivial one of modulus 1 is nontrivial. -/
theorem chi_ne_one {ψ : PChar} (h : ψ ≠ PChar.one) : ψ.χ ≠ 1 := by
  intro h1
  apply h
  obtain ⟨N, χ, prim⟩ := ψ
  simp only at h1
  have hN : N = 1 := by
    rw [h1] at prim
    exact prim.symm.trans DirichletCharacter.conductor_one
  exact mk_eq_one χ prim hN

end PChar

/-- The value of the logarithmic derivative of `L(χ, s)` at `s = 1`. -/
noncomputable def logDerivativeAtOne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1

/-- `Σ_{n≤y} Λ(n) (y/n − 1)⁺ − y (log y − 1 − γ)`. -/
noncomputable def Gl (y : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * max (y / n - 1) 0) - y * (Real.log y - 1 - Real.eulerMascheroniConstant)

/-- `Σ_{n≤y} Λ(n) χ(n) (y/n − 1)⁺`. -/
noncomputable def sumLamChi {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod N) * ((max (y / n - 1) 0 : ℝ) : ℂ)

open Classical in
/-- The Riesz sum of a character with its main term: `Gl y` for the trivial character, else
`Σ_{n≤y} Λ(n) χ(n) (y/n − 1)⁺ + y L′(1, χ)/L(1, χ)`. -/
noncomputable def gChiL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  if χ = 1 then ((Gl y : ℝ) : ℂ) else sumLamChi χ y + (y : ℂ) * logDerivativeAtOne χ

/-- A finite set of primitive characters containing the trivial one and closed under inversion, with an optional
distinguished odd real character and an order `o`. -/
structure Level where
  KEPT : Finset PChar
  one_mem : PChar.one ∈ KEPT
  inv_mem : ∀ ψ ∈ KEPT, ψ.inv ∈ KEPT
  psK : Option PChar
  psK_spec : ∀ ψ, psK = some ψ → ψ ∈ KEPT ∧ ψ.χ.Odd ∧ ψ.IsReal
  o : ℕ

/-- `S` contains a window `[Y, Y^la]` beyond every point. -/
def HasWindows (S : Set ℝ) (la : ℝ) : Prop :=
  ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ ∀ x : ℝ, Y ≤ x → x ≤ Y ^ la → x ∈ S

theorem HasWindows.mono {S S' : Set ℝ} {la x0 : ℝ} (h : HasWindows S la) (hS : ∀ x ≥ x0, x ∈ S → x ∈ S') :
    HasWindows S' la := by
  intro y
  obtain ⟨Y, hyY, hY⟩ := h (max y x0)
  exact ⟨Y, (le_max_left _ _).trans hyY,
    fun x h1 h2 => hS x ((le_max_right _ _).trans (hyY.trans h1)) (hY x h1 h2)⟩

namespace Level

variable (Λ : Level)

/-- Every character of the level has `L(χ, s) ≠ 0` for `Re s > θ`. -/
def ZeroFreeAbove (θ : ℝ) : Prop := ∀ ψ ∈ Λ.KEPT, ∀ s : ℂ, θ < s.re → DirichletCharacter.LFunction ψ.χ s ≠ 0

open Classical in
/-- The nontrivial characters of the level. -/
noncomputable def Nt : Finset PChar := Λ.KEPT.erase PChar.one

open Classical in
/-- The weight: `1` at the distinguished character, else `(3o + 1)⁻¹`. -/
noncomputable def wt (ψ : PChar) : ℝ := if Λ.psK = some ψ then 1 else (3 * (Λ.o : ℝ) + 1)⁻¹

/-- `Gm(y) = Gz(y) + Σ_{χ nontrivial in the level} wt(χ) · Re gChi(χ, y)`. On the proof path it is the level's
one-sided quantity whose growth on windows gives zero-freeness of every character of the level. -/
noncomputable def Gm (y : ℝ) : ℝ := RH.GzDoor.Gz y + ∑ ψ ∈ Λ.Nt, Λ.wt ψ * (gChiL ψ.χ y).re

/-- Windowed Landau at exponent `la`: if `{x | Gm x ≤ x^θ}` has windows `[Y, Y^la]`, the level is zero-free above `θ`. -/
def FormBAt (la : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → HasWindows {x | Λ.Gm x ≤ x ^ θ} la → Λ.ZeroFreeAbove θ

end Level

open Classical in
/-- The level of the primitive characters inducing the members of a subgroup of characters modulo `M`. -/
noncomputable def Level.ofSub {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M)) : Level where
  KEPT := (Finset.univ.filter fun χ : DirichletCharacter ℂ M => χ ∈ Ξ).image PChar.of
  one_mem := Finset.mem_image.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, Ξ.one_mem⟩, PChar.of_one M⟩
  inv_mem := by
    intro ψ h
    obtain ⟨χ, h1, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2
      ⟨χ⁻¹, Finset.mem_filter.2 ⟨Finset.mem_univ _, Ξ.inv_mem (Finset.mem_filter.1 h1).2⟩, PChar.of_inv χ⟩
  psK := none
  psK_spec := fun _ h => by cases h
  o := Nat.card Ξ

/-- The cyclic level of a primitive character: the characters inducing the powers of `ψ`. On the proof path it is the
level at which each primitive character is proved zero-free. -/
noncomputable def Level.cyc (ψ : PChar) : Level := Level.ofSub (Subgroup.zpowers ψ.χ)

theorem Level.mem_cyc (ψ : PChar) : ψ ∈ (Level.cyc ψ).KEPT := by
  classical
  exact Finset.mem_image.2 ⟨ψ.χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subgroup.mem_zpowers _⟩, ψ.of_self⟩

theorem Level.wt_cyc (ψ φ : PChar) : (Level.cyc ψ).wt φ = (3 * ((Level.cyc ψ).o : ℝ) + 1)⁻¹ := by
  simp [Level.wt, Level.cyc, Level.ofSub]


end

end RH.AlpoSkeleton
