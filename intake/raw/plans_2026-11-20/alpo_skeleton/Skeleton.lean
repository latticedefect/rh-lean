import FamilyUpper
import StepanovWindows
import Vendor.Whole.Nov20.AlpoClose
import Vendor.Whole.Nov20.StepanovM5
import FamilyJoin
import WindowedLandau
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# AlpoSkeleton — the outside tree's chain from `RiemannHypothesis` down, on Mathlib's objects and ours

Top down: `riemannHypothesis` (N0) from `everyCharacter` (N1) by the sealed `AlpoClose` door; N1 from `zeroFreeAll` (N2,
every primitive character zero-free right of ½) by `imprimitive` (N1b, proved here); N2 from the windowed Landau step on
the strip `½ < θ < Re s < 1` at the cyclic level of a primitive character (N3, `formB_strip_cyc`; the outside tree's
statement `FormBCyc` contains it; proved from `RH.WindowedLandau.lFunction_ne_zero_of_windows`) and the bound on windows
(N4); N4 from the Stepanov-type count at the level (N4s) by `RH.StepanovWindows.size_bound`, and N4s from N4 by explicit
witnesses (`windowBound_iff_stepanov`). The nodes proved by `sorry` are `stepanov_on_windows` (N4s) and `pairEx` (N4b, the
twists' square-root bound, which no door here applies). Doors from our record: N2 from a bound at all large `x`
(`RH.FamilyUpper`, no windowed step); N4 from auxiliary integers at the level (`windowBound_of_levelAux`); N4s at the real
coins `χ₋₄`, `χ₋₃` from `Gz`, the Brandt level count and the other coin's tails (`stepanovOnWindows_coin4_of_nodes`,
`stepanovOnWindows_coin3_of_nodes`).
-/

set_option autoImplicit false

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

/-! ## N0, N1, N1b, N2 -/

/-- Every primitive Dirichlet character's `L`-function has no zero on `Re s > ½`. On the proof path it is the statement
the level engine proves; `imprimitive` lifts it to every character. -/
def ZeroFreeAll : Prop := ∀ ψ : PChar, ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction ψ.χ s ≠ 0

/-- An Euler factor `1 − χ(p) p^{−s}` with `|χ(p)| ≤ 1` is nonzero for `Re s > 0`. -/
theorem euler_factor_ne_zero {M : ℕ} (ψ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) {p : ℕ} (hp : p.Prime) :
    1 - ψ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have key : ψ p * (p : ℂ) ^ (-s) = 1 := by linear_combination -h0
  have h1 : ‖ψ (p : ZMod M)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
  have h2 : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have : ‖ψ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖ψ (p : ZMod M)‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := by gcongr
      _ < 1 := by simpa using h2
  rw [key, norm_one] at this
  exact lt_irrefl _ this

/-- **N1b.** Zero-freeness of the primitive characters gives it for every character, except the pole of a trivial
character at `s = 1`. On the proof path it lifts N2 to `EveryCharacter`, through `L(χ) = L(χ*) · Π_{p | N} (1 − χ*(p) p^{−s})`. -/
theorem imprimitive (h : ZeroFreeAll) : RH.AlpoClose.EveryCharacter := by
  intro N _ χ s hs hχs
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hL : DirichletCharacter.LFunction χ.primitiveCharacter s ≠ 0 := h (PChar.of χ) s hs
  have hχ' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    rcases hχs with hχ | hs1
    · left
      intro h1
      apply hχ
      rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
    · exact Or.inr hs1
  have hrw := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hχ'
  rw [χ.changeLevel_primitiveCharacter] at hrw
  rw [hrw]
  exact mul_ne_zero hL (Finset.prod_ne_zero_iff.mpr fun p hp =>
    euler_factor_ne_zero _ (by linarith) (Nat.prime_of_mem_primeFactors hp))

/-- **N3 as the outside tree states it.** Windowed Landau at the cyclic level of every primitive character, windows
`[Y, Y^{3/2}]`, for every `0 < θ < 1`. For `θ < ½` its conclusion fails at the trivial character, so there it asserts
that `{x | Gm x ≤ x^θ}` has no windows. On the proof path only its strip part `FormBStrip` is used. -/
def FormBCyc : Prop := ∀ ψ : PChar, (Level.cyc ψ).FormBAt (3 / 2)

namespace Level

variable (Λ : Level)

/-- Windowed Landau on the strip: for `½ < θ < 1`, if `{x | Gm x ≤ x^θ}` has windows `[Y, Y^la]`, no character of the
level vanishes on `θ < Re s < 1`. On the proof path it is the part of the windowed Landau step that `zeroFreeAll_of_windows`
uses; `Re s ≥ 1` is Mathlib's nonvanishing. -/
def FormBStrip (la : ℝ) : Prop :=
  ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → HasWindows {x | Λ.Gm x ≤ x ^ θ} la →
    ∀ ψ ∈ Λ.KEPT, ∀ s : ℂ, θ < s.re → s.re < 1 → DirichletCharacter.LFunction ψ.χ s ≠ 0

variable {Λ}

/-- The outside tree's windowed Landau step contains the strip statement. -/
theorem FormBAt.strip {la : ℝ} (h : Λ.FormBAt la) : Λ.FormBStrip la :=
  fun θ h1 h2 hW ψ hψ s hs _ => h θ (by linarith) h2 hW ψ hψ s hs

end Level

/-- `FormBCyc` gives the strip statement at every cyclic level. -/
theorem formBStrip_of_formBCyc (h : FormBCyc) (ψ : PChar) : (Level.cyc ψ).FormBStrip (3 / 2) := (h ψ).strip

/-- A primitive character's `L`-function has no zero on `Re s ≥ 1` (Mathlib), the pole of `ζ` included, since
`ζ(1)` is Mathlib's finite value `≠ 0`. -/
theorem PChar.ne_zero_of_one_le_re (ψ : PChar) {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction ψ.χ s ≠ 0 := by
  by_cases h1 : ψ = PChar.one
  · subst h1
    show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0
    by_cases hs1 : s = 1
    · subst hs1
      rw [DirichletCharacter.LFunction_modOne_eq]
      exact riemannZeta_one_ne_zero
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl (PChar.chi_ne_one h1)) hs

/-- For a nontrivial character and `x ≥ 0`, `gChiL` is our `RH.FamilyDoor.gChi`. -/
theorem gChiL_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    gChiL χ x = RH.FamilyDoor.gChi χ x := by
  classical
  simp only [gChiL, if_neg hχ, RH.FamilyDoor.gChi, RH.FamilyDoor.Schi, sumLamChi, logDerivativeAtOne]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
  have hkx : (k : ℝ) ≤ x := (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2).trans (Nat.floor_le hx)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have : max (x / k - 1) 0 = x / k - 1 := max_eq_left (sub_nonneg.2 ((one_le_div hk0).2 hkx))
  rw [this]

/-- `2(3o + 1) · Gm` at the cyclic level is our family sum `RH.FamilyDoor.Gm` over its nontrivial characters with
`a₀ = 6o + 2` and every `aᵢ = 1`. -/
theorem famGm_eq (ψ : PChar) {x : ℝ} (hx : 0 ≤ x) :
    RH.FamilyDoor.Gm (N := fun i : (Level.cyc ψ).Nt => i.1.N) (fun i => i.1.χ) (6 * (Level.cyc ψ).o + 2) (fun _ => 1) x
      = (6 * ((Level.cyc ψ).o : ℝ) + 2) * (Level.cyc ψ).Gm x := by
  classical
  set Λ := Level.cyc ψ
  have hne : ∀ φ ∈ Λ.Nt, φ.χ ≠ 1 := fun φ hφ => PChar.chi_ne_one (Finset.ne_of_mem_erase hφ)
  have ho : (0 : ℝ) < 3 * (Λ.o : ℝ) + 1 := by positivity
  unfold RH.FamilyDoor.Gm Level.Gm
  rw [Finset.sum_coe_sort Λ.Nt (fun φ : PChar => ((1 : ℕ) : ℝ) * (2 * (RH.FamilyDoor.gChi φ.χ x).re)), mul_add,
    Finset.mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [Level.wt_cyc, gChiL_eq _ (hne φ hφ) hx]
  field_simp
  ring

/-- **N3 (strip).** Windowed Landau on the strip at the cyclic level of a primitive character, windows `[Y, Y^{3/2}]`:
for `½ < θ < 1`, if `{x | Gm x ≤ x^θ}` has such windows, no character of the level vanishes on `θ < Re s < 1`. On the
proof path it turns the bound on windows into zero-freeness. -/
theorem formB_strip_cyc (ψ : PChar) : (Level.cyc ψ).FormBStrip (3 / 2) := by
  classical
  intro θ hθ hθ1 hW φ hφ s hs hs1
  set Λ := Level.cyc ψ
  have hne : ∀ i : Λ.Nt, i.1.χ ≠ 1 := fun i => PChar.chi_ne_one (Finset.ne_of_mem_erase i.2)
  have hwin : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ (1 + 1 / 2 : ℝ)),
      RH.FamilyDoor.Gm (N := fun i : Λ.Nt => i.1.N) (fun i => i.1.χ) (6 * Λ.o + 2) (fun _ => 1) y
        ≤ (6 * (Λ.o : ℝ) + 2) * y ^ θ := by
    intro Y₀
    obtain ⟨Y, hY, hY'⟩ := hW (max Y₀ 0)
    refine ⟨Y, (le_max_left _ _).trans hY, fun y hy => ?_⟩
    have hy0 : 0 ≤ y := (le_max_right _ _).trans (hY.trans hy.1)
    have hy2 : y ≤ Y ^ ((3 : ℝ) / 2) := by
      have h2 := hy.2
      rwa [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h2
    have hb : Λ.Gm y ≤ y ^ θ := hY' y hy.1 hy2
    rw [famGm_eq ψ hy0]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  obtain ⟨hζ, hL⟩ := RH.WindowedLandau.lFunction_ne_zero_of_windows (N := fun i : Λ.Nt => i.1.N)
    (χ := fun i => i.1.χ) (6 * Λ.o + 2) (fun _ => 1) hne (by linarith) hθ1 (by norm_num) hwin
  by_cases h1 : φ = PChar.one
  · subst h1
    show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hζ (by omega) s hs fun h => by rw [h] at hs1; norm_num at hs1
  · exact hL ⟨φ, Finset.mem_erase.2 ⟨h1, hφ⟩⟩ one_ne_zero s hs

/-- The bound on windows: at the cyclic level of every primitive character and for every `θ > ½`, `{x | Gm x ≤ x^θ}` has
windows `[Y, Y^{3/2}]`. On the proof path it is the input of the windowed Landau step. -/
def WindowBound : Prop :=
  ∀ ψ : PChar, ∀ θ : ℝ, 1 / 2 < θ → HasWindows {x | (Level.cyc ψ).Gm x ≤ x ^ θ} (3 / 2)

/-- **N2 from N3 and N4.** At `Re s > ½` take `θ = ½ + min(Re s − ½, ½)/2`; the windows at `θ` and the windowed Landau
step give `L(ψ, s) ≠ 0`. On the proof path it is the outside tree's `level_of_tiedWin` at the cyclic level. -/
theorem zeroFreeAll_of_windows (hB : ∀ ψ : PChar, (Level.cyc ψ).FormBStrip (3 / 2)) (hW : WindowBound) :
    ZeroFreeAll := by
  intro ψ s hs
  rcases le_or_gt 1 s.re with h1 | h1
  · exact ψ.ne_zero_of_one_le_re h1
  have hm1 : min (s.re - 1 / 2) (1 / 2) ≤ s.re - 1 / 2 := min_le_left _ _
  have hm2 : min (s.re - 1 / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hm0 : 0 < min (s.re - 1 / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  exact hB ψ (1 / 2 + min (s.re - 1 / 2) (1 / 2) / 2) (by linarith) (by linarith)
    (hW ψ _ (by linarith)) ψ (Level.mem_cyc ψ) s (by linarith) h1

/-! ## N4 from the Stepanov count (N4s) -/

/-- The Stepanov-type count at a point `x` for a quantity `G`: sizes in the size windows, a correction `S` of at most
`4 o x^{1/2+ε}` (the twisted characters' term), and `nT · m · b · (nT2/n)/2 · ((G − S) − 4 x^{1/2+ε}) ≤ Err + 2 nT m b/x`.
On the proof path it is the inequality that forces `G ≤ x^{1/2+(C+4)ε}`. -/
def StepanovAt (o : ℕ) (C ε x G : ℝ) : Prop :=
  ∃ (n nT nT2 m : ℕ) (b k aE Err S : ℝ), RH.StepanovWindows.SizeWindows C ε x n nT nT2 m b k aE Err ∧
    S ≤ 4 * o * x ^ ((1 : ℝ) / 2 + ε) ∧
    (nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2) * ((G - S) - 4 * x ^ ((1 : ℝ) / 2 + ε)) ≤ Err + 2 * (nT : ℝ) * m * b / x

/-- **N4s.** For every primitive `ψ` there are `C` and `ε₁ > 0` such that for every `ε < ε₁` the points where the
Stepanov count holds for the cyclic level's `Gm` have windows `[Y, Y^{3/2}]`. On the proof path it is the arithmetic
input of the bound on windows: the existence of the auxiliary data with `ASK − MAIN ≤ Err` at multiplicity about `√x`. -/
theorem stepanov_on_windows (ψ : PChar) : ∃ C ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    HasWindows {x | StepanovAt (Level.cyc ψ).o C ε x ((Level.cyc ψ).Gm x)} (3 / 2) := sorry

/-- The Stepanov count forces `G ≤ x^{1/2+(C+4)ε}` once `x^ε ≥ 1 + 4o`. On the proof path it is the outside tree's
`core_gm` closing step, by our `RH.StepanovWindows.size_bound`. -/
theorem le_of_stepanovAt {o : ℕ} {C ε x G : ℝ} (h : StepanovAt o C ε x G) (hbig : 1 + 4 * (o : ℝ) ≤ x ^ ε) :
    G ≤ x ^ ((1 : ℝ) / 2 + (C + 4) * ε) := by
  obtain ⟨n, nT, nT2, m, b, k, aE, Err, S, hW, hS, hT⟩ := h
  have hb := RH.StepanovWindows.size_bound C ε x n nT nT2 m b k aE Err (G - S) hW hT
  obtain ⟨hx3, hε, hC, -⟩ := hW
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have e1 : x ^ ((1 : ℝ) / 2 + ε) ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
  have e2 : x ^ ((1 : ℝ) / 2 + (C + 4) * ε) = x ^ ε * x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hp : 0 ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := (Real.rpow_pos_of_pos hx0 _).le
  have ho : (0 : ℝ) ≤ o := Nat.cast_nonneg _
  rw [e2]
  nlinarith

/-- **N4 from N4s.** The Stepanov count on windows gives the bound on windows. On the proof path it is the outside tree's
`level_gm_le_on_family_scales` with the windows of `zeroFreeAll_of_topG`, closed by our Stepanov size bound. -/
theorem windowBound_of_stepanov (h : ∀ ψ : PChar, ∃ C ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    HasWindows {x | StepanovAt (Level.cyc ψ).o C ε x ((Level.cyc ψ).Gm x)} (3 / 2)) : WindowBound := by
  intro ψ θ hθ
  obtain ⟨C, ε₁, hε₁, hC⟩ := h ψ
  set o := (Level.cyc ψ).o
  have hp : 0 < |C| + 4 := by positivity
  set ε : ℝ := min (ε₁ / 2) ((θ - 1 / 2) / (|C| + 4)) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (div_pos (by linarith) hp)
  have hεε₁ : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hCε : (C + 4) * ε ≤ θ - 1 / 2 := by
    have a2 : ε ≤ (θ - 1 / 2) / (|C| + 4) := min_le_right _ _
    rw [le_div_iff₀ hp] at a2
    nlinarith [le_abs_self C]
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hε).eventually_ge_atTop (1 + 4 * (o : ℝ)))
  refine (hC ε hε hεε₁).mono (x0 := max x3 1) fun x hx hS => ?_
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  exact (le_of_stepanovAt hS (hx3 x (le_of_max_le_left hx))).trans
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))

/-- **N4.** The bound on windows, from N4s. -/
theorem windowBound : WindowBound := windowBound_of_stepanov stepanov_on_windows

/-- **N2.** Every primitive character is zero-free right of ½. -/
theorem zeroFreeAll : ZeroFreeAll := zeroFreeAll_of_windows formB_strip_cyc windowBound

/-- **N1.** `EveryCharacter`. -/
theorem everyCharacter : RH.AlpoClose.EveryCharacter := imprimitive zeroFreeAll

/-- **N0.** Mathlib's Riemann hypothesis, by the sealed `AlpoClose` door. -/
theorem riemannHypothesis : RiemannHypothesis := RH.AlpoClose.riemannHypothesis_of_everyCharacter everyCharacter

/-- **N0′.** The live path's open statement at every `n ≥ 3`, by the sealed `AlpoClose` door. -/
theorem widen_core_ge_three (n : ℕ) (hn : 3 ≤ n) (hpf : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.AlpoClose.widen_core_ge_three_of_everyCharacter everyCharacter n hn hpf

/-! ## N4b: the twists' square-root bound -/

/-- `χ` is primitive and agrees with `f` on the integers prime to `M`. -/
def Induces {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℕ → ℂ) (M : ℕ) : Prop :=
  χ.IsPrimitive ∧ ∀ a : ℕ, a.Coprime M → χ (a : ZMod N) = f a

/-- The twist `ξ(a) · (a|q)^i · (a|d)^j`. -/
def tw (ξ : ℕ → ℂ) (q d : ℕ) (i j : Fin 2) (a : ℕ) : ℂ :=
  ξ a * ((jacobiSym (a : ℤ) q : ℤ) : ℂ) ^ (i : ℕ) * ((jacobiSym (a : ℤ) d : ℤ) : ℂ) ^ (j : ℕ)

/-- `L(χ, s) ≠ 0` on `Re s > 1 − 1/400`, `|Im s| ≤ Q`. -/
def ZeroBox (Q : ℝ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 1 - 1 / 400 < s.re → |s.im| ≤ Q → DirichletCharacter.LFunction χ s ≠ 0

/-- The box height `8M e^{Y^{ε/5}} (e^{Y^{ε/5} log² Y})^j`. -/
noncomputable def height (M : ℕ) (eps Y : ℝ) (j : Fin 2) : ℝ :=
  8 * M * Real.exp (Y ^ (eps / 5)) * Real.exp (Y ^ (eps / 5) * Real.log Y ^ 2) ^ (j : ℕ)

/-- The auxiliary primes: `q ≡ 3 (8)`, `d ≡ 7 (16)`, `log q ≈ Y^{ε/5}`, `log d ≈ Y^{ε/5} log² Y`, `q | d + 1`, and every odd
prime up to `Y^{ε/5}` divides `d + 1`. -/
structure WinPair (eps Y : ℝ) (q d : ℕ) : Prop where
  q_prime : q.Prime
  q_mod : q % 8 = 3
  q_lo : Y ^ (eps / 5) / 2 < Real.log q
  q_up : Real.log q ≤ Y ^ (eps / 5)
  d_prime : d.Prime
  d_mod : d % 16 = 7
  d_lo : Y ^ (eps / 5) * Real.log Y ^ 2 / 2 < Real.log d
  d_up : Real.log d ≤ Y ^ (eps / 5) * Real.log Y ^ 2
  d_q : q ∣ d + 1
  d_small : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℝ) ≤ Y ^ (eps / 5) → p ∣ d + 1

/-- A good pair: every nontrivial twist by `(·|q)^i (·|d)^j` of a character mod `M` has `‖gChi χ y‖ ≤ y^{1/2+ε/2}` and
`‖L′/L(1, χ)‖ ≤ 4 log y` on `[Y, X]`, and the real twists have a zero-free box. -/
structure PairGood (M : ℕ) (eps Y X : ℝ) (q d : ℕ) : Prop where
  pair : WinPair eps Y q d
  coprime : Nat.Coprime M (q * d)
  bounds : ∀ (ξ : DirichletCharacter ℂ M) (i j : Fin 2), (i ≠ 0 ∨ j ≠ 0) →
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), Induces χ (tw (fun a => ξ (a : ZMod M)) q d i j) (2 * M * q * d) →
      ∀ y : ℝ, Y ≤ y → y ≤ X → ‖gChiL χ y‖ ≤ y ^ ((1 : ℝ) / 2 + eps / 2) ∧ ‖logDerivativeAtOne χ‖ ≤ 4 * Real.log y
  boxes : ∀ ρ : PChar, ρ.IsReal → ρ.N ∣ 8 * M → ∀ i j : Fin 2, (i ≠ 0 ∨ j ≠ 0) →
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), Induces χ (tw ρ.val q d i j) (2 * M * q * d) →
      ZeroBox (height M eps Y j) χ

/-- For every modulus `M`, small `ε` and `A ≥ 1`, every large `Y` has a good pair for the range `[Y, Y^A]`. -/
def PairEx : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ eps A : ℝ, 0 < eps → eps < 1 / 52 → 1 ≤ A →
    ∃ Y1 : ℝ, ∀ Y ≥ Y1, ∃ q d : ℕ, PairGood M eps Y (Y ^ A) q d

/-- **N4b.** Good pairs exist. On the proof path it is the square-root bound for the auxiliary
twists that the bound on windows uses through the host's bounded characters. -/
theorem pairEx : PairEx := sorry

/-! ## Our door: N2 from a bound at all large `x`, with no windowed Landau step -/

/-- At every cyclic level and every `ε > 0`, `Gm(x) ≤ C x^{1/2+ε}` for all large `x`. On the proof path it is the input
our family door from above needs in place of N3 and N4. -/
def AllLargeBound : Prop :=
  ∀ ψ : PChar, ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → (Level.cyc ψ).Gm x ≤ C * x ^ (1 / 2 + ε)

/-- **Door: N2 from the bound at all large `x`.** By our `RH.FamilyUpper.riemannHypothesis_of_Gm_upper` applied to
`2(3o + 1) · Gm` at each cyclic level. On the proof path it replaces N3 and N4 by `AllLargeBound`. -/
theorem zeroFreeAll_of_allLarge (h : AllLargeBound) : ZeroFreeAll := by
  intro ψ s hs
  classical
  set Λ := Level.cyc ψ
  have hne : ∀ i : Λ.Nt, i.1.χ ≠ 1 := fun i => PChar.chi_ne_one (Finset.ne_of_mem_erase i.2)
  obtain ⟨hRH, hL⟩ := RH.FamilyUpper.riemannHypothesis_of_Gm_upper (N := fun i : Λ.Nt => i.1.N)
    (χ := fun i => i.1.χ) (6 * Λ.o + 2) (fun _ => 1) hne (by omega) (fun ε hε => by
      obtain ⟨C, X0, hC⟩ := h ψ ε hε
      refine ⟨(6 * (Λ.o : ℝ) + 2) * C, max X0 0, fun x hx => ?_⟩
      rw [famGm_eq ψ (le_of_max_le_right hx), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC x (le_of_max_le_left hx)) (by positivity))
  by_cases h1 : ψ = PChar.one
  · subst h1
    show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0
    rw [DirichletCharacter.LFunction_modOne_eq]
    by_cases hs1 : s = 1
    · subst hs1; exact riemannZeta_one_ne_zero
    · exact RH.FamilyDoor.riemannZeta_ne_zero_of_rh hRH hs hs1
  · exact hL ⟨ψ, Finset.mem_erase.2 ⟨h1, Level.mem_cyc ψ⟩⟩ one_ne_zero s hs

/-- **Our route to RH:** `AllLargeBound` gives Mathlib's Riemann hypothesis. -/
theorem riemannHypothesis_of_allLarge (h : AllLargeBound) : RiemannHypothesis :=
  RH.AlpoClose.riemannHypothesis_of_everyCharacter (imprimitive (zeroFreeAll_of_allLarge h))

/-- The bound at all large `x` gives the bound on windows. -/
theorem windowBound_of_allLarge (h : AllLargeBound) : WindowBound := by
  intro ψ θ hθ
  obtain ⟨C, X0, hC⟩ := h ψ ((θ - 1 / 2) / 2) (by linarith)
  have hδ : 0 < (θ - 1 / 2) / 2 := by linarith
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop hδ).eventually_ge_atTop (max C 0))
  intro y
  refine ⟨max y (max X0 (max x3 1)), le_max_left _ _, fun x hx _ => ?_⟩
  have hxX0 : X0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx0 : 0 < x := by linarith
  have e : x ^ θ = x ^ ((θ - 1 / 2) / 2) * x ^ (1 / 2 + (θ - 1 / 2) / 2) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hp : 0 ≤ x ^ (1 / 2 + (θ - 1 / 2) / 2) := (Real.rpow_pos_of_pos hx0 _).le
  show (Level.cyc ψ).Gm x ≤ x ^ θ
  rw [e]
  calc (Level.cyc ψ).Gm x ≤ C * x ^ (1 / 2 + (θ - 1 / 2) / 2) := hC x hxX0
    _ ≤ max C 0 * x ^ (1 / 2 + (θ - 1 / 2) / 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hx3 x hx3') hp

/-! ## N4s: the Stepanov count is the bound (explicit witnesses, with a hook for the multiplicity) -/

/-- The multiplicity window of the size windows, `x^{1/2−ε} ≤ m ≤ x^{1/2+ε/2}`. On the proof path it is the hook where a
constructed multiplicity (a cyclic code's, an auxiliary's) is plugged into `stepanovAt_of_le_mult`. -/
def MultWindow (ε x : ℝ) (m : ℕ) : Prop := x ^ ((1 : ℝ) / 2 - ε) ≤ m ∧ (m : ℝ) ≤ x ^ ((1 : ℝ) / 2 + ε / 2)

/-- **The Stepanov count from the bound, at a given multiplicity.** For any `m` in the multiplicity window, the witnesses
`n = nT = nT2 = ⌈x m⌉`, `b = 1`, `k = x m`, `aE = Err = 0`, `S = 4 o x^{1/2+ε}` satisfy the size windows, and the count
inequality is then `G ≤ 4(o + 1) x^{1/2+ε} + 4/x`; so `G ≤ 4(o + 1) x^{1/2+ε}` gives `StepanovAt`. On the proof path it shows
that the count carries no content beyond the bound on `G`: N4s is N4 (`windowBound_iff_stepanov`). -/
theorem stepanovAt_of_le_mult {o : ℕ} {C ε x G : ℝ} (m : ℕ) (hm : MultWindow ε x m) (hC : 0 ≤ C) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hx : 3 ≤ x) (hbig : 26 ≤ x ^ (3 * ε / 8))
    (hG : G ≤ 4 * o * x ^ ((1 : ℝ) / 2 + ε) + 4 * x ^ ((1 : ℝ) / 2 + ε)) : StepanovAt o C ε x G := by
  obtain ⟨hm1, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hu1 : 1 ≤ x ^ ((1 : ℝ) / 2 - ε) := Real.one_le_rpow hx1 (by linarith)
  have hmR : (1 : ℝ) ≤ m := hu1.trans hm1
  set n : ℕ := ⌈x * m⌉₊ with hn
  have hn1 : x * m ≤ n := Nat.le_ceil _
  have hnR : (1 : ℝ) ≤ n := by nlinarith
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := (Real.rpow_pos_of_pos hx0 _).le
  refine ⟨n, n, n, m, 1, x * m, 0, 0, 4 * o * x ^ ((1 : ℝ) / 2 + ε),
    ⟨hx, hε, hC, hn0, one_pos, le_rfl, by positivity, ?_, ?_, le_rfl, hm1, hm2, le_rfl, ?_, ?_, hbig⟩, le_rfl, ?_⟩
  · have : x ^ (-(ε / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    nlinarith
  · rw [div_self (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  · nlinarith
  · positivity
  · rw [div_self (by positivity)]
    have hA : G - 4 * o * x ^ ((1 : ℝ) / 2 + ε) - 4 * x ^ ((1 : ℝ) / 2 + ε) ≤ 0 := by linarith
    have h1 : (n : ℝ) * m * 1 * (1 / 2) * (G - 4 * o * x ^ ((1 : ℝ) / 2 + ε) - 4 * x ^ ((1 : ℝ) / 2 + ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hA
    have h2 : 0 ≤ 2 * (n : ℝ) * m * 1 / x := by positivity
    linarith

/-- A multiplicity in the window exists once `x^{3ε/8} ≥ 26`, `ε ≤ ½`, `x ≥ 1`: `m = ⌈x^{1/2−ε}⌉`. -/
theorem exists_multWindow {ε x : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hx1 : 1 ≤ x) (hbig : 26 ≤ x ^ (3 * ε / 8)) :
    ∃ m : ℕ, MultWindow ε x m := by
  have hx0 : 0 < x := by linarith
  have hu1 : 1 ≤ x ^ ((1 : ℝ) / 2 - ε) := Real.one_le_rpow hx1 (by linarith)
  refine ⟨⌈x ^ ((1 : ℝ) / 2 - ε)⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ x ^ ((1 : ℝ) / 2 - ε) by linarith)
  have h32 : 26 ≤ x ^ (3 * ε / 2) := hbig.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hs : x ^ ((1 : ℝ) / 2 + ε / 2) = x ^ ((1 : ℝ) / 2 - ε) * x ^ (3 * ε / 2) := by
    rw [← Real.rpow_add hx0]; ring_nf
  rw [hs]
  nlinarith

/-- `stepanovAt_of_le_mult` with the multiplicity `⌈x^{1/2−ε}⌉`. -/
theorem stepanovAt_of_le {o : ℕ} {C ε x G : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hx : 3 ≤ x)
    (hbig : 26 ≤ x ^ (3 * ε / 8))
    (hG : G ≤ 4 * o * x ^ ((1 : ℝ) / 2 + ε) + 4 * x ^ ((1 : ℝ) / 2 + ε)) : StepanovAt o C ε x G := by
  obtain ⟨m, hm⟩ := exists_multWindow hε hε2 (by linarith) hbig
  exact stepanovAt_of_le_mult m hm hC hε hε2 hx hbig hG

/-- The statement of N4s at one primitive character. -/
def StepanovOnWindows (ψ : PChar) : Prop :=
  ∃ C ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    HasWindows {x | StepanovAt (Level.cyc ψ).o C ε x ((Level.cyc ψ).Gm x)} (3 / 2)

/-- **N4s at `ψ` from a bound on windows at `ψ`.** If for every small `ε > 0` the points with
`Gm x ≤ 4(o + 1) x^{1/2+ε}` have windows `[Y, Y^{3/2}]`, the Stepanov count holds on windows (`C = 0`, `ε₁ = ½`). -/
theorem stepanovOnWindows_of_le (ψ : PChar) (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    HasWindows {x | (Level.cyc ψ).Gm x ≤ 4 * (Level.cyc ψ).o * x ^ ((1 : ℝ) / 2 + ε)
      + 4 * x ^ ((1 : ℝ) / 2 + ε)} (3 / 2)) : StepanovOnWindows ψ := by
  refine ⟨0, 1 / 2, by norm_num, fun ε hε hε1 => ?_⟩
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 3 * ε / 8)).eventually_ge_atTop 26)
  refine (h ε hε hε1).mono (x0 := max x3 3) fun x hx hS => ?_
  exact stepanovAt_of_le le_rfl hε hε1.le (le_of_max_le_right hx) (hx3 x (le_of_max_le_left hx)) hS

/-- **N4s from N4.** The bound on windows gives the Stepanov count on windows. -/
theorem stepanov_on_windows_of_windowBound (h : WindowBound) (ψ : PChar) : StepanovOnWindows ψ :=
  stepanovOnWindows_of_le ψ fun ε hε _ => (h ψ (1 / 2 + ε) (by linarith)).mono (x0 := 0) fun x hx hS => by
    have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
    have ho : (0 : ℝ) ≤ (Level.cyc ψ).o := Nat.cast_nonneg _
    have : (Level.cyc ψ).Gm x ≤ x ^ ((1 : ℝ) / 2 + ε) := hS
    show (Level.cyc ψ).Gm x ≤ _
    nlinarith

/-- **N4s is N4.** -/
theorem windowBound_iff_stepanov : WindowBound ↔ ∀ ψ : PChar, StepanovOnWindows ψ :=
  ⟨stepanov_on_windows_of_windowBound, windowBound_of_stepanov⟩

/-- **N1 from N4s alone.** The Stepanov count on windows at the cyclic level of every primitive character gives
`EveryCharacter`, through the windowed Landau step `formB_strip_cyc` and `windowBound_of_stepanov`. On the proof path
`EveryCharacter` is the GRH root's statement, so this is that root from one open input. -/
theorem everyCharacter_of_stepanov (h : ∀ ψ : PChar, StepanovOnWindows ψ) : RH.AlpoClose.EveryCharacter :=
  imprimitive (zeroFreeAll_of_windows formB_strip_cyc (windowBound_of_stepanov h))

/-! ## N4s at a real coin, from the Brandt side -/

/-- A Dirichlet character with values `0, ±1` at the naturals has square `1`. -/
theorem sq_eq_one_of_values {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, χ n = (c n : ℂ)) (h3 : ∀ n, c n = 0 ∨ c n = 1 ∨ c n = -1) : χ ^ 2 = 1 := by
  refine MulChar.ext fun u => ?_
  rw [MulChar.pow_apply' χ two_ne_zero, MulChar.one_apply_coe]
  have hu : (u : ZMod M) = ((u : ZMod M).val : ℕ) := (ZMod.natCast_zmod_val _).symm
  have hne : χ u ≠ 0 := MulChar.apply_ne_zero_iff.2 u.isUnit
  rw [hu] at hne ⊢
  rw [hc] at hne ⊢
  rcases h3 ((u : ZMod M).val) with h | h | h <;> rw [h] at hne ⊢ <;> simp_all

/-- At a real coin (`ψ² = 1`, `ψ` not the trivial character) the cyclic level is `{1, ψ}` and `o = 2`. -/
theorem Level.cyc_of_sq (ψ : PChar) (hsq : ψ.χ ^ 2 = 1) (h1 : ψ ≠ PChar.one) :
    (Level.cyc ψ).Nt = {ψ} ∧ (Level.cyc ψ).o = 2 := by
  classical
  have hne : ψ.χ ≠ 1 := PChar.chi_ne_one h1
  have hord : orderOf ψ.χ = 2 := orderOf_eq_prime hsq hne
  refine ⟨?_, ?_⟩
  · ext φ
    simp only [Level.Nt, Level.cyc, Level.ofSub, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hφ1, χ, hχ, rfl⟩
      rw [mem_zpowers_iff_mem_range_orderOf, hord] at hχ
      simp only [Finset.mem_image, Finset.mem_range] at hχ
      obtain ⟨k, hk, rfl⟩ := hχ
      interval_cases k
      · exact absurd (by rw [pow_zero, PChar.of_one]) hφ1
      · rw [pow_one, PChar.of_self]
    · intro hφ
      rw [hφ]
      exact ⟨h1, ψ.χ, Subgroup.mem_zpowers _, ψ.of_self⟩
  · show Nat.card (Subgroup.zpowers ψ.χ) = 2
    rw [Nat.card_zpowers, hord]

/-- **The cyclic level of a real coin.** `Gm x = Gz x + (1/7) Re gChi(ψ, x)`. -/
theorem Level.Gm_cyc_of_sq (ψ : PChar) (hsq : ψ.χ ^ 2 = 1) (h1 : ψ ≠ PChar.one) (x : ℝ) :
    (Level.cyc ψ).Gm x = RH.GzDoor.Gz x + (1 / 7) * (gChiL ψ.χ x).re := by
  obtain ⟨hNt, ho⟩ := Level.cyc_of_sq ψ hsq h1
  unfold Level.Gm
  rw [hNt, Finset.sum_singleton, Level.wt_cyc, ho]
  norm_num

/-- The coin's tails `Gz − Re gChi(ψ)` (the Riesz sum of `Λ(n)(1 − ψ(n)) ≥ 0` less its main terms) and heads
`Gz + Re gChi(ψ)`. -/
def tailsF (ψ : PChar) (x : ℝ) : ℝ := RH.GzDoor.Gz x - (gChiL ψ.χ x).re

/-- The coin's heads `Gz + Re gChi(ψ)`. -/
def headsF (ψ : PChar) (x : ℝ) : ℝ := RH.GzDoor.Gz x + (gChiL ψ.χ x).re

/-- **The real coin's level in tails and heads.** `Gm = (8/7) Gz − (1/7) tails = (6/7) Gz + (1/7) heads`; tails and heads
add up to `2 Gz`. On the proof path: an upper bound on `Gm` is an upper bound on `Gz` together with a lower bound on the
tails. -/
theorem Level.Gm_cyc_coin (ψ : PChar) (hsq : ψ.χ ^ 2 = 1) (h1 : ψ ≠ PChar.one) (x : ℝ) :
    (Level.cyc ψ).Gm x = (8 / 7) * RH.GzDoor.Gz x - (1 / 7) * tailsF ψ x ∧
    (Level.cyc ψ).Gm x = (6 / 7) * RH.GzDoor.Gz x + (1 / 7) * headsF ψ x ∧
    tailsF ψ x + headsF ψ x = 2 * RH.GzDoor.Gz x := by
  rw [Level.Gm_cyc_of_sq ψ hsq h1]
  unfold tailsF headsF
  refine ⟨by ring, by ring, by ring⟩

/-- **Door at a real coin: `Gz` from above and the tails from below.** If for small `ε` the points with
`Gz ≤ 7 x^{1/2+ε}` and `tails ≥ −28 x^{1/2+ε}` have windows, the coin's cyclic level has the Stepanov count on windows. -/
theorem stepanovOnWindows_coin (ψ : PChar) (hsq : ψ.χ ^ 2 = 1) (h1 : ψ ≠ PChar.one)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → HasWindows {x | RH.GzDoor.Gz x ≤ 7 * x ^ ((1 : ℝ) / 2 + ε) ∧
      -(28 * x ^ ((1 : ℝ) / 2 + ε)) ≤ tailsF ψ x} (3 / 2)) : StepanovOnWindows ψ := by
  refine stepanovOnWindows_of_le ψ fun ε hε hε1 => (h ε hε hε1).mono (x0 := 0) fun x hx ⟨hg, ht⟩ => ?_
  obtain ⟨hGm, -⟩ := Level.Gm_cyc_coin ψ hsq h1 x
  have ho : (Level.cyc ψ).o = 2 := (Level.cyc_of_sq ψ hsq h1).2
  have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
  show (Level.cyc ψ).Gm x ≤ _
  rw [hGm, ho]
  push_cast
  nlinarith

/-! ### N4s from an auxiliary integer at the level (the count against size) -/

/-- The level's Riesz count `Σ_{n≤x} Λ(n) c(n)(x/n − 1)`, `c(n) = (6o + 2) + Σ_{χ ≠ 1 in the level} 2 Re χ(n)`, i.e.
`2(3o + 1)` times the arithmetic part of `Gm`. -/
noncomputable def levelCount (ψ : PChar) (x : ℝ) : ℝ :=
  RH.FamilyDoor.SC (RH.FamilyDoor.cfam (N := fun i : (Level.cyc ψ).Nt => i.1.N) (fun i => i.1.χ)
    (6 * (Level.cyc ψ).o + 2) (fun _ => 1)) x

/-- The level's main term `(6o + 2) x log x − A x`, `A = (6o + 2)(1 + γ) + Σ 2 Re L′/L(1, χ)`. -/
noncomputable def levelMain (ψ : PChar) (x : ℝ) : ℝ :=
  ((6 * (Level.cyc ψ).o + 2 : ℕ) : ℝ) * x * Real.log x
    - RH.FamilyDoor.Afam (N := fun i : (Level.cyc ψ).Nt => i.1.N) (fun i => i.1.χ) (6 * (Level.cyc ψ).o + 2)
      (fun _ => 1) * x

/-- **An auxiliary integer at the cyclic level, of multiplicity `m`.** A nonzero integer divisible by `p^{mult p}` for the
primes of `S`, whose divisibility dominates `m` times the level count and whose size is `m` times the main term plus `E`.
On the proof path it is the Stepanov count for the level's `Gm` (as `RH.GzAuxiliary.GzAuxM` is for `Gz`). -/
structure LevelAuxM (ψ : PChar) (x : ℝ) (m : ℕ) (E : ℝ) where
  S : Finset ℕ
  prime : ∀ p ∈ S, p.Prime
  mult : ℕ → ℕ
  Z : ℤ
  ne_zero : Z ≠ 0
  dvd : ∀ p ∈ S, ((p ^ mult p : ℕ) : ℤ) ∣ Z
  count : (m : ℝ) * levelCount ψ x ≤ ∑ p ∈ S, (mult p : ℝ) * Real.log p
  size : Real.log |(Z : ℝ)| ≤ (m : ℝ) * levelMain ψ x + E

/-- An auxiliary of multiplicity `m > 0` gives `Gm x ≤ E / (m (6o + 2))`. -/
theorem Gm_le_of_levelAuxM {ψ : PChar} {x E : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) (A : LevelAuxM ψ x m E) :
    (Level.cyc ψ).Gm x ≤ E / (m * (6 * (Level.cyc ψ).o + 2)) := by
  have h := RH.StepanovM5.sum_mult_log_le_log_abs A.prime A.mult A.ne_zero A.dvd
  have h1 := A.count
  have h2 := A.size
  have hE := RH.FamilyDoor.Gm_eq (N := fun i : (Level.cyc ψ).Nt => i.1.N) (fun i => i.1.χ)
    (6 * (Level.cyc ψ).o + 2) (fun _ => 1) x
  rw [famGm_eq ψ hx] at hE
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (0 : ℝ) < 6 * (Level.cyc ψ).o + 2 := by positivity
  have key : (m : ℝ) * ((6 * ((Level.cyc ψ).o : ℝ) + 2) * (Level.cyc ψ).Gm x) ≤ E := by
    rw [hE]; unfold levelCount at h1; unfold levelMain at h2; push_cast at h2 ⊢; nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **Door: auxiliaries on windows give N4s.** If at every primitive `ψ` and `ε > 0` the points carrying an auxiliary of
some multiplicity `m > 0` with excess `E = m x^{1/2+ε}` have windows, the bound on windows holds, so (by
`stepanov_on_windows_of_windowBound`) the Stepanov count does. On the proof path it moves N4s to the existence of the
auxiliary integers. -/
theorem windowBound_of_levelAux (h : ∀ ψ : PChar, ∀ ε : ℝ, 0 < ε →
    HasWindows {x | ∃ m : ℕ, 0 < m ∧ Nonempty (LevelAuxM ψ x m (m * x ^ ((1 : ℝ) / 2 + ε)))} (3 / 2)) :
    WindowBound := by
  intro ψ θ hθ
  refine (h ψ (θ - 1 / 2) (by linarith)).mono (x0 := 0) fun x hx ⟨m, hm, ⟨A⟩⟩ => ?_
  have hb := Gm_le_of_levelAuxM hx hm A
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (1 : ℝ) ≤ 6 * (Level.cyc ψ).o + 2 := by have := (Nat.cast_nonneg (α := ℝ) (Level.cyc ψ).o); linarith
  have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + (θ - 1 / 2)) := Real.rpow_nonneg hx _
  have e : (1 : ℝ) / 2 + (θ - 1 / 2) = θ := by ring
  rw [e] at hX hb
  show (Level.cyc ψ).Gm x ≤ x ^ θ
  refine hb.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hc (mul_nonneg hX hmR.le)
  nlinarith

/-! ### The two Brandt coins `χ₋₄`, `χ₋₃` -/

section Brandt

open RH.LevelJoin.Family RH.LevelJoin.HeckeTwo

theorem chi4R_cases (n : ℕ) : chi4R n = 0 ∨ chi4R n = 1 ∨ chi4R n = -1 := by
  unfold chi4R chi4Z; split_ifs <;> norm_num

theorem chi3R_cases (n : ℕ) : chi3R n = 0 ∨ chi3R n = 1 ∨ chi3R n = -1 := by
  unfold chi3R chi3Z; split_ifs <;> norm_num

/-- `χ₋₄` is primitive: its conductor divides `4`, is not `1` (`χ₋₄ ≠ 1`) and not `2` (`χ₋₄(3) = −1`, while a character
through `ZMod 2` is `1` at `3`). -/
theorem χ4D_isPrimitive : χ4D.IsPrimitive := by
  have hd : χ4D.conductor ∣ 4 := χ4D.conductor_dvd_level
  have h1 : χ4D.conductor ≠ 1 := fun h => χ4D_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h)
  have h2 : χ4D.conductor ≠ 2 := by
    intro h
    have hm := χ4D.conductor_mem_conductorSet
    rw [h] at hm
    obtain ⟨hdvd, χ₀, hχ₀⟩ := hm
    have h3 := DFunLike.congr_fun hχ₀ ((3 : ℤ) : ZMod 4)
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hdvd ⟨-1, 1, by norm_num⟩] at h3
    have e2 : ((3 : ℤ) : ZMod 2) = 1 := by decide
    rw [e2, map_one] at h3
    have h4 := χ4D_apply 3
    have e4 : ((3 : ℤ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by decide
    rw [e4, h4] at h3
    have : chi4R 3 = -1 := by unfold chi4R chi4Z; norm_num
    rw [this] at h3
    norm_num at h3
  have hmem : χ4D.conductor ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

/-- `χ₋₃` is primitive: its conductor divides the prime `3` and is not `1`. -/
theorem χ3D_isPrimitive : χ3D.IsPrimitive := by
  rcases (Nat.dvd_prime Nat.prime_three).1 χ3D.conductor_dvd_level with h | h
  · exact absurd ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h) χ3D_ne_one
  · exact h

/-- The coin `χ₋₄` as a primitive character. -/
def coin4 : PChar := ⟨4, χ4D, χ4D_isPrimitive⟩

/-- The coin `χ₋₃` as a primitive character. -/
def coin3 : PChar := ⟨3, χ3D, χ3D_isPrimitive⟩

theorem coin4_sq : coin4.χ ^ 2 = 1 := sq_eq_one_of_values χ4D chi4R χ4D_apply chi4R_cases
theorem coin3_sq : coin3.χ ^ 2 = 1 := sq_eq_one_of_values χ3D chi3R χ3D_apply chi3R_cases

theorem coin4_ne_one : coin4 ≠ PChar.one := fun h => by
  have h4 : (4 : ℕ) = 1 := congrArg PChar.N h
  omega
theorem coin3_ne_one : coin3 ≠ PChar.one := fun h => by
  have h3 : (3 : ℕ) = 1 := congrArg PChar.N h
  omega

/-- The two coins' tails in the family door's `gChi`. -/
theorem tailsF_coin4 {x : ℝ} (hx : 0 ≤ x) : tailsF coin4 x = RH.GzDoor.Gz x - (RH.FamilyDoor.gChi χ4D x).re := by
  show RH.GzDoor.Gz x - (gChiL χ4D x).re = _
  rw [gChiL_eq _ χ4D_ne_one hx]
theorem tailsF_coin3 {x : ℝ} (hx : 0 ≤ x) : tailsF coin3 x = RH.GzDoor.Gz x - (RH.FamilyDoor.gChi χ3D x).re := by
  show RH.GzDoor.Gz x - (gChiL χ3D x).re = _
  rw [gChiL_eq _ χ3D_ne_one hx]

/-- **The Brandt count is the two coins' tails.** `levelFluct = ¼ tails(χ₋₄) + ⅓ tails(χ₋₃)`, where `levelFluct` is the
Riesz-weighted sum over the prime levels `p ≤ x` of `dim − mass` of the Brandt module, plus the proper prime powers, less
its main terms (`RH.LevelJoin.Family.levelFluct_eq`). On the proof path it is how the level count enters each coin's level. -/
theorem levelFluct_eq_tails {x : ℝ} (hx : 0 ≤ x) :
    levelFluct x = (1 / 4) * tailsF coin4 x + (1 / 3) * tailsF coin3 x := by
  have h1 := Gm_eq_level 0 x
  have h2 := Gm_chi2 0 x
  rw [tailsF_coin4 hx, tailsF_coin3 hx]
  push_cast at h1 h2
  linarith

/-- **What nonnegativity gives.** Every term of the level count is `≥ 0` (`dim − mass ∈ {0, ¼, ⅓, 7/12}` at the primes, and
`(1 − χ₋₄)/4 + (1 − χ₋₃)/3 ≥ 0` at every `n`), so the fluctuation is at least minus its main terms: a lower bound of size
`(7/12) x log x`, the side the coins' levels need but not the size `x^{1/2+ε}`. -/
theorem levelFluct_ge_main {x : ℝ} (hx : 0 ≤ x) :
    -((7 / 12) * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x)) - (ell χ4D / 4 + ell χ3D / 3) * x
      ≤ levelFluct x := by
  have h : 0 ≤ levelTails x := by
    rw [levelTails_eq_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.2 (Finset.mem_Icc.1 hn).2).trans (Nat.floor_le hx)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : 0 ≤ x / n - 1 := sub_nonneg.2 ((one_le_div hn0).2 hnx)
    have h2 : 0 ≤ (1 - chi4R n) / 4 + (1 - chi3R n) / 3 := by
      rcases chi4R_cases n with a | a | a <;> rcases chi3R_cases n with b | b | b <;> rw [a, b] <;> norm_num
    have h3 : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    positivity
  unfold levelFluct
  linarith

/-- **Door at `χ₋₄` from the Brandt side.** If for small `ε` the points with `Gz ≤ x^{1/2+ε}` (the trivial level from
above), `levelFluct ≥ −x^{1/2+ε}` (the Brandt level count from below) and `tails(χ₋₃) ≤ x^{1/2+ε}` (the other coin's tails
from above) have windows, the cyclic level of `χ₋₄` has the Stepanov count on windows. On the proof path it fills N4s at
`χ₋₄` from the level count; `tails(χ₋₄) = 4 levelFluct − (4/3) tails(χ₋₃)`. -/
theorem stepanovOnWindows_coin4 (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → HasWindows {x |
    RH.GzDoor.Gz x ≤ x ^ ((1 : ℝ) / 2 + ε) ∧ -x ^ ((1 : ℝ) / 2 + ε) ≤ levelFluct x ∧
      tailsF coin3 x ≤ x ^ ((1 : ℝ) / 2 + ε)} (3 / 2)) : StepanovOnWindows coin4 :=
  stepanovOnWindows_coin coin4 coin4_sq coin4_ne_one fun ε hε hε1 =>
    (h ε hε hε1).mono (x0 := 0) fun x hx ⟨hg, hl, ht⟩ => by
      have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
      have he := levelFluct_eq_tails hx
      exact ⟨by linarith, by linarith⟩

/-- **Door at `χ₋₃` from the Brandt side**, with `tails(χ₋₃) = 3 levelFluct − (3/4) tails(χ₋₄)`. -/
theorem stepanovOnWindows_coin3 (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → HasWindows {x |
    RH.GzDoor.Gz x ≤ x ^ ((1 : ℝ) / 2 + ε) ∧ -x ^ ((1 : ℝ) / 2 + ε) ≤ levelFluct x ∧
      tailsF coin4 x ≤ x ^ ((1 : ℝ) / 2 + ε)} (3 / 2)) : StepanovOnWindows coin3 :=
  stepanovOnWindows_coin coin3 coin3_sq coin3_ne_one fun ε hε hε1 =>
    (h ε hε hε1).mono (x0 := 0) fun x hx ⟨hg, hl, ht⟩ => by
      have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
      have he := levelFluct_eq_tails hx
      exact ⟨by linarith, by linarith⟩

/-- **Node: the trivial level from above on windows.** For every small `ε`, `{x | Gz x ≤ x^{1/2+ε}}` has windows
`[Y, Y^{3/2}]`. On the proof path it is the `Gz` part of N4s at a coin; `RH.GzAuxiliary.Gz_le_factorial` gives
`Gz x ≤ γ x + log x + 1` at every `x`, exponent `1`. -/
def GzOnWindows : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → HasWindows {x | RH.GzDoor.Gz x ≤ x ^ ((1 : ℝ) / 2 + ε)} (3 / 2)

/-- **Node: the Brandt level count from below.** For every `ε > 0`, at all large `x`,
`levelFluct x ≥ −x^{1/2+ε}`: the Riesz-weighted sum over the prime levels `p ≤ x` of the Brandt module's dimension minus
mass (plus the proper prime powers) is at least its main terms `(7/12)(x log x − (1 + γ)x) + (ℓ₄/4 + ℓ₃/3)x` less
`x^{1/2+ε}`. On the proof path it is the level count's part of N4s at `χ₋₄` and `χ₋₃`; `levelFluct_ge_main` is the same side
at size `x log x`. -/
def BrandtCountLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop, -x ^ ((1 : ℝ) / 2 + ε) ≤ levelFluct x

/-- **Node: a coin's tails from above.** For every `ε > 0`, at all large `x`, `tails(ψ) x ≤ x^{1/2+ε}`. On the proof path
it separates one coin from the Brandt count, which holds both. -/
def CoinTailsUpper (ψ : PChar) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop, tailsF ψ x ≤ x ^ ((1 : ℝ) / 2 + ε)

/-- **N4s at `χ₋₄` from three smaller nodes.** -/
theorem stepanovOnWindows_coin4_of_nodes (hG : GzOnWindows) (hB : BrandtCountLower) (hT : CoinTailsUpper coin3) :
    StepanovOnWindows coin4 :=
  stepanovOnWindows_coin4 fun ε hε hε1 => by
    obtain ⟨x1, h1⟩ := Filter.eventually_atTop.1 ((hB ε hε).and (hT ε hε))
    exact (hG ε hε hε1).mono (x0 := x1) fun x hx hS => ⟨hS, (h1 x hx).1, (h1 x hx).2⟩

/-- **N4s at `χ₋₃` from three smaller nodes.** -/
theorem stepanovOnWindows_coin3_of_nodes (hG : GzOnWindows) (hB : BrandtCountLower) (hT : CoinTailsUpper coin4) :
    StepanovOnWindows coin3 :=
  stepanovOnWindows_coin3 fun ε hε hε1 => by
    obtain ⟨x1, h1⟩ := Filter.eventually_atTop.1 ((hB ε hε).and (hT ε hε))
    exact (hG ε hε hε1).mono (x0 := x1) fun x hx hS => ⟨hS, (h1 x hx).1, (h1 x hx).2⟩

/-- **Door: `Gz` from above and the Brandt count from below, at all large `x`, give RH and both coins zero-free.**
`15 Gz − 24 levelFluct` is the family sum of `χ₋₄`, `χ₋₃` with `a₀ = 1` (`RH.LevelJoin.Family.Gm_eq_level`), so the sealed-side
family door `RH.LevelJoin.Family.zeroFree_of_level_bound` applies; no third node and no cyclic level are needed when the two
bounds hold at all large `x`. -/
theorem zeroFree_coins_of_gz_brandt
    (hG : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop, RH.GzDoor.Gz x ≤ x ^ ((1 : ℝ) / 2 + ε))
    (hB : BrandtCountLower) :
    RiemannHypothesis ∧ (∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ4D s ≠ 0)
      ∧ (∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ3D s ≠ 0) :=
  zeroFree_of_level_bound 1 le_rfl 1 (Or.inl rfl) fun ε hε => by
    obtain ⟨x1, h1⟩ := Filter.eventually_atTop.1 ((hG ε hε).and (hB ε hε))
    refine ⟨39, max x1 0, fun x hx => ?_⟩
    obtain ⟨ha, hb⟩ := h1 x (le_of_max_le_left hx)
    push_cast
    linarith

end Brandt


end

end RH.AlpoSkeleton

#print axioms RH.AlpoSkeleton.riemannHypothesis
#print axioms RH.AlpoSkeleton.everyCharacter
#print axioms RH.AlpoSkeleton.everyCharacter_of_stepanov
#print axioms RH.AlpoSkeleton.widen_core_ge_three
#print axioms RH.AlpoSkeleton.zeroFreeAll
#print axioms RH.AlpoSkeleton.windowBound
#print axioms RH.AlpoSkeleton.imprimitive
#print axioms RH.AlpoSkeleton.zeroFreeAll_of_windows
#print axioms RH.AlpoSkeleton.formB_strip_cyc
#print axioms RH.AlpoSkeleton.le_of_stepanovAt
#print axioms RH.AlpoSkeleton.windowBound_of_stepanov
#print axioms RH.AlpoSkeleton.zeroFreeAll_of_allLarge
#print axioms RH.AlpoSkeleton.riemannHypothesis_of_allLarge
#print axioms RH.AlpoSkeleton.windowBound_of_allLarge
#print axioms RH.AlpoSkeleton.Level.mem_cyc
#print axioms RH.AlpoSkeleton.PChar.of_inv
#print axioms RH.AlpoSkeleton.formBStrip_of_formBCyc
#print axioms RH.AlpoSkeleton.PChar.ne_zero_of_one_le_re
#print axioms RH.AlpoSkeleton.stepanovAt_of_le_mult
#print axioms RH.AlpoSkeleton.stepanov_on_windows_of_windowBound
#print axioms RH.AlpoSkeleton.windowBound_iff_stepanov
#print axioms RH.AlpoSkeleton.Level.Gm_cyc_of_sq
#print axioms RH.AlpoSkeleton.Level.Gm_cyc_coin
#print axioms RH.AlpoSkeleton.stepanovOnWindows_coin
#print axioms RH.AlpoSkeleton.χ4D_isPrimitive
#print axioms RH.AlpoSkeleton.χ3D_isPrimitive
#print axioms RH.AlpoSkeleton.levelFluct_eq_tails
#print axioms RH.AlpoSkeleton.levelFluct_ge_main
#print axioms RH.AlpoSkeleton.stepanovOnWindows_coin4
#print axioms RH.AlpoSkeleton.stepanovOnWindows_coin3
#print axioms RH.AlpoSkeleton.stepanovOnWindows_coin4_of_nodes
#print axioms RH.AlpoSkeleton.stepanovOnWindows_coin3_of_nodes
#print axioms RH.AlpoSkeleton.zeroFree_coins_of_gz_brandt
#print axioms RH.AlpoSkeleton.Gm_le_of_levelAuxM
#print axioms RH.AlpoSkeleton.windowBound_of_levelAux
