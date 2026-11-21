import FamilyUpper
import StepanovWindows
import Vendor.Whole.Nov20.AlpoClose
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# AlpoSkeleton — the outside tree's chain from `RiemannHypothesis` down, on Mathlib's objects and ours

Top down: `riemannHypothesis` (N0) from `everyCharacter` (N1) by the sealed `AlpoClose` door; N1 from `zeroFreeAll` (N2,
every primitive character zero-free right of ½) by `imprimitive` (N1b, proved here); N2 from the windowed Landau step at
the cyclic level of a primitive character (N3) and the bound on windows (N4); N4 from the Stepanov-type count at the level
(N4s) by `RH.StepanovWindows.size_bound`. The nodes proved by `sorry` are `formB_cyc` (N3), `stepanov_on_windows`
(N4s) and `pairEx` (N4b, the twists' square-root bound, which no door here applies). A second derivation of N2 from a
bound at all large `x` goes through our `RH.FamilyUpper` door and needs no windowed Landau step.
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

/-- **N3.** Windowed Landau at the cyclic level of a primitive character, windows `[Y, Y^{3/2}]`: for
`0 < θ < 1`, if `{x | Gm x ≤ x^θ}` has such windows, every character of the level is zero-free above `θ`. On the proof
path it turns the bound on windows into zero-freeness. -/
theorem formB_cyc (ψ : PChar) : (Level.cyc ψ).FormBAt (3 / 2) := sorry

/-- The bound on windows: at the cyclic level of every primitive character and for every `θ > ½`, `{x | Gm x ≤ x^θ}` has
windows `[Y, Y^{3/2}]`. On the proof path it is the input of the windowed Landau step. -/
def WindowBound : Prop :=
  ∀ ψ : PChar, ∀ θ : ℝ, 1 / 2 < θ → HasWindows {x | (Level.cyc ψ).Gm x ≤ x ^ θ} (3 / 2)

/-- **N2 from N3 and N4.** At `Re s > ½` take `θ = ½ + min(Re s − ½, ½)/2`; the windows at `θ` and the windowed Landau
step give `L(ψ, s) ≠ 0`. On the proof path it is the outside tree's `level_of_tiedWin` at the cyclic level. -/
theorem zeroFreeAll_of_windows (hB : ∀ ψ : PChar, (Level.cyc ψ).FormBAt (3 / 2)) (hW : WindowBound) :
    ZeroFreeAll := by
  intro ψ s hs
  have hm1 : min (s.re - 1 / 2) (1 / 2) ≤ s.re - 1 / 2 := min_le_left _ _
  have hm2 : min (s.re - 1 / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hm0 : 0 < min (s.re - 1 / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  exact hB ψ (1 / 2 + min (s.re - 1 / 2) (1 / 2) / 2) (by linarith) (by linarith)
    (hW ψ _ (by linarith)) ψ (Level.mem_cyc ψ) s (by linarith)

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
theorem zeroFreeAll : ZeroFreeAll := zeroFreeAll_of_windows formB_cyc windowBound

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

end

end RH.AlpoSkeleton

#print axioms RH.AlpoSkeleton.riemannHypothesis
#print axioms RH.AlpoSkeleton.everyCharacter
#print axioms RH.AlpoSkeleton.widen_core_ge_three
#print axioms RH.AlpoSkeleton.zeroFreeAll
#print axioms RH.AlpoSkeleton.windowBound
#print axioms RH.AlpoSkeleton.imprimitive
#print axioms RH.AlpoSkeleton.zeroFreeAll_of_windows
#print axioms RH.AlpoSkeleton.le_of_stepanovAt
#print axioms RH.AlpoSkeleton.windowBound_of_stepanov
#print axioms RH.AlpoSkeleton.zeroFreeAll_of_allLarge
#print axioms RH.AlpoSkeleton.riemannHypothesis_of_allLarge
#print axioms RH.AlpoSkeleton.windowBound_of_allLarge
#print axioms RH.AlpoSkeleton.Level.mem_cyc
#print axioms RH.AlpoSkeleton.PChar.of_inv
