import Vendor.Nov01.Octavians
import Vendor.Whole.Dec18.TurokCmHartnollMp.CornerSeam

/-!
# The corner seam up the doubling ladder: `ℤ ⊂ ℤ[i] ⊂` Hurwitz `⊂` octavians, dimensions `1, 2, 4, 8`

The record's 240 unit octavians `Ω` (doubled coordinates, `RH.Connect.Octavians`) carry the whole ladder: `±1` (the
real axis, dimension 1), the Gaussian units on `{1, e₁}` (dimension 2), the Hurwitz units on the Fano line `{e₁, e₆, e₇}`
(dimension 4), and all of `Ω` (dimension 8); `2, 4, 24, 240` units.

Every unit `U` satisfies `U² = 2Re(U)·U − 1`, with `2Re U ∈ {±2, 0, ±1}`. So every unit is a corner of the seam:
- `Re U = 0`: `U² = −1`, a copy of `i`, the `j = 1728` corner (order 2 modulo `±1`);
- `Re U = ½`: `U² − U + 1 = 0`, Turok's `x = 3` equation and the vesica's apex, the `j = 0` corner; `Re U = −½` its
  mirror `U² + U + 1 = 0` (order 3 modulo `±1`).

The same quadratic `X² − λX + 1`, `λ = 2Re U`, is the one the CM attractor of `(λ, 1)` solves, and for `λ² < 4` it is
the horizon polynomial of the over-extremal hole `M = λ/4`, `a = ½`. Per rung the corner copies are `(i-type, ρ-type)`
`= (0, 0), (2, 0), (6, 16), (126, 112)`.
-/

namespace RH.LadderSeam

open RH.Connect.Octavians

/-- The doubled `1`. -/
def one2 : Oct ℤ := ⟨2, 0, 0, 0, 0, 0, 0, 0⟩

/-- The doubled `−1`. -/
def neg2 : Oct ℤ := ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩

/-- The doubled `2Re(U)·U − 1` of `U = u/2`: `u₀ u − 2`. -/
def quadRHS (u : Oct ℤ) : Oct ℤ :=
  ⟨u.x0 * u.x0 - 2, u.x0 * u.x1, u.x0 * u.x2, u.x0 * u.x3, u.x0 * u.x4, u.x0 * u.x5, u.x0 * u.x6, u.x0 * u.x7⟩

/-! ## 1. The rungs inside `Ω` -/

/-- The real rung `ℤ`: support on `x₀` (dimension 1). -/
def rungZ (u : Oct ℤ) : Bool :=
  u.x1 == 0 && u.x2 == 0 && u.x3 == 0 && u.x4 == 0 && u.x5 == 0 && u.x6 == 0 && u.x7 == 0

/-- The Gaussian rung `ℤ[i]`: support on `x₀, x₁` (dimension 2). -/
def rungGauss (u : Oct ℤ) : Bool :=
  u.x2 == 0 && u.x3 == 0 && u.x4 == 0 && u.x5 == 0 && u.x6 == 0 && u.x7 == 0

/-- The Hurwitz rung: support on `x₀` and the Fano line `{x₁, x₆, x₇}` (dimension 4). -/
def rungHurwitz (u : Oct ℤ) : Bool := OnLine [0, 5, 6] u

/-- **The ladder's unit counts** `2, 4, 24, 240`, each rung inside the next. -/
theorem ladder_counts :
    (Omega.filter rungZ).length = 2 ∧ (Omega.filter rungGauss).length = 4 ∧
      (Omega.filter rungHurwitz).length = 24 ∧ Omega.length = 240 ∧
      Omega.all (fun u => (!rungZ u || rungGauss u) && (!rungGauss u || rungHurwitz u)) = true := by
  decide +kernel

/-! ## 2. Every unit is a corner -/

/-- **Every unit satisfies its quadratic**: `U² = 2Re(U)·U − 1` for all 240 unit octavians. -/
theorem unit_quadratic : Omega.all (fun u => halfMul u u == some (quadRHS u)) = true := by
  decide +kernel

/-- The real parts: `2Re U ∈ {±2, 0, ±1}` for every unit. -/
theorem real_parts : Omega.all (fun u => u.x0 == 2 || u.x0 == -2 || u.x0 == 0 || u.x0 == 1 || u.x0 == -1) = true := by
  decide +kernel

/-- **The `i`-corners**: `Re U = 0` exactly when `U² = −1`. -/
theorem i_corners : Omega.all (fun u => (u.x0 == 0) == (halfMul u u == some neg2)) = true := by
  decide +kernel

/-- The doubled `U − 1` (`= u − 2`). -/
def subOne (u : Oct ℤ) : Oct ℤ := ⟨u.x0 - 2, u.x1, u.x2, u.x3, u.x4, u.x5, u.x6, u.x7⟩

/-- The doubled `−U − 1`. -/
def negSubOne (u : Oct ℤ) : Oct ℤ := ⟨-u.x0 - 2, -u.x1, -u.x2, -u.x3, -u.x4, -u.x5, -u.x6, -u.x7⟩

/-- **The `j = 0` corners**: `Re U = ½` exactly when `U² = U − 1` (Turok's `m² − m + 1 = 0`), and `Re U = −½` exactly
when `U² = −U − 1`. -/
theorem rho_corners :
    Omega.all (fun u => (u.x0 == 1) == (halfMul u u == some (subOne u)) &&
      (u.x0 == -1) == (halfMul u u == some (negSubOne u))) = true := by
  decide +kernel

/-! ## 3. Orders modulo `±1` -/

/-- Powers `Uᵏ` (left-normed; the octonions are power-associative). -/
def opow (u : Oct ℤ) : ℕ → Option (Oct ℤ)
  | 0 => some one2
  | k + 1 => (opow u k).bind (fun p => halfMul p u)

/-- `p = ±1`. -/
def isPM (p : Option (Oct ℤ)) : Bool := p == some one2 || p == some neg2

/-- The order modulo `±1`, searched in `[1, 6]`. -/
def ordPM (u : Oct ℤ) : ℕ := (((List.range 6).map (· + 1)).find? (fun k => isPM (opow u k))).getD 0

/-- **The order is read off the real part**: `±2 ↦ 1`, `0 ↦ 2`, `±1 ↦ 3`, on all 240 units. -/
theorem order_of_real_part :
    Omega.all (fun u => ordPM u == (if u.x0 == 2 || u.x0 == -2 then 1 else if u.x0 == 0 then 2 else 3)) = true := by
  decide +kernel

/-- The census of a rung: `(#{Re = ±1}, #{Re = 0}, #{Re = ±½})`. -/
def census (r : Oct ℤ → Bool) : ℕ × ℕ × ℕ :=
  ((Omega.filter (fun u => r u && (u.x0 == 2 || u.x0 == -2))).length,
    (Omega.filter (fun u => r u && u.x0 == 0)).length,
    (Omega.filter (fun u => r u && (u.x0 == 1 || u.x0 == -1))).length)

/-- **The corner copies on each rung**: `ℤ` `(2, 0, 0)`, `ℤ[i]` `(2, 2, 0)`, Hurwitz `(2, 6, 16)`, octavians
`(2, 126, 112)`: the `i`-corner appears from dimension 2, the `j = 0` corner from dimension 4. -/
theorem ladder_census :
    census rungZ = (2, 0, 0) ∧ census rungGauss = (2, 2, 0) ∧ census rungHurwitz = (2, 6, 16) ∧
      census (fun _ => true) = (2, 126, 112) := by
  decide +kernel

/-! ## 4. The corners on every rung are the seam's corners -/

/-- **Each non-real unit is an over-extremal hole at `q = 1`**: with `λ = 2Re U ∈ {0, ±1}`, `λ² < 4`, the hole
`M = λ/4`, `a = ½` has no real horizon, and its complex horizon solves the unit's quadratic: the CM attractor of `(λ, 1)`
satisfies `z² − λz + 1 = 0`. -/
theorem unit_hole (lam : ℤ) (h : lam = 0 ∨ lam = 1 ∨ lam = -1) :
    ((lam : ℝ) ^ 2 < 4 * 1) ∧ (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((lam : ℝ) / 4) (√1 / 2) r ≠ 0) ∧
      RH.FabricEntropy.attractor lam 1 ^ 2 - ((lam : ℝ) : ℂ) * RH.FabricEntropy.attractor lam 1 + ((1 : ℝ) : ℂ) = 0 := by
  have hl : (lam : ℝ) ^ 2 < 4 * 1 := by
    rcases h with rfl | rfl | rfl <;> norm_num
  exact ⟨hl, (RH.HeckeHoles.hole_no_horizon_iff (by norm_num) _).2 hl,
    RH.FabricEntropy.attractor_root (by linarith)⟩

/-- **The ladder seam**: on every rung of `ℤ ⊂ ℤ[i] ⊂` Hurwitz `⊂` octavians (dimensions 1, 2, 4, 8; units 2, 4, 24,
240), every unit `U` solves `U² = 2Re(U)·U − 1`; `Re U = 0` is the `i`-corner (`U² = −1`, order 2) and `Re U = ±½` the
`j = 0` corner (`U² ∓ U + 1 = 0`, order 3); their copies per rung are `(0, 0), (2, 0), (6, 16), (126, 112)`; and the two
corners are the seam's: the attractor of `(0, 1)` is `i` and of `(1, 1)` is `τ₀ = e^{iπ/3}`, a root of `m² − m + 1`, with
`λ(τ₀)` Turok's `x = 3` and `λ(i) = ½`. -/
theorem ladder_seam :
    ((Omega.filter rungZ).length = 2 ∧ (Omega.filter rungGauss).length = 4 ∧
        (Omega.filter rungHurwitz).length = 24 ∧ Omega.length = 240) ∧
      Omega.all (fun u => halfMul u u == some (quadRHS u)) = true ∧
      (census rungZ = (2, 0, 0) ∧ census rungGauss = (2, 2, 0) ∧ census rungHurwitz = (2, 6, 16) ∧
        census (fun _ => true) = (2, 126, 112)) ∧
      Omega.all (fun u => ordPM u == (if u.x0 == 2 || u.x0 == -2 then 1 else if u.x0 == 0 then 2 else 3)) = true ∧
      (RH.FabricEntropy.attractor 0 1 = Complex.I ∧ RH.FabricEntropy.attractor 1 1 = RH.LegendreLambda.τ₀ ∧
        RH.LegendreLambda.τ₀ ^ 2 - RH.LegendreLambda.τ₀ + 1 = 0) ∧
      (RH.LegendreLambda.lam Complex.I = 1 / 2 ∧ RH.CMCorners.turokX (RH.LegendreLambda.lam RH.LegendreLambda.τ₀) = 3) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := ladder_counts
  obtain ⟨-, ⟨-, hroot, -⟩, -, ⟨hatt1, -⟩, -⟩ := RH.CornerSeam.corner_j0
  obtain ⟨⟨hI, -⟩, -, -, ⟨hatt0, -⟩, -⟩ := RH.CornerSeam.corner_j1728
  exact ⟨⟨h1, h2, h3, h4⟩, unit_quadratic, ladder_census, order_of_real_part, ⟨hatt0, hatt1, hroot⟩,
    ⟨hI, RH.LegendreLambda.turok_corner_τ₀.1⟩⟩

end RH.LadderSeam
