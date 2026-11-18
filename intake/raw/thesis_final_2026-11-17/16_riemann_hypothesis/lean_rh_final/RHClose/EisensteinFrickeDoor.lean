-- rh-lean intake 2026-11-17: written here, not copied. `RHClose.EisensteinFricke` (thesis_final @ 2a0272348) restated
-- on Mathlib's `EisensteinSeries.E2` at the pin (no sphere-packing port), and its door into the frozen
-- `RH.BerryKeating` Fricke statements.
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Definitions.Def_RH_BerryKeating
import Definitions.Def_RH_BerryKeating_Boundary
import Theorems.Thm_RH_BerryKeating_Modular_mellin_fricke
import Theorems.Thm_RH_BerryKeating_Boundary_neumann_of_isEven

/-!
# The level-`N` weight-2 Eisenstein form on Mathlib's `E2`, and its door into the Berry–Keating Fricke sector

`E_N(z) = E2(z) − N·E2(Nz)` satisfies `E_N(−1/(Nz)) = −N z² E_N(z)` (`eisN_fricke`). On the imaginary axis
`z = i u/√N` this is `E_N(i u⁻¹/√N) = u² E_N(i u/√N)`, so `g_N(u) = √u · Re E_N(i u/√N)` is fixed by the frozen
`RH.BerryKeating.Boundary.fricke` (`u ↦ u⁻¹ g(u⁻¹)`): it lies in `IsEven`, the sector of the theta function
`periodizedReg` whose Mellin transform is `ξ`. The doors apply the frozen `mellin_fricke` (Mellin symmetry
`s ↦ 1 − s`) and `neumann_of_isEven` (the Neumann datum of the Berry–Keating operator) to `g_N`.
-/

open UpperHalfPlane hiding I
open ModularGroup Complex EisensteinSeries
open scoped Real

noncomputable section

namespace RHClose.EisensteinFricke

/-- The point `N·z` of the upper half-plane, `N ≥ 1`. -/
def scaleM (N : ℕ) (hN : 0 < N) (z : ℍ) : ℍ :=
  ⟨(N : ℂ) * z, by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simpa [Complex.mul_im] using mul_pos hN' z.im_pos⟩

@[simp] lemma coe_scaleM (N : ℕ) (hN : 0 < N) (z : ℍ) : (scaleM N hN z : ℂ) = (N : ℂ) * z := rfl

lemma scaleM_S_scaleM (N : ℕ) (hN : 0 < N) (z : ℍ) : scaleM N hN (S • scaleM N hN z) = S • z := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  ext1
  simp only [coe_scaleM, modular_S_smul, coe_mk]
  field_simp

/-- Mathlib's `E2` under `S`: `E2(−1/z) = z²·E2(z) − c·2πi·z` with `c = 1/(2ζ(2))`. -/
lemma E2_S (z : ℍ) :
    E2 (S • z) = (z : ℂ) ^ 2 * E2 z - (1 / (2 * riemannZeta 2)) * (2 * π * I * z) := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have h := G2_S_transform z
  have hG : G2 (S • z) = (z : ℂ) ^ 2 * G2 z - 2 * π * I * z := by
    rw [h]; field_simp; ring
  simp only [E2, Pi.smul_apply, smul_eq_mul, hG]
  ring

/-- The level-`N` weight-2 Eisenstein form `E2(z) − N·E2(Nz)` on Mathlib's `E2`. -/
def eisNM (N : ℕ) (hN : 0 < N) (z : ℍ) : ℂ := E2 z - (N : ℂ) * E2 (scaleM N hN z)

/-- **Fricke-odd at every level** (Mathlib's `E2`): `E_N(−1/(Nz)) = −N z²·E_N(z)`. -/
theorem eisNM_fricke (N : ℕ) (hN : 0 < N) (z : ℍ) :
    eisNM N hN (S • scaleM N hN z) = -(N : ℂ) * (z : ℂ) ^ 2 * eisNM N hN z := by
  unfold eisNM
  rw [scaleM_S_scaleM, E2_S (scaleM N hN z), E2_S z]
  simp only [coe_scaleM]
  ring

/-- The axis point `i·eᵛ/√N` (log chart `v`). -/
def axN (N : ℕ) (hN : 0 < N) (v : ℝ) : ℍ :=
  ⟨((Real.exp v / Real.sqrt N : ℝ) : ℂ) * I, by
    have h : 0 < Real.exp v / Real.sqrt N :=
      div_pos (Real.exp_pos v) (Real.sqrt_pos.mpr (by exact_mod_cast hN))
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      mul_zero, zero_mul, add_zero] using h⟩

@[simp] lemma coe_axN (N : ℕ) (hN : 0 < N) (v : ℝ) :
    (axN N hN v : ℂ) = ((Real.exp v / Real.sqrt N : ℝ) : ℂ) * I := rfl

lemma sqrtN_sq (N : ℕ) : ((Real.sqrt N ^ 2 : ℝ) : ℂ) = (N : ℂ) := by
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact Complex.ofReal_natCast N

lemma axis_inv_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (((a⁻¹ / b : ℝ)) : ℂ) * I * (-(((b ^ 2 : ℝ) : ℂ) * (((a / b : ℝ) : ℂ) * I))) = 1 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * I_sq

/-- `S` sends `N · (i eᵛ/√N)` to `i e^{−v}/√N`. -/
lemma S_scaleM_axN (N : ℕ) (hN : 0 < N) (v : ℝ) : S • scaleM N hN (axN N hN v) = axN N hN (-v) := by
  have hb : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
  ext1
  rw [modular_S_smul]
  change (-((N : ℂ) * (((Real.exp v / Real.sqrt N : ℝ) : ℂ) * I)))⁻¹ = ((Real.exp (-v) / Real.sqrt N : ℝ) : ℂ) * I
  rw [Real.exp_neg, ← sqrtN_sq N]
  exact (eq_inv_of_mul_eq_one_left (axis_inv_mul _ _ (Real.exp_pos v).ne' hb)).symm

/-- On the axis the Fricke law is `E_N(i e^{−v}/√N) = e^{2v} E_N(i eᵛ/√N)`. -/
lemma eisNM_axis (N : ℕ) (hN : 0 < N) (v : ℝ) :
    eisNM N hN (axN N hN (-v)) = ((Real.exp v : ℝ) : ℂ) ^ 2 * eisNM N hN (axN N hN v) := by
  have hb : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hN : (0 : ℝ) < N)).ne'
  rw [← S_scaleM_axN, eisNM_fricke]
  congr 1
  rw [coe_axN, mul_pow, I_sq, Complex.ofReal_div, div_pow, ← sqrtN_sq N, Complex.ofReal_pow]
  field_simp

/-- The level-`N` Eisenstein axis function on the half-line, `g_N(u) = √u · Re E_N(i u/√N)` (`0` off `u > 0`). -/
def gN (N : ℕ) (hN : 0 < N) (u : ℝ) : ℝ :=
  if 0 < u then Real.sqrt u * (eisNM N hN (axN N hN (Real.log u))).re else 0

/-- **Door 1: `g_N` lies in the Berry–Keating Fricke-even sector** (`RH.BerryKeating.Boundary.IsEven`), the
sector of `periodizedReg`. -/
theorem gN_isEven (N : ℕ) (hN : 0 < N) : RH.BerryKeating.Boundary.IsEven (gN N hN) := by
  intro u hu
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ u = s ^ 2 := ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, (Real.sq_sqrt hu.le).symm⟩
  have hu' : 0 < (s ^ 2)⁻¹ := by positivity
  simp only [RH.BerryKeating.Boundary.fricke, gN, if_pos hu, if_pos hu', Real.log_inv]
  rw [eisNM_axis, Real.exp_log hu, Real.sqrt_inv, Real.sqrt_sq hs.le]
  generalize eisNM N hN (axN N hN (Real.log (s ^ 2))) = w
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  field_simp

/-- **Door 2: Mellin symmetry `s ↦ 1 − s` of `g_N`**, by the frozen `RH.BerryKeating.Modular.mellin_fricke`. -/
theorem mellin_gN_symm (N : ℕ) (hN : 0 < N) (s : ℂ) :
    mellin (fun u : ℝ => ((gN N hN u : ℝ) : ℂ)) s = mellin (fun u : ℝ => ((gN N hN u : ℝ) : ℂ)) (1 - s) := by
  rw [← RH.BerryKeating.Modular.mellin_fricke]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u (hu : 0 < u) => ?_)
  have h := gN_isEven N hN u hu
  simp only [RH.BerryKeating.Boundary.fricke] at h
  simp only
  rw [← h]
  push_cast
  ring

/-- **Door 3: the Berry–Keating Neumann datum of `g_N`** (`(A g_N)(1) = 0`), by the frozen
`RH.BerryKeating.Boundary.neumann_of_isEven`, given differentiability of `g_N` on `(0, ∞)`. -/
theorem gN_neumann (N : ℕ) (hN : 0 < N) (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ (gN N hN) u) :
    RH.BerryKeating.bk (gN N hN) 1 = 0 ∧ deriv (gN N hN) 1 + gN N hN 1 / 2 = 0 ∧
      HasDerivAt (RH.BerryKeating.Boundary.logChart (gN N hN)) 0 0 :=
  RH.BerryKeating.Boundary.neumann_of_isEven (gN_isEven N hN) hd

end RHClose.EisensteinFricke
