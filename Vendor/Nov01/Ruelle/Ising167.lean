-- VENDORED from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph): the module laid out at Gate A as Plans.Nov01.Ruelle.Ising167, minus the
-- declarations frozen in ['Def_RH_LeeYangDoors_Ising167'], namespaces {'ClassicalRH.LeeYang': 'RH.Ruelle', 'ClassicalRH.BrandtData': 'RH.Ruelle.BrandtData', 'RHClose.PrimonFerromagnet': 'RH.Ruelle.PrimonFerromagnet'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit35. Do not edit; regenerate.
import Vendor.Nov01.Ruelle.Brandt167
import Vendor.Nov01.Ruelle.LeeYangFamily
import Definitions.Def_RH_Thesis_Ramanujan167
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_selfAdjoint
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_ramanujan
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_ihara_rh
import Theorems.Thm_RH_Thesis_Ramanujan167_mass167_sum
import Theorems.Thm_RH_LeeYangPrimes_site
import Definitions.Def_RH_LeeYangDoors_Ising167
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Theorems.Thm_RH_Ruelle_Brandt167_J167_nonneg
import Theorems.Thm_RH_Ruelle_Brandt167_brandt167_zeros_on_circle
import Theorems.Thm_RH_Ruelle_Brandt167_isingZ_diag_self_inversive
import Theorems.Thm_RH_Ruelle_NSpinFull_ruelle_core
import Theorems.Thm_RH_Ruelle_Proof_zeros_on_unit_circle

/-!
# Ising167 — Lee-Yang (`ruelle_core`) on the sealed 167 graph, next to the sealed Ihara circle theorem

New glue (this folder, 2026-11-01).  Stands on:
* `RH.Ruelle.NSpinFull.ruelle_core`, `Brandt167.J167`, `isingZ_diag_self_inversive`, `brandt167_zeros_on_circle`,
  `RH.Ruelle.BrandtData.B167`, `eichlerWeights` (all ported in this folder, pure trio),
* the SEALED `RH.Thesis.Ramanujan167.{brandt167, mass167, brandt167_selfAdjoint, brandt167_ramanujan, brandt167_ihara_rh}`
  and `RH.LeeYangPrimes.site`.

Contents.
1. `B167_eq_brandt167_vendored`, `eichler_mass_vendored`: the thesis's `B167`/`eichlerWeights` ARE the sealed `brandt167` and `6 / mass167`
   (kernel `decide`; same row order, no permutation needed).
2. Two couplings from the sealed graph: `Jsealed` (the thesis's `J167 = (B + B^T)/6`, restated on `brandt167`) and `Jmass`
   (`m_i * B_ij`, the mass-symmetrised coupling, symmetric by the sealed `brandt167_selfAdjoint`).
3. Lee-Yang at level 167: `ising167_ne_zero_vendored` (no zero in the open polydisc), `ising167_zeros_on_circle_vendored` (diagonal fugacity:
   every zero has `|z| = 1`), for every `beta > 0`, for both couplings.
4. `brandt167_two_circle_theorems_vendored`: the Lee-Yang circle theorem and the sealed Ihara circle theorem, side by side.
5. How they are related: `ihara_factor_eq_site_vendored` / `ramanujan_iff_site_vendored` / `ihara_rh_of_leeYang_site`: the Ihara factor
   `2u^2 - lam u + 1` of a photon-free eigenvalue is exactly the sealed Lee-Yang SITE `1 - c w + w^2` at `w = sqrt 2 * u`,
   `c = lam / sqrt 2`; the Ramanujan bound `lam^2 <= 8` is the site hypothesis `c^2 <= 4`; and the Ihara circle theorem
   `|u|^2 = 1/2` is the Lee-Yang circle theorem of that site (`|w| = 1`).
6. `ising167_centered_zeros_real_vendored`: the centered Lee-Yang approximant at level 167 is a real-rooted entire function.
-/

open Complex RH.Ruelle.NSpinFull RH.Ruelle.Proof RH.Ruelle.Brandt167
  RH.Ruelle.BrandtData RH.Thesis.Ramanujan167 Matrix

namespace RH.ConnectRuelle

noncomputable section

/-! ## 1. The thesis matrix is the sealed matrix -/

theorem B167_eq_brandt167_vendored : B167 = brandt167 := by
  have h : (fun i j : Fin 15 => B167 i j) = (fun i j : Fin 15 => brandt167 i j) := by decide +kernel
  exact h

theorem B167_apply_eq_vendored : ∀ i j : Fin 15, B167 i j = brandt167 i j := fun i j => by
  rw [B167_eq_brandt167_vendored]

/-- The thesis's Eichler weights `w` and the sealed masses `m` satisfy `w_i * m_i = 6`. -/
theorem eichler_mass_vendored : ∀ i : Fin 15, eichlerWeights i * mass167 i = 6 := by decide +kernel

/-! ## 2. Couplings from the sealed graph -/




theorem J167_eq_Jsealed_vendored : J167 = Jsealed := by
  funext i j
  simp only [J167, Jsealed, B167_eq_brandt167_vendored]




theorem Jmass_symm_vendored : ∀ i j, Jmass i j = Jmass j i := by
  intro i j
  have h := congrFun (congrFun brandt167_selfAdjoint i) j
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply] at h
  unfold Jmass
  exact_mod_cast h

theorem Jmass_nonneg_vendored : ∀ i j, 0 ≤ Jmass i j := by
  intro i j
  unfold Jmass
  have : ∀ i j : Fin 15, 0 ≤ mass167 i * brandt167 i j := by decide +kernel
  exact_mod_cast this i j

theorem Jsealed_symm_vendored : ∀ i j, Jsealed i j = Jsealed j i := by
  intro i j; unfold Jsealed; rw [add_comm]

theorem Jsealed_nonneg_vendored : ∀ i j, 0 ≤ Jsealed i j := by
  intro i j
  rw [← J167_eq_Jsealed_vendored]
  exact J167_nonneg i j

/-! ## 3. Lee-Yang at level 167 -/

/-- **Lee-Yang on the sealed 167 graph (mass-symmetrised coupling).**  For every `beta > 0`, the Ising partition function
of `m_i B_ij` has no zero in the open polydisc. -/
theorem ising167_ne_zero_vendored (β : ℝ) (hβ : 0 < β) (z : Fin 15 → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ 15 Jmass β z ≠ 0 :=
  ruelle_core 15 Jmass β hβ Jmass_nonneg_vendored Jmass_symm_vendored z hz

/-- Same for the thesis coupling `(B + B^T)/6`, on the sealed `brandt167`. -/
theorem ising167_ne_zero_sealed_vendored (β : ℝ) (hβ : 0 < β) (z : Fin 15 → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ 15 Jsealed β z ≠ 0 :=
  ruelle_core 15 Jsealed β hβ Jsealed_nonneg_vendored Jsealed_symm_vendored z hz

/-- **The Lee-Yang circle theorem at level 167** (mass-symmetrised coupling): with one fugacity `z` on all 15 sites,
every zero of the partition function lies on `|z| = 1`, at every `beta > 0`. -/
theorem ising167_zeros_on_circle_vendored (β : ℝ) (hβ : 0 < β) :
    ∀ z : ℂ, isingZ_diag 15 Jmass β z = 0 → ‖z‖ = 1 := by
  apply zeros_on_unit_circle (n := 15)
  · exact isingZ_diag_self_inversive 15 Jmass Jmass_symm_vendored β
  · intro z hz
    exact ising167_ne_zero_vendored β hβ (fun _ => z) (fun _ => hz)

/-- The same for the thesis coupling, now stated on the sealed `brandt167`. -/
theorem ising167_zeros_on_circle_sealed_vendored (β : ℝ) (hβ : 0 < β) :
    ∀ z : ℂ, isingZ_diag 15 Jsealed β z = 0 → ‖z‖ = 1 := by
  rw [← J167_eq_Jsealed_vendored]
  exact brandt167_zeros_on_circle β hβ

/-! ## 4. The two circle theorems for the same graph -/

/-- **Two circle theorems for the 2-isogeny graph mod 167.**  Lee-Yang: zeros of the Ising partition function on
`|z| = 1`.  Ihara (sealed): roots of the Ihara factor of every photon-free eigenvalue on `|u|^2 = 1/2`. -/
theorem brandt167_two_circle_theorems_vendored :
    (∀ β : ℝ, 0 < β → ∀ z : ℂ, isingZ_diag 15 Jmass β z = 0 → ‖z‖ = 1) ∧
    (∀ (v : Fin 15 → ℝ) (lam : ℝ), brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v →
      (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0 → v ≠ 0 →
      ∀ u : ℂ, 2 * u ^ 2 - lam * u + 1 = 0 → Complex.normSq u = 1 / 2) :=
  ⟨fun β hβ => ising167_zeros_on_circle_vendored β hβ,
   fun v lam hv hperp hne u hu => brandt167_ihara_rh v lam hv hperp hne u hu⟩

/-! ## 5. The relation: the Ihara factor IS the Lee-Yang site -/

theorem ihara_factor_eq_site_vendored (lam : ℝ) (u : ℂ) :
    2 * u ^ 2 - lam * u + 1 =
      1 - ((lam / Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * u)
        + (((Real.sqrt 2 : ℝ) : ℂ) * u) ^ 2 := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
  have h3 : ((lam / Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * u) = lam * u := by
    push_cast
    field_simp
  rw [h3, mul_pow, hs]
  ring

/-- The Ramanujan bound `lam^2 <= 8` is the sealed Lee-Yang site hypothesis `c^2 <= 4` for `c = lam / sqrt 2`. -/
theorem ramanujan_iff_site_vendored (lam : ℝ) : lam ^ 2 ≤ 8 ↔ (lam / Real.sqrt 2) ^ 2 ≤ 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> linarith

/-- **The Ihara circle theorem from the sealed Lee-Yang site.**  A root `u` of `2u^2 - lam u + 1` with `lam^2 <= 8`
has `|sqrt 2 * u| = 1`, because the sealed `RH.LeeYangPrimes.site` excludes `|w| < 1`, and the reflected root `w^{-1}`
excludes `|w| > 1`.  Hence `|u|^2 = 1/2`. -/
theorem ihara_rh_of_leeYang_site (lam : ℝ) (hlam : lam ^ 2 ≤ 8) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 := by
  have hc4 : (lam / Real.sqrt 2) ^ 2 ≤ 4 := (ramanujan_iff_site_vendored lam).1 hlam
  set c : ℝ := lam / Real.sqrt 2 with hc
  set w : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * u with hw
  have hw0 : 1 - (c : ℂ) * w + w ^ 2 = 0 := by
    rw [← ihara_factor_eq_site_vendored]; exact hu
  have hwne : w ≠ 0 := by
    intro h; rw [h] at hw0; simp at hw0
  have hge : 1 ≤ ‖w‖ := by
    by_contra hlt
    push_neg at hlt
    exact RH.LeeYangPrimes.site c hc4 hlt hw0
  have hinv : 1 - (c : ℂ) * w⁻¹ + (w⁻¹) ^ 2 = 0 := by
    have : 1 - (c : ℂ) * w⁻¹ + (w⁻¹) ^ 2 = (w ^ 2)⁻¹ * (1 - (c : ℂ) * w + w ^ 2) := by
      field_simp
      ring
    rw [this, hw0, mul_zero]
  have hle : ‖w‖ ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hlt : ‖w⁻¹‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    exact RH.LeeYangPrimes.site c hc4 hlt hinv
  have hnorm : ‖w‖ = 1 := le_antisymm hle hge
  have hnsq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have h2 : Complex.normSq w = 2 * Complex.normSq u := by
    rw [hw, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  linarith

/-- Composite: the sealed Ramanujan bound at 167 feeds the Lee-Yang site, which gives the Ihara circle theorem. -/
theorem brandt167_ihara_rh_via_site (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 :=
  ihara_rh_of_leeYang_site lam (brandt167_ramanujan v lam hv hperp hne) u hu

/-! ## 6. A real-rooted entire function from the 167 graph -/

/-- The centered Lee-Yang approximant of the sealed 167 graph, `c e^{-15 i sigma t / 2} Z(e^{i sigma t})`, has only real
zeros. -/
theorem ising167_centered_zeros_real_vendored (β σ : ℝ) (hβ : 0 < β) (hσ : 0 < σ) (c : ℂ) (hc : c ≠ 0) (t : ℂ)
    (h : wZ 15 Jmass β σ (fun _ => 1) c t = 0) : t.im = 0 :=
  wZ_zeros_real_vendored 15 Jmass β σ (fun _ => 1) c hβ Jmass_nonneg_vendored Jmass_symm_vendored hσ (fun _ => one_pos) hc t h

end

end RH.ConnectRuelle
