import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles
import Vendor.Whole.Dec18.TurokCmHartnollMp.Vesica
import Vendor.Whole.Dec18.TurokCmHartnollMp.BrandtCells
import Vendor.Whole.Dec18.TurokCmHartnollMp.IcosianCorners
import Vendor.Whole.Dec18.TurokCmHartnollMp.LegendreLambda

/-!
# The seam: Turok's universes, Hartnoll–Yang's billiard, the black holes and the Brandt cells at the two corners

Each corner of the billiard is read in every coordinate the tree has, in one statement:

- the `j = 0` corner `τ₀ = e^{iπ/3} = 1 + ρ`:
  - Legendre's modulus `λ(τ₀)` is a root of `m² − m + 1`, so Turok's `x = 3` and `j = 0`;
  - `τ₀` is the vesica's apex;
  - it is Hartnoll–Yang's isotropic point `β₁ = β₂ = β₃`;
  - it is the CM attractor of `(1, 1)`, twice the complex horizon of the over-extremal hole `M = ¼`, `a = ½`;
  - it is fixed by the order-3 element `ST`;
  - upstairs it is the Brandt cell 11 (Eichler mass 2, no `T₂` loop), where the golden sector vanishes;
- the `j = 1728` corner `i`, read the same ways;
- the golden pair: tempered at `q = 2`, so over-extremal; zero at every CM cell; discriminant `−7`; the perfect square;
- the photon: the Ward identity, the perfect square's only zero mode, and the one hole with real horizons;
- the corner orders `2, 3` of `PSL₂(ℤ)` and the order `5` of the icosian rung.
-/

namespace RH.CornerSeam

open Matrix RH.LegendreLambda RH.Connect.BrandtGolden RH.BrandtCells Real

/-- **The `j = 0` corner, read six ways.** -/
theorem corner_j0 :
    (lam τ₀ ^ 2 - lam τ₀ + 1 = 0 ∧ RH.CMCorners.turokX (lam τ₀) = 3 ∧ RH.CMCorners.jLegendre (lam τ₀) = 0) ∧
      (τ₀ = 1 + (UpperHalfPlane.ρ : ℂ) ∧ τ₀ ^ 2 - τ₀ + 1 = 0 ∧ Complex.normSq τ₀ = 1 ∧
        Complex.normSq (τ₀ - 1) = 1) ∧
      (∀ s : ℝ, s ≠ 0 → RH.Vesica.β₁ s τ₀.re τ₀.im = RH.Vesica.β₂ s τ₀.re τ₀.im ∧
        RH.Vesica.β₂ s τ₀.re τ₀.im = RH.Vesica.β₃ s τ₀.re τ₀.im) ∧
      (RH.FabricEntropy.attractor 1 1 = τ₀ ∧
        (τ₀ / 2) ^ 2 - 2 * ((1 / 4 : ℝ) : ℂ) * (τ₀ / 2) + ((√1 / 2 : ℝ) : ℂ) ^ 2 = 0 ∧
        (1 / 4 : ℝ) ^ 2 < (√1 / 2) ^ 2) ∧
      (ModularGroup.S * ModularGroup.T) ^ 3 = -1 ∧
      (mass167 11 = 2 ∧ brandt167 11 11 = 0 ∧ ∀ c : ℝ, goldVec c 11 = 0) := by
  have hroot : τ₀ ^ 2 - τ₀ + 1 = 0 := by
    rw [τ₀_eq]
    linear_combination UpperHalfPlane.ρ_sq
  have hatt : RH.FabricEntropy.attractor 1 1 = τ₀ := RH.Vesica.attractor_isotropic
  obtain ⟨-, -, hhor, hover⟩ := RH.HeckeHoles.turok_j_zero_corner
  rw [hatt] at hhor
  refine ⟨⟨lam_τ₀, turok_corner_τ₀.1, turok_corner_τ₀.2.2⟩, ⟨τ₀_eq, hroot, (RH.Vesica.vesica_iff τ₀).1 hroot⟩,
    fun s hs => (RH.Vesica.isotropic_iff hs (by positivity : (0 : ℝ) < √3 / 2)).2 ⟨rfl, rfl⟩,
    ⟨hatt, hhor, hover⟩, RH.CMCorners.ST_order_three.2.2.2.2, ⟨by decide, by decide, fun c => (goldVec_cm c).2.1⟩⟩

/-- **The `j = 1728` corner, read six ways**: `λ(i) = ½` (Turok's `x = 9/2`, `j = 1728`), the anharmonic orbit
`{−1, ½, 2}` with the flat universe `x = 0` at `m = −1`; Hartnoll–Yang's `β₁ = 0`, `β₂ = β₃` at `(0, 1)`; the attractor
of `(0, 1)` is `i`, twice the complex horizon of the over-extremal hole `M = 0`, `a = ½`; `S` has order 2; the Brandt
cell 0 (Eichler mass 3, one `T₂` loop), where the golden sector vanishes. -/
theorem corner_j1728 :
    (lam Complex.I = 1 / 2 ∧ RH.CMCorners.turokX (lam Complex.I) = 9 / 2 ∧
        RH.CMCorners.jLegendre (lam Complex.I) = 1728) ∧
      (RH.CMCorners.jLegendre (-1 : ℂ) = 1728 ∧ RH.CMCorners.jLegendre (2 : ℂ) = 1728 ∧
        RH.CMCorners.turokX (-1 : ℂ) = 0) ∧
      (∀ s : ℝ, s ≠ 0 → RH.Vesica.β₁ s 0 1 = 0 ∧ RH.Vesica.β₂ s 0 1 = RH.Vesica.β₃ s 0 1) ∧
      (RH.FabricEntropy.attractor 0 1 = Complex.I ∧
        (Complex.I / 2) ^ 2 - 2 * ((0 / 4 : ℝ) : ℂ) * (Complex.I / 2) + ((√1 / 2 : ℝ) : ℂ) ^ 2 = 0 ∧
        (0 / 4 : ℝ) ^ 2 < (√1 / 2) ^ 2) ∧
      ModularGroup.S ^ 2 = -1 ∧
      (mass167 0 = 3 ∧ brandt167 0 0 = 1 ∧ ∀ c : ℝ, goldVec c 0 = 0) := by
  have hatt : RH.FabricEntropy.attractor 0 1 = Complex.I := by
    apply Complex.ext <;> norm_num [RH.FabricEntropy.attractor]
  have hhor := (RH.FabricEntropy.complex_horizon (A := 0) (q := 1) (by norm_num) (by norm_num)).1
  rw [hatt] at hhor
  obtain ⟨-, hm1, hm2, -, hx1, -, -⟩ := RH.Vesica.orbit_1728
  refine ⟨⟨lam_I, turok_corner_I.1, turok_corner_I.2.2⟩, ⟨hm1, hm2, hx1⟩, fun s hs => ⟨?_, ?_⟩,
    ⟨hatt, hhor, (RH.FabricEntropy.overExtremal_iff (by norm_num)).2 (by norm_num)⟩,
    RH.CMCorners.S_order_two.2.2, ⟨by decide, by decide, fun c => (goldVec_cm c).1⟩⟩
  · exact (RH.Vesica.β₁_eq_zero_iff hs one_ne_zero).2 rfl
  · exact (RH.Vesica.β₂_eq_β₃_iff hs one_ne_zero).2 (by norm_num)

/-- **The golden pair**: an eigenpair `−φ, φ⁻¹` of `B`; both eigenvalues are tempered at `q = 2`, so their holes are
over-extremal (no real horizon); the pair vanishes at every CM cell; its Frobenius polynomial `X² + X + 2` at `q = 2`
has discriminant `−7`, the cell with two loops; on its block the perfect square has trace `27`. -/
theorem golden_seam :
    (Breal *ᵥ goldVec goldenRatio = (-goldenRatio) • goldVec goldenRatio ∧
        Breal *ᵥ goldVec (-goldenRatio⁻¹) = goldenRatio⁻¹ • goldVec (-goldenRatio⁻¹)) ∧
      ((∀ r : ℝ, RH.HeckeHoles.kerrDelta (-goldenRatio / 4) (√2 / 2) r ≠ 0) ∧
        ∀ r : ℝ, RH.HeckeHoles.kerrDelta (goldenRatio⁻¹ / 4) (√2 / 2) r ≠ 0) ∧
      (∀ c : ℝ, goldVec c 0 = 0 ∧ goldVec c 11 = 0 ∧ goldVec c 12 = 0 ∧ goldVec c 14 = 0) ∧
      (Matrix.trace goldBlock = -1 ∧ Matrix.trace goldBlock ^ 2 - 4 * 2 = -7 ∧ brandt167 12 12 = 2) ∧
      ((3 • (1 : Matrix (Fin 2) (Fin 2) ℤ) - goldBlock) ^ 2).trace = 27 := by
  have hφ2 : goldenRatio < 2 := goldenRatio_lt_two
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hinv : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hinv0 : 0 < goldenRatio⁻¹ := inv_pos.2 hφ0
  refine ⟨golden_eigen, ⟨(RH.HeckeHoles.hole_no_horizon_iff (by norm_num) _).2 (by nlinarith),
    (RH.HeckeHoles.hole_no_horizon_iff (by norm_num) _).2 (by nlinarith)⟩, goldVec_cm,
    ⟨golden_frobenius_disc.1, golden_frobenius_disc.2, cell12_loops⟩, ?_⟩
  decide

/-- **The photon**: the Ward identity `B·1 = 3·1`; `H = 3 − B` kills the constants and the perfect square `H²` has no
other kernel; at `q = 2` the photon eigenvalue `q + 1 = 3` is the hole with real horizons `1` and `½`, not extremal. -/
theorem photon_seam :
    brandt167 *ᵥ (fun _ => 1) = (fun _ => 3) ∧ Hlap *ᵥ (fun _ => 1) = 0 ∧
      (∀ v : Fin 15 → ℚ, (Hlap * Hlap).map (Int.cast : ℤ → ℚ) *ᵥ v = 0 → ∃ c : ℚ, v = fun _ => c) ∧
      (RH.HeckeHoles.kerrDelta ((2 + 1) / 4) (√2 / 2) (2 / 2) = 0 ∧
        RH.HeckeHoles.kerrDelta ((2 + 1) / 4) (√2 / 2) (1 / 2) = 0 ∧ ((2 : ℝ) + 1) ^ 2 ≠ 4 * 2) := by
  obtain ⟨h1, h2, h3⟩ := RH.HeckeHoles.photon_hole (q := 2) (by norm_num)
  refine ⟨ward, Hlap_one, ker_Hsq, h1, h2, fun h => ?_⟩
  have := h3.1 h
  norm_num at this

/-- **The corner orders `2, 3, 5`**: `S² = −1` and `(ST)³ = −1` in `SL₂(ℤ)` (the corners `i`, `ρ`), and on the icosian
rung every unit has order `1, 2, 3` or `5` modulo `±1` in Mathlib's quaternions, with 48 units of order 5. -/
theorem orders_235 :
    ModularGroup.S ^ 2 = -1 ∧ (ModularGroup.S * ModularGroup.T) ^ 3 = -1 ∧
      (GoldenIcosian.units.filter (fun u => RH.IcosianCorners.ordPM u == 5)).length = 48 ∧
      ∀ u ∈ GoldenIcosian.units,
        (RH.IcosianCorners.ordPM u = 1 ∨ RH.IcosianCorners.ordPM u = 2 ∨ RH.IcosianCorners.ordPM u = 3 ∨
          RH.IcosianCorners.ordPM u = 5) ∧
        (GoldenIcosian.R goldenRatio u ^ RH.IcosianCorners.ordPM u = 1 ∨
          GoldenIcosian.R goldenRatio u ^ RH.IcosianCorners.ordPM u = -1) :=
  ⟨RH.CMCorners.S_order_two.2.2, RH.CMCorners.ST_order_three.2.2.2.2, RH.IcosianCorners.census.2.2.2,
    fun _ hu => RH.IcosianCorners.real_orders hu⟩

end RH.CornerSeam
