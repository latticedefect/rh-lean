import Vendor.Whole.Dec16.OctavianLift.HurwitzLine
import Vendor.Whole.Dec14.GaussianShtuka.GaussianShtuka
import Definitions.Def_U63_DedekindGaussian

/-!
# The Gaussian rung at `2` and the `ℚ(i)` Weil form as the Gaussian shtuka's explicit formula

Two links between the `ℚ(i)` level ladder (`PFLevelK`), the Gaussian shtuka (`RH.GaussianShtuka`) and the `1 + i`
modifications of the Hurwitz order and the octavians (`RH.OctavianLift`).

* **The Gaussian rung at the ramified prime** (`gaussInfTwo`, `gaussShtukaInfTwo`): `ℤ[i] ⊇ (1 + i)ℤ[i]` in `ℝ²`, index
  `2`, `up = 1`, scale `1/2`, balanced with `∞` as a leg. With the Gaussian moduli, whose count at `2` is `1`, it is an
  absolute shtuka with `∞` as a leg at `p = 2`.
* **It is the restriction of the Hurwitz and octavian ones** (`gaussInfTwo_restrict_hur`, `gaussInfTwo_restrict_oct`): cut
  by the plane `{1, i}`, `hurMod`'s and `octInfMod`'s `L` and `L'` are `ℤ[i]` and `(1 + i)ℤ[i]`. The ladder at `2`
  (`cd_ladder_two`): ranks `2, 4, 8`, `down = 2, 2², 2⁴`, `up = 1`, scale `1/2`, balanced with `∞` as a leg.
* **The `ℚ(i)` Weil form is the Gaussian shtuka's** (`weilFormK_eq`, `pfLevelK_iff`): its prime side is
  `Σ_{n ≤ x} Λ_K(n) n^{−1/2} A_g(log n)` with `Λ_K(n) = Λ(n)(1 + χ₄(n))` (`gaussVM`). At a prime, `Λ_K(p)` is `log p`
  times the shtuka's Hecke count (`gaussVM_prime`) and its Hecke eigenvalue (`gaussVM_eigen`); at `p^k`, `p` odd, it is
  `log p` times the trace of `ρ(σᵏ)` for `ρ = 1 ⊕ χ₄` and `σ` a Frobenius element at `p` (`gaussVM_pow_frob`).
* **Below level 5 only the ramified prime** (`gaussVM_small`, `primeCombK_four`): `Λ_K` vanishes at `1` and at the inert
  `3`, and is `log 2` at `2` and `4`; `5` is the first split prime, `Λ_K(5) = 2 log 5` (`gaussVM_five`).
-/

set_option autoImplicit false

noncomputable section

open RH.GaussianShtuka RH.CdBalance RH.OctavianLift RH.AbsoluteShtuka RH.GluedGenus QuaternionAlgebra
  DesertOctavian.V172
open scoped Quaternion ArithmeticFunction

namespace RH.GaussianLadder

/-! ## 1. `ℤ[i] ⊇ (1 + i)ℤ[i]` -/

/-- `(1 + i)ℤ[i]` in `ℚ²`. -/
abbrev gaussM : AddSubgroup (Fin 2 → ℚ) := gaussL.map (gmul 1 1)

theorem gaussM_le : gaussM ≤ gaussL := map_gmul_le 1 1

/-- **`[ℤ[i] : (1 + i)ℤ[i]] = 2`.** -/
theorem relIndex_gaussM : gaussM.relIndex gaussL = 2 :=
  relIndex_map_gmul (p := 2) (a := 1) (b := 1) (by norm_num) (Nat.prime_iff_prime_int.mp Nat.prime_two)
    (by norm_num) isCoprime_one_left

/-- `ℤ[i]` in `ℝ²`. -/
abbrev gaussLat : Submodule ℤ (Fin 2 → ℝ) := realLat 2 gaussL

/-- `(1 + i)ℤ[i]` in `ℝ²`. -/
abbrev gaussLat' : Submodule ℤ (Fin 2 → ℝ) := realLat 2 gaussM

theorem gaussLat'_le : gaussLat' ≤ gaussLat := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  exact mem_realLat.mpr ⟨y, gaussM_le hy, rfl⟩

theorem relIndex_gaussLat' : gaussLat'.toAddSubgroup.relIndex gaussLat.toAddSubgroup = 2 := by
  show (realLat 2 gaussM).toAddSubgroup.relIndex (realLat 2 gaussL).toAddSubgroup = 2
  rw [realLat, realLat, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ (castR_injective 2)]
  exact relIndex_gaussM

instance gaussLat'_disc : DiscreteTopology gaussLat' := by
  refine discreteTopology_of_int 2 1 one_pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hy
  obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 hw
  refine ⟨![m - n, m + n], fun i => ?_⟩
  fin_cases i <;> simp [castR_apply, hm, hn]

instance gaussLat_disc : DiscreteTopology gaussLat := gauss_disc

instance gaussLat_zlat : IsZLattice ℝ gaussLat := gauss_zlat

instance gaussLat'_zlat : IsZLattice ℝ gaussLat' := by
  refine ⟨?_⟩
  have h := span_inf_eq_top gaussLat gaussLat' gauss_span (by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono gaussLat'_le), relIndex_gaussLat']
    norm_num)
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono fun _ hx => (Submodule.mem_inf.mp hx).2

theorem covolume_gaussLat' : ZLattice.covolume gaussLat' = 2 * ZLattice.covolume gaussLat := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex gaussLat' gaussLat gaussLat'_le
  rw [relIndex_gaussLat'] at h
  have hpos : 0 < ZLattice.covolume gaussLat := ZLattice.covolume_pos _ _
  field_simp at h
  push_cast at h
  linarith

/-- **The Gaussian modification at the ramified prime `2`**: `L = ℤ[i]`, `L' = (1 + i)ℤ[i]` in `ℝ²`, leg `2`,
scale `1/2`. -/
def gaussInfTwo : InfModification (Fin 2) where
  L := gaussLat.toAddSubgroup
  L' := gaussLat'.toAddSubgroup
  legs := {2}
  legs_prime p hp' := by
    rw [Finset.mem_singleton] at hp'
    rw [hp']
    exact Nat.prime_two
  down_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono gaussLat'_le), relIndex_gaussLat']
    norm_num
  up_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono gaussLat'_le), AddSubgroup.relIndex_self]
    exact one_ne_zero
  down_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono gaussLat'_le), relIndex_gaussLat',
      Nat.prime_two.primeFactors]
  up_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono gaussLat'_le), AddSubgroup.relIndex_self]
    simp
  Lz := gaussLat
  L'z := gaussLat'
  L_eq := rfl
  L'_eq := rfl
  scale := 2⁻¹
  scale_pos := by norm_num

/-- **`down = 2`, `up = 1`.** -/
theorem gaussInfTwo_down_up : gaussInfTwo.down = 2 ∧ gaussInfTwo.up = 1 := by
  constructor
  · dsimp only [RH.AbsoluteShtuka.LegModification.down, gaussInfTwo]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono gaussLat'_le), relIndex_gaussLat']
  · dsimp only [RH.AbsoluteShtuka.LegModification.up, gaussInfTwo]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono gaussLat'_le), AddSubgroup.relIndex_self]

/-- **Balanced with `∞` as a leg at scale `1/2`**: `covol(√(1/2)·(1 + i)ℤ[i]) = 2⁻¹·2·covol ℤ[i]`. -/
theorem gaussInfTwo_balancedInf : gaussInfTwo.BalancedInf := by
  dsimp only [InfModification.BalancedInf, gaussInfTwo]
  rw [covolume_scaleLattice, covolume_gaussLat']
  have h2 : |Real.sqrt (2⁻¹ : ℝ)| ^ Fintype.card (Fin 2) = (2 : ℝ)⁻¹ := by
    rw [abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), Fintype.card_fin, Real.sq_sqrt (by norm_num)]
  rw [h2, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

/-- **Not balanced at the finite leg**: `down = 2 ≠ 1 = up`. -/
theorem gaussInfTwo_not_balanced : ¬ gaussInfTwo.Balanced := by
  rw [RH.AbsoluteShtuka.LegModification.balanced_iff]
  obtain ⟨hd, hu⟩ := gaussInfTwo_down_up
  rw [hd, hu]
  norm_num

/-- **The Gaussian absolute shtuka with `∞` as a leg at the ramified prime `2`**: `ℤ[i] ⊇ (1 + i)ℤ[i]`, the one-class
Gaussian moduli with count `1 + χ₄(2) = 1` at `2`, and its Frobenius equation by `1 ⊕ χ₄`. -/
def gaussShtukaInfTwo : AbsShtukaInf (Fin 2) where
  toInfModification := gaussInfTwo
  leg := 2
  legs_eq := rfl
  balancedInf := gaussInfTwo_balancedInf
  moduli := gaussModuli
  cls _ := (0 : Fin 1)
  counted := by
    show 0 < gaussCount 2
    rw [gaussCount_two]
    norm_num
  frobenius := gaussModuli_frobeniusEquation

/-! ## 2. The restriction from the Hurwitz order and the octavians -/

/-- **The plane `{1, i}` in `ℝ⁴`**: `(y₀, y₁) ↦ y₀ + y₁ i`. -/
def planeHom : (Fin 2 → ℝ) →+ (Fin 4 → ℝ) where
  toFun y := ![y 0, y 1, 0, 0]
  map_zero' := by
    funext k
    fin_cases k <;> rfl
  map_add' x y := by
    funext k
    fin_cases k <;> simp

theorem planeHom_injective : Function.Injective planeHom := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [planeHom] at h0 h1
  funext j
  fin_cases j
  · exact h0
  · exact h1

theorem mem_hurLat_iff (y : Fin 4 → ℝ) : y ∈ hurLat ↔ ∃ c : Fin 4 → ℤ, realEmb (toH (hurwitzEmbed c)) = y := by
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
    refine ⟨n, ?_⟩
    rw [← hn, toH_hurwitzEmbed_sum]
    change realEmbHom (∑ i, n i • toH (hurwitzEmbed (Pi.single i 1))) = _
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  · rintro ⟨c, rfl⟩
    exact realEmb_mem_span vHurwitz (toH_hurwitzEmbed_mem c)

theorem mem_hurLat'_iff (y : Fin 4 → ℝ) :
    y ∈ hurLat' ↔ ∃ c : Fin 4 → ℤ, realEmb (oneIQ * toH (hurwitzEmbed c)) = y := by
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
    refine ⟨n, ?_⟩
    rw [← hn, toH_hurwitzEmbed_sum, Finset.mul_sum]
    change realEmbHom (∑ i, oneIQ * (n i • toH (hurwitzEmbed (Pi.single i 1)))) = _
    rw [map_sum]
    simp only [mul_smul_comm, map_zsmul]
    rfl
  · rintro ⟨c, rfl⟩
    exact realEmb_mem_span _ (oneIQ_mul_mem c)

theorem mem_gaussLat_iff (y : Fin 2 → ℝ) : y ∈ gaussLat ↔ ∃ m n : ℤ, y 0 = m ∧ y 1 = n := by
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := mem_realLat.mp hy
    obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 hw
    exact ⟨m, n, by simp [castR_apply, hm], by simp [castR_apply, hn]⟩
  · rintro ⟨m, n, hm, hn⟩
    refine mem_realLat.mpr ⟨![(m : ℚ), n], mem_gaussL.2 ⟨m, n, rfl, rfl⟩, ?_⟩
    funext j
    fin_cases j <;> simp [castR_apply, hm, hn]

theorem mem_gaussLat'_iff (y : Fin 2 → ℝ) : y ∈ gaussLat' ↔ ∃ m n : ℤ, y 0 = m - n ∧ y 1 = m + n := by
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := mem_realLat.mp hy
    obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.mp hw
    obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 hu
    exact ⟨m, n, by simp [castR_apply, hm, hn], by simp [castR_apply, hm, hn]⟩
  · rintro ⟨m, n, hm, hn⟩
    refine mem_realLat.mpr ⟨gmul 1 1 ![(m : ℚ), n], AddSubgroup.mem_map.mpr
      ⟨_, mem_gaussL.2 ⟨m, n, rfl, rfl⟩, rfl⟩, ?_⟩
    funext j
    fin_cases j <;> simp [castR_apply, hm, hn]

/-- **The Hurwitz order meets the plane `{1, i}` in `ℤ[i]`.** -/
theorem plane_mem_hurLat_iff (y : Fin 2 → ℝ) : planeHom y ∈ hurLat ↔ y ∈ gaussLat := by
  rw [mem_hurLat_iff, mem_gaussLat_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    simp [realEmb_H, planeHom, hurwitzEmbed, toH] at h0 h1 h2 h3
    have e3 : (c 3 : ℝ) = 0 := by exact_mod_cast h3
    have e2 : (c 2 : ℝ) = 0 := by linarith
    refine ⟨c 0, c 1, ?_, ?_⟩ <;> linarith
  · rintro ⟨m, n, hm, hn⟩
    refine ⟨![m, n, 0, 0], ?_⟩
    funext k
    fin_cases k <;> simp [realEmb_H, planeHom, hurwitzEmbed, toH, hm, hn]

/-- **`(1 + i)·(Hurwitz order)` meets the plane `{1, i}` in `(1 + i)ℤ[i]`.** -/
theorem plane_mem_hurLat'_iff (y : Fin 2 → ℝ) : planeHom y ∈ hurLat' ↔ y ∈ gaussLat' := by
  rw [mem_hurLat'_iff, mem_gaussLat'_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    simp [realEmb_H, planeHom, hurwitzEmbed, toH, oneIQ] at h0 h1 h2 h3
    have e2 : (c 2 : ℝ) = 0 := by exact_mod_cast h2
    have e3 : (c 3 : ℝ) = 0 := by linarith
    refine ⟨c 0, c 1, ?_, ?_⟩ <;> linarith
  · rintro ⟨m, n, hm, hn⟩
    refine ⟨![m, n, 0, 0], ?_⟩
    funext k
    fin_cases k <;> simp [realEmb_H, planeHom, hurwitzEmbed, toH, oneIQ, hm, hn] <;> ring

/-- **The Hurwitz modification restricted to the plane `{1, i}` is the Gaussian one at `2`.** -/
theorem gaussInfTwo_restrict_hur :
    gaussInfTwo.L.map planeHom = hurMod.L ⊓ planeHom.range ∧
      gaussInfTwo.L'.map planeHom = hurMod.L' ⊓ planeHom.range := by
  obtain ⟨hL, hL', -⟩ := isCdInf_hurMod
  rw [hL, hL']
  constructor
  · ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(plane_mem_hurLat_iff y).mpr hy, y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (plane_mem_hurLat_iff y).mp hx, rfl⟩
  · ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(plane_mem_hurLat'_iff y).mpr hy, y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (plane_mem_hurLat'_iff y).mp hx, rfl⟩

/-- **The octavian modification restricted to the plane `{1, e₁}` is the Gaussian one at `2`.** -/
theorem gaussInfTwo_restrict_oct :
    gaussInfTwo.L.map (lineHom.comp planeHom) = octInfMod.L ⊓ (lineHom.comp planeHom).range ∧
      gaussInfTwo.L'.map (lineHom.comp planeHom) = octInfMod.L' ⊓ (lineHom.comp planeHom).range := by
  constructor
  · ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range, AddMonoidHom.coe_comp,
      Function.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(line_mem_octLat_iff _).mpr ((plane_mem_hurLat_iff y).mpr hy), y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (plane_mem_hurLat_iff y).mp ((line_mem_octLat_iff _).mp hx), rfl⟩
  · ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range, AddMonoidHom.coe_comp,
      Function.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(line_mem_imgLat_iff _).mpr ((plane_mem_hurLat'_iff y).mpr hy), y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (plane_mem_hurLat'_iff y).mp ((line_mem_imgLat_iff _).mp hx), rfl⟩

/-- **The ladder at `2`**: in ranks `2, 4, 8` the modifications by `1 + i` of `ℤ[i]`, the Hurwitz order and the
octavians have leg `2`, `down = 2, 2², 2⁴`, `up = 1`, scale `1/2`, and are balanced with `∞` as a leg and not at the
finite leg; each is the restriction of the next. -/
theorem cd_ladder_two :
    (gaussInfTwo.legs = {2} ∧ gaussInfTwo.down = 2 ∧ gaussInfTwo.up = 1 ∧ gaussInfTwo.scale = (2 : ℝ)⁻¹ ∧
      gaussInfTwo.BalancedInf ∧ ¬ gaussInfTwo.Balanced) ∧
    (hurMod.legs = {2} ∧ hurMod.down = 2 ^ 2 ∧ hurMod.up = 1 ∧ hurMod.scale = (2 : ℝ)⁻¹ ∧
      hurMod.BalancedInf ∧ ¬ hurMod.Balanced) ∧
    (octInfMod.legs = {2} ∧ octInfMod.down = 2 ^ 4 ∧ octInfMod.up = 1 ∧ octInfMod.scale = (2 : ℝ)⁻¹ ∧
      octInfMod.BalancedInf ∧ ¬ octInfMod.Balanced) ∧
    (gaussInfTwo.L.map planeHom = hurMod.L ⊓ planeHom.range ∧
      gaussInfTwo.L'.map planeHom = hurMod.L' ⊓ planeHom.range) ∧
    (hurMod.L.map lineHom = octInfMod.L ⊓ lineHom.range ∧ hurMod.L'.map lineHom = octInfMod.L' ⊓ lineHom.range) := by
  obtain ⟨-, -, hlegs, hd, hu, hs, hb, hnb⟩ := isCdInf_hurMod
  refine ⟨⟨rfl, gaussInfTwo_down_up.1, gaussInfTwo_down_up.2, rfl, gaussInfTwo_balancedInf,
    gaussInfTwo_not_balanced⟩, ⟨hlegs, hd, hu, ?_, hb, hnb⟩,
    ⟨rfl, octInfMod_down_up.1, octInfMod_down_up.2, rfl, octInfMod_balancedInf, octInfMod_not_balanced⟩,
    gaussInfTwo_restrict_hur, octInfMod_restrict⟩
  rw [hs]
  norm_num

/-! ## 3. The `ℚ(i)` Weil form is the Gaussian shtuka's explicit formula -/

section WeilForm

open RH.Thesis RH.Plans.DedekindGaussian

/-- **The von Mangoldt function of the Gaussian shtuka's `L`-function** `ζ(s) L(s, χ₄)`: `Λ(n)(1 + χ₄(n))`. -/
def gaussVM (n : ℕ) : ℝ := Λ n * (1 + chi4 n)

/-- **The two prime combs together are the Gaussian one.** -/
theorem primeComb_add_primeCombChi (x : ℝ) (g : ℝ → ℝ) :
    primeComb x g + primeCombChi x g =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gaussVM n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by
  rw [primeComb, primeCombChi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [gaussVM]
  ring

/-- **The `ℚ(i)` Weil form with the Gaussian prime side**: `W_K(g) = 2M₀² + (1/π)∫ĝ²k + (1/π)∫ĝ²k_χ −
2 Σ_{n ≤ x} Λ_K(n) n^{−1/2} A_g(log n)`. -/
theorem weilFormK_eq (x : ℝ) (g : ℝ → ℝ) :
    weilFormK x g = 2 * poleMoment g ^ 2 + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ)
      - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gaussVM n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by
  rw [weilFormK, weilForm, weilFormChi, ← primeComb_add_primeCombChi]
  ring

/-- **`PFLevelK x` is the Gaussian shtuka's explicit formula bounded by its archimedean side**: on pole-free windows,
`2 Σ_{n ≤ x} Λ_K(n) n^{−1/2} A_g(log n) ≤ (1/π)∫ĝ²k + (1/π)∫ĝ²k_χ`. -/
theorem pfLevelK_iff (x : ℝ) :
    PFLevelK x ↔ ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gaussVM n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) ≤
        (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
          + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ) := by
  refine forall_congr' fun g => forall_congr' fun _ => forall_congr' fun h0 => ?_
  rw [weilFormK_eq, h0]
  constructor <;> intro h <;> linarith

theorem chi4_eq (n : ℕ) : chi4 n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) := rfl

/-- **At a prime, `Λ_K(p)` is `log p` times the shtuka's Hecke count** `1 + χ₄(p)` (`2`, `0`, `1` at split, inert, `2`). -/
theorem gaussVM_prime {p : ℕ} (hp : p.Prime) : gaussVM p = Real.log p * gaussCount p := by
  rw [gaussVM, ArithmeticFunction.vonMangoldt_apply_prime hp, chi4_eq]
  congr 1
  have h := gaussCount_cast p
  have : ((gaussCount p : ℕ) : ℝ) = ((gaussCount p : ℤ) : ℝ) := by norm_cast
  rw [this, h]
  push_cast
  ring

/-- **At a prime, `Λ_K(p)` is `log p` times the Hecke eigenvalue** of any eigensystem of the Gaussian moduli. -/
theorem gaussVM_eigen {f : Fin 1 → ℚ} {a : ℕ → ℚ} (h : gaussModuli.IsEigen f a) {p : ℕ} (hp : p.Prime) :
    gaussVM p = Real.log p * (a p : ℝ) := by
  rw [gaussVM_prime hp, gaussModuli_eigen h hp]
  push_cast
  ring

/-- **At `p^k`, `p` odd, `Λ_K(p^k)` is `log p` times the trace of `ρ(σᵏ)`**, `ρ = 1 ⊕ χ₄` (`gaussRep`) and `σ` a Frobenius
element at `p`: both are `1 + χ₄(p)ᵏ`. -/
theorem gaussVM_pow_frob {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) {k : ℕ} (hk : k ≠ 0) :
    ∃ t : ℤ, Matrix.trace (gaussRep (σ ^ k)) = (t : PadicAlgCl 2) ∧ gaussVM (p ^ k) = Real.log p * t := by
  refine ⟨1 + ZMod.χ₄ (p : ZMod 4) ^ k, ?_, ?_⟩
  · rw [trace_gaussRep, map_pow, Units.val_pow_eq_pow_val, chi4Gal_frob hp hp2 hσ]
    push_cast
    ring
  · rw [gaussVM, ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp, chi4_eq,
      Nat.cast_pow, map_pow]
    push_cast
    ring

theorem gaussVM_one : gaussVM 1 = 0 := by
  simp [gaussVM]

theorem gaussVM_two : gaussVM 2 = Real.log 2 := by
  rw [gaussVM_prime Nat.prime_two, gaussCount_two]
  norm_num

theorem gaussVM_three : gaussVM 3 = 0 := by
  rw [gaussVM_prime Nat.prime_three, gaussCount_three_mod_four (by norm_num)]
  norm_num

theorem gaussVM_four : gaussVM 4 = Real.log 2 := by
  rw [gaussVM, show (4 : ℕ) = 2 ^ 2 from rfl, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, chi4_eq]
  have : ZMod.χ₄ (((2 ^ 2 : ℕ) : ℤ) : ZMod 4) = 0 := by decide
  simp only [Nat.cast_ofNat]
  rw [show ((2 ^ 2 : ℕ) : ZMod 4) = (((2 ^ 2 : ℕ) : ℤ) : ZMod 4) from (Int.cast_natCast _).symm, this]
  simp

/-- **`5` is the first split prime**: `Λ_K(5) = 2 log 5`, the count `2` of its two legs `2 ± i`. -/
theorem gaussVM_five : gaussVM 5 = 2 * Real.log 5 := by
  rw [gaussVM_prime (by norm_num), gaussCount_one_mod_four (by norm_num)]
  push_cast
  ring

/-- **Below `5`, `Λ_K` lives at the ramified prime**: `Λ_K(n) = log 2` at `n = 2, 4` and `0` at `n = 1, 3`. -/
theorem gaussVM_small : gaussVM 1 = 0 ∧ gaussVM 2 = Real.log 2 ∧ gaussVM 3 = 0 ∧ gaussVM 4 = Real.log 2 :=
  ⟨gaussVM_one, gaussVM_two, gaussVM_three, gaussVM_four⟩

/-- **At level `4 ≤ x < 5` the `ℚ(i)` prime side is the ramified prime alone**: `log 2 · (A_g(log 2)/√2 + A_g(log 4)/2)`. -/
theorem primeCombK_four (x : ℝ) (hx : ⌊x⌋₊ = 4) (g : ℝ → ℝ) :
    primeComb x g + primeCombChi x g =
      Real.log 2 * (autocorr g (Real.log 2) / Real.sqrt 2 + autocorr g (Real.log 4) / 2) := by
  rw [primeComb_add_primeCombChi, hx]
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from rfl]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, gaussVM_one, gaussVM_two, gaussVM_three, gaussVM_four]
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  push_cast
  ring

end WeilForm

end RH.GaussianLadder
