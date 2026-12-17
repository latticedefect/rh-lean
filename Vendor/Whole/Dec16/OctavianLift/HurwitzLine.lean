import Vendor.Whole.Dec16.OctavianLift.OctavianLift

/-!
# The octavian modification at `2` restricted to a Hurwitz line

The Fano line `{x₁, x₆, x₇}` carries 24 unit octavians (`Omega_quaternion_lines_vendored`). On it:

* **the line is Hamilton's quaternions** (`ofQuatH_mul`): `1, i, j, k ↦ 1, e₁, e₇, e₆` is multiplicative, and `1 + i`
  goes to the octavian `g = 1 + e₁` (`ofQuatH_oneI`);
* **the octavian lattice meets the line in the Hurwitz order** (`line_mem_octLat_iff`): an octavian in doubled
  coordinates that vanishes off the line is, mod `2`, `0000` or `1111` on it (`mod_two_line`, 256 residues), which is
  the Hurwitz pattern `(2c₀ + c₃, 2c₁ + c₃, 2c₂ + c₃, c₃)`;
* **`(1 + i)·(octavians)` meets the line in `(1 + i)·(Hurwitz order)`** (`line_mem_imgLat_iff`): `g` preserves the
  line and its complement and is injective;
* **the restriction** (`octInfMod_restrict`): `octInfMod`'s `L` and `L'` cut by the line are the images of `L` and `L'`
  of the Hurwitz order's Čerednik–Drinfeld modification by `1 + i` (`hurMod`, `IsCdInf vHurwitz (1 + i) 2`), and those are
  the lattices of every modification `IsCdInf vHurwitz γ 2` with `γ` of the form `gamma_two` gives
  (`hurMod_eq_of_gamma`).
-/

set_option autoImplicit false

noncomputable section

open Matrix RH.Connect.Octavians RH.CdBalance QuaternionAlgebra DesertOctavian.V172
open scoped Quaternion Pointwise

namespace RH.OctavianLift

/-! ## The line -/

/-- **The Hurwitz line**: Hamilton's `1, i, j, k` go to `1, e₁, e₇, e₆`. -/
def ofQuatH {R : Type*} [CommRing R] (q : ℍ[R]) : Oct R := ⟨q.re, q.imI, 0, 0, 0, 0, q.imK, q.imJ⟩

/-- **The line is a quaternion subalgebra**: the octonion product restricts to Hamilton's. -/
theorem ofQuatH_mul {R : Type*} [CommRing R] (p q : ℍ[R]) :
    ofQuatH (p * q) = Oct.mul (ofQuatH p) (ofQuatH q) := by
  simp only [ofQuatH, Oct.mul]; ext <;> simp <;> ring

/-- `1 + i` goes to the octavian `g = 1 + e₁`. -/
theorem ofQuatH_oneI : ofQuatH oneI = g := rfl

/-- The doubled coordinates of the Hurwitz quaternion `hurwitzEmbed c`, placed on the line. -/
def hq (c : Fin 4 → ℤ) : Oct ℤ := ⟨2 * c 0 + c 3, 2 * c 1 + c 3, 0, 0, 0, 0, c 3, 2 * c 2 + c 3⟩

/-- The simple-root coordinates of `hq c`. -/
def hqCoords (c : Fin 4 → ℤ) : Fin 8 → ℤ :=
  ![-c 0 - 2 * c 2 - c 3, -c 1 - 3 * c 2 - c 3, -4 * c 2 - c 3, -6 * c 2 - c 3, -5 * c 2 - c 3, -4 * c 2 - c 3,
    -3 * c 2 - c 3, -2 * c 2 - c 3]

/-- **Every Hurwitz quaternion on the line is an octavian.** -/
theorem fromCoords_hqCoords (c : Fin 4 → ℤ) : fromCoords (hqCoords c) = hq c := by
  simp only [fromCoords, hqCoords, hq, Oct.ofVec, simpleRoots, Oct.toVec, Fin.sum_univ_eight]
  ext <;> simp <;> ring

/-- **Mod `2`, an octavian vanishing off the line is constant on it**: the residues of the octavian lattice (doubled
coordinates) with support in `{0, 1, 6, 7}` are `0` and `1` on all four. -/
theorem mod_two_line : ∀ d : Fin 8 → ZMod 2,
    (∑ i, d i * ((simpleRoots i).toVec 2 : ZMod 2)) = 0 → (∑ i, d i * ((simpleRoots i).toVec 3 : ZMod 2)) = 0 →
    (∑ i, d i * ((simpleRoots i).toVec 4 : ZMod 2)) = 0 → (∑ i, d i * ((simpleRoots i).toVec 5 : ZMod 2)) = 0 →
    (∑ i, d i * ((simpleRoots i).toVec 0 : ZMod 2)) = ∑ i, d i * ((simpleRoots i).toVec 6 : ZMod 2) ∧
    (∑ i, d i * ((simpleRoots i).toVec 1 : ZMod 2)) = ∑ i, d i * ((simpleRoots i).toVec 6 : ZMod 2) ∧
    (∑ i, d i * ((simpleRoots i).toVec 7 : ZMod 2)) = ∑ i, d i * ((simpleRoots i).toVec 6 : ZMod 2) := by
  decide +kernel

theorem fromCoords_toVec (c : Fin 8 → ℤ) (k : Fin 8) :
    (fromCoords c).toVec k = ∑ i, c i * (simpleRoots i).toVec k := by
  fin_cases k <;> rfl

/-- **An octavian vanishing off the line is a Hurwitz quaternion on it.** -/
theorem hq_of_fromCoords (c : Fin 8 → ℤ) (h2 : (fromCoords c).x2 = 0) (h3 : (fromCoords c).x3 = 0)
    (h4 : (fromCoords c).x4 = 0) (h5 : (fromCoords c).x5 = 0) : ∃ c' : Fin 4 → ℤ, fromCoords c = hq c' := by
  have hcast : ∀ k : Fin 8, (((fromCoords c).toVec k : ℤ) : ZMod 2) =
      ∑ i, ((c i : ℤ) : ZMod 2) * ((simpleRoots i).toVec k : ZMod 2) := by
    intro k
    rw [fromCoords_toVec]
    push_cast
    rfl
  have z : ∀ k : Fin 8, (fromCoords c).toVec k = 0 → ∑ i, ((c i : ℤ) : ZMod 2) * ((simpleRoots i).toVec k : ZMod 2) = 0 := by
    intro k hk
    rw [← hcast k, hk, Int.cast_zero]
  obtain ⟨e0, e1, e7⟩ := mod_two_line (fun i => (c i : ZMod 2)) (z 2 h2) (z 3 h3) (z 4 h4) (z 5 h5)
  rw [← hcast 0, ← hcast 6, ZMod.intCast_eq_intCast_iff_dvd_sub] at e0
  rw [← hcast 1, ← hcast 6, ZMod.intCast_eq_intCast_iff_dvd_sub] at e1
  rw [← hcast 7, ← hcast 6, ZMod.intCast_eq_intCast_iff_dvd_sub] at e7
  obtain ⟨m0, hm0⟩ := e0
  obtain ⟨m1, hm1⟩ := e1
  obtain ⟨m7, hm7⟩ := e7
  refine ⟨![-m0, -m1, -m7, (fromCoords c).x6], ?_⟩
  have t0 : (fromCoords c).toVec 0 = (fromCoords c).x0 := rfl
  have t1 : (fromCoords c).toVec 1 = (fromCoords c).x1 := rfl
  have t6 : (fromCoords c).toVec 6 = (fromCoords c).x6 := rfl
  have t7 : (fromCoords c).toVec 7 = (fromCoords c).x7 := rfl
  rw [t0, t6] at hm0
  rw [t1, t6] at hm1
  rw [t7, t6] at hm7
  ext <;> simp [hq, h2, h3, h4, h5] <;> push_cast at hm0 hm1 hm7 <;> omega

/-! ## The line in `ℝ⁸` -/

/-- **The Hurwitz line in `ℝ⁸`** (true coordinates): `(y₀, y₁, y₂, y₃) ↦ y₀ + y₁ e₁ + y₂ e₇ + y₃ e₆`. -/
def lineHom : (Fin 4 → ℝ) →+ (Fin 8 → ℝ) where
  toFun y := ![y 0, y 1, 0, 0, 0, 0, y 3, y 2]
  map_zero' := by
    funext k
    fin_cases k <;> rfl
  map_add' x y := by
    funext k
    fin_cases k <;> simp

theorem lineHom_injective : Function.Injective lineHom := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp [lineHom] at h0 h1 h6 h7
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h7
  · exact h6

/-- **The line is an isometry**: `‖lineHom y‖² = ‖y‖²`. -/
theorem sum_sq_lineHom (y : Fin 4 → ℝ) : ∑ k, lineHom y k ^ 2 = ∑ j, y j ^ 2 := by
  simp [lineHom, Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

/-- `realEmb` on `ℍ[ℚ, −1, −1]` is the four coordinates. -/
theorem realEmb_H (x : ℍ[ℚ, -1, -1]) :
    realEmb x = ![(x.re : ℝ), (x.imI : ℝ), (x.imJ : ℝ), (x.imK : ℝ)] := by
  funext j
  fin_cases j <;> simp [realEmb, realScale]

/-- The Hamilton quaternion `1 + i` in `ℍ[ℚ, −1, −1]`. -/
def oneIQ : ℍ[ℚ, -1, -1] := ⟨1, 1, 0, 0⟩

/-- **The Hurwitz quaternion `hurwitzEmbed c` on the line is the octavian `hq c`.** -/
theorem lineHom_realEmb_hq (c : Fin 4 → ℤ) : lineHom (realEmb (toH (hurwitzEmbed c))) = octReal (hq c) := by
  funext k
  fin_cases k <;> simp [lineHom, realEmb_H, octReal, hq, Oct.toVec] <;> ring

/-- **`(1 + i)·hurwitzEmbed c` on the line is `g·hq c`.** -/
theorem lineHom_realEmb_oneIQ_hq (c : Fin 4 → ℤ) :
    lineHom (realEmb (oneIQ * toH (hurwitzEmbed c))) = octReal (gMul (hq c)) := by
  funext k
  fin_cases k <;> simp [lineHom, realEmb_H, octReal, hq, Oct.toVec, oneIQ, gMul, g, Oct.mul] <;> ring

/-! ## Membership -/

theorem octReal_eq_sum (x : Oct ℤ) (y : Fin 8 → Oct ℤ) (c : Fin 8 → ℤ) (h : x.toVec = ∑ j, c j • (y j).toVec) :
    octReal x = ∑ j, c j • octReal (y j) := by
  funext k
  simp only [octReal, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mem_octLat_iff (y : Fin 8 → ℝ) : y ∈ octLat ↔ ∃ c : Fin 8 → ℤ, octReal (fromCoords c) = y := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [octBasis_apply, octReal_fromCoords]

theorem gMul_fromCoords_toVec (c : Fin 8 → ℤ) :
    (gMul (fromCoords c)).toVec = ∑ j, c j • (gMul (simpleRoots j)).toVec := by
  have h : (fromCoords c).toVec = ∑ j, c j • (simpleRoots j).toVec := by
    funext k
    rw [fromCoords_toVec, Finset.sum_apply]
    rfl
  rw [gMul_toVec, h, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, gMul_toVec]

theorem mem_imgLat_iff (y : Fin 8 → ℝ) : y ∈ imgLat ↔ ∃ c : Fin 8 → ℤ, octReal (gMul (fromCoords c)) = y := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [imgBasis_apply, imgRows, octReal_eq_sum _ _ _ (gMul_fromCoords_toVec _)]

/-! ## The Hurwitz lattices -/

/-- The real lattice of the Hurwitz order: `L` of its Čerednik–Drinfeld modification at `2`. -/
abbrev hurLat : Submodule ℤ (Fin 4 → ℝ) := Submodule.span ℤ (Set.range fun i => realEmb (vHurwitz i))

/-- The real lattice of `(1 + i)·(Hurwitz order)`: `L'` of that modification. -/
abbrev hurLat' : Submodule ℤ (Fin 4 → ℝ) := Submodule.span ℤ (Set.range fun i => realEmb (oneIQ * vHurwitz i))

theorem span_vHurwitz : Submodule.span ℤ (Set.range vHurwitz) = hurwitzOrder := hurwitzOrder_eq_span.symm

theorem toH_hurwitzEmbed_mem (c : Fin 4 → ℤ) : toH (hurwitzEmbed c) ∈ Submodule.span ℤ (Set.range vHurwitz) := by
  rw [span_vHurwitz]
  exact ⟨c, rfl⟩

theorem oneIQ_mul_mem (c : Fin 4 → ℤ) :
    oneIQ * toH (hurwitzEmbed c) ∈ Submodule.span ℤ (Set.range fun i => oneIQ * vHurwitz i) := by
  rw [toH_hurwitzEmbed_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The octavian lattice meets the line in the Hurwitz order.** -/
theorem line_mem_octLat_iff (y : Fin 4 → ℝ) : lineHom y ∈ octLat ↔ y ∈ hurLat := by
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := (mem_octLat_iff _).mp hy
    have hk : ∀ k, octReal (fromCoords c) k = lineHom y k := fun k => congrFun hc k
    have h2 := hk 2
    have h3 := hk 3
    have h4 := hk 4
    have h5 := hk 5
    simp [octReal, lineHom, Oct.toVec] at h2 h3 h4 h5
    obtain ⟨c', hc'⟩ := hq_of_fromCoords c h2 h3 h4 h5
    rw [hc', ← lineHom_realEmb_hq] at hc
    rw [← lineHom_injective hc]
    exact realEmb_mem_span vHurwitz (toH_hurwitzEmbed_mem c')
  · intro hy
    have hle : hurLat ≤ octLat.comap lineHom.toIntLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show lineHom (realEmb (vHurwitz i)) ∈ octLat
      rw [vHurwitz, lineHom_realEmb_hq, ← fromCoords_hqCoords]
      exact (mem_octLat_iff _).mpr ⟨_, rfl⟩
    exact hle hy

/-- **`(1 + i)·(octavians)` meets the line in `(1 + i)·(Hurwitz order)`.** -/
theorem line_mem_imgLat_iff (y : Fin 4 → ℝ) : lineHom y ∈ imgLat ↔ y ∈ hurLat' := by
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := (mem_imgLat_iff _).mp hy
    have hk : ∀ k, octReal (gMul (fromCoords c)) k = lineHom y k := fun k => congrFun hc k
    have h2 := hk 2
    have h3 := hk 3
    have h4 := hk 4
    have h5 := hk 5
    simp [octReal, lineHom, Oct.toVec, gMul, g, Oct.mul] at h2 h3 h4 h5
    have z2 : (fromCoords c).x2 + -(fromCoords c).x3 = 0 := by exact_mod_cast h2
    have z3 : (fromCoords c).x3 + (fromCoords c).x2 = 0 := by exact_mod_cast h3
    have z4 : (fromCoords c).x4 + -(fromCoords c).x5 = 0 := by exact_mod_cast h4
    have z5 : (fromCoords c).x5 + (fromCoords c).x4 = 0 := by exact_mod_cast h5
    obtain ⟨c', hc'⟩ := hq_of_fromCoords c (by omega) (by omega) (by omega) (by omega)
    rw [hc', ← lineHom_realEmb_oneIQ_hq] at hc
    rw [← lineHom_injective hc]
    exact realEmb_mem_span _ (oneIQ_mul_mem c')
  · intro hy
    have hle : hurLat' ≤ imgLat.comap lineHom.toIntLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show lineHom (realEmb (oneIQ * vHurwitz i)) ∈ imgLat
      rw [vHurwitz, lineHom_realEmb_oneIQ_hq, ← fromCoords_hqCoords]
      exact (mem_imgLat_iff _).mpr ⟨_, rfl⟩
    exact hle hy

/-! ## The Hurwitz modification by `1 + i` -/

theorem nrd_oneIQ : nrd oneIQ = 2 := by
  simp [nrd, oneIQ]
  norm_num

theorem oneIQ_mul_vHurwitz_mem (i : Fin 4) : oneIQ * vHurwitz i ∈ Submodule.span ℤ (Set.range vHurwitz) := by
  have h1 : oneIQ = toH (hurwitzEmbed ![1, 1, 0, 0]) := by
    ext <;> simp [oneIQ]
  rw [h1, vHurwitz, ← toH_mul, ← hurwitzEmbed_mul]
  exact toH_hurwitzEmbed_mem _

theorem det_coordMatrix_vHurwitz : (coordMatrix vHurwitz).det ≠ 0 :=
  det_coordMatrix_ne_zero_of_isOrder vHurwitz (span_vHurwitz ▸ isOrder_hurwitzOrder)

/-- **The Hurwitz order's Čerednik–Drinfeld modification by `1 + i`**: `L` its real lattice, `L' = (1 + i)L`, leg `2`,
scale `1/2`. -/
def hurMod : InfModification (Fin 4) :=
  cdInfMod (by norm_num) (by norm_num) vHurwitz det_coordMatrix_vHurwitz oneIQ oneIQ_mul_vHurwitz_mem 2
    (by rw [nrd_oneIQ]; norm_num)

/-- **`hurMod` is the Čerednik–Drinfeld modification at `2` for `γ = 1 + i`.** -/
theorem isCdInf_hurMod : IsCdInf vHurwitz oneIQ 2 hurMod := by
  obtain ⟨hd, hu⟩ := cdInfMod_down_up (by norm_num) (by norm_num) vHurwitz det_coordMatrix_vHurwitz oneIQ
    oneIQ_mul_vHurwitz_mem 2 (by rw [nrd_oneIQ]; norm_num)
  refine ⟨?_, ?_, rfl, hd, hu, rfl,
    cdInfMod_balancedInf (by norm_num) (by norm_num) vHurwitz det_coordMatrix_vHurwitz oneIQ
      oneIQ_mul_vHurwitz_mem 2 (by rw [nrd_oneIQ]; norm_num),
    cdInfMod_not_balanced (by norm_num) (by norm_num) vHurwitz det_coordMatrix_vHurwitz oneIQ
      oneIQ_mul_vHurwitz_mem 2 (by rw [nrd_oneIQ]; norm_num)⟩
  · show (Submodule.span ℤ (Set.range (realBasis _ _ vHurwitz _))).toAddSubgroup = _
    rw [range_realBasis]
  · show (Submodule.span ℤ (Set.range (realBasis _ _ _ _))).toAddSubgroup = _
    rw [range_realBasis]

/-! ## The restriction -/

/-- **The octavian modification restricted to the Hurwitz line is the Hurwitz one**: `octInfMod`'s `L` and `L'` cut by
the line are the images of `hurMod`'s `L` and `L'`. -/
theorem octInfMod_restrict :
    hurMod.L.map lineHom = octInfMod.L ⊓ lineHom.range ∧
      hurMod.L'.map lineHom = octInfMod.L' ⊓ lineHom.range := by
  obtain ⟨hL, hL', -⟩ := isCdInf_hurMod
  rw [hL, hL']
  constructor
  · ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(line_mem_octLat_iff y).mpr hy, y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (line_mem_octLat_iff y).mp hx, rfl⟩
  · ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(line_mem_imgLat_iff y).mpr hy, y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (line_mem_imgLat_iff y).mp hx, rfl⟩

/-! ## The same lattices as `gamma_two`'s `γ` -/

theorem nrd_oneIQ_mul_vHurwitz (i : Fin 4) : nrd (oneIQ * vHurwitz i) = 2 := by
  fin_cases i <;> simp [nrd, oneIQ, vHurwitz, hurwitzEmbed, toH] <;> norm_num

/-- **`(1 + i)O = γO` on the real lattices** for every `γ` of the form `gamma_two` gives (`γO` the elements of `O` of
even norm): `(1 + i)O ⊆ γO`, both of index `4` in `O`. -/
theorem span_gamma_eq (γ : (ℍ[ℚ, -1, -1])ˣ) (hγq : nrd (γ : ℍ[ℚ, -1, -1]) = 2)
    (hγ : ∀ h : ℍ[ℚ, -1, -1], h ∈ γ • Submodule.span ℤ (Set.range vHurwitz) ↔
      h ∈ Submodule.span ℤ (Set.range vHurwitz) ∧ (h = 0 ∨ 1 ≤ padicValRat 2 (nrd h))) :
    Submodule.span ℤ (Set.range fun i => realEmb ((γ : ℍ[ℚ, -1, -1]) * vHurwitz i)) = hurLat' := by
  have hγv : ∀ i, (γ : ℍ[ℚ, -1, -1]) * vHurwitz i ∈ Submodule.span ℤ (Set.range vHurwitz) := fun i =>
    ((hγ _).mp (Submodule.smul_mem_pointwise_smul (vHurwitz i) γ _ (Submodule.subset_span ⟨i, rfl⟩))).1
  have hspan : ∀ x ∈ γ • Submodule.span ℤ (Set.range vHurwitz),
      x ∈ Submodule.span ℤ (Set.range fun i => (γ : ℍ[ℚ, -1, -1]) * vHurwitz i) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hx
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
    rw [Units.smul_def, smul_eq_mul, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle : hurLat' ≤ Submodule.span ℤ (Set.range fun i => realEmb ((γ : ℍ[ℚ, -1, -1]) * vHurwitz i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine realEmb_mem_span _ (hspan _ ((hγ _).mpr ⟨oneIQ_mul_vHurwitz_mem i, Or.inr ?_⟩))
    rw [nrd_oneIQ_mul_vHurwitz, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.self (by norm_num)]
    norm_num
  have hvγ := det_coordMatrix_mulLeft_ne_zero vHurwitz det_coordMatrix_vHurwitz (γ : ℍ[ℚ, -1, -1])
    (by rw [hγq]; norm_num)
  have hv1 := det_coordMatrix_mulLeft_ne_zero vHurwitz det_coordMatrix_vHurwitz oneIQ (by rw [nrd_oneIQ]; norm_num)
  have iγ := cd_relIndex (by norm_num) (by norm_num) vHurwitz det_coordMatrix_vHurwitz (γ : ℍ[ℚ, -1, -1]) hvγ hγv 2
    (by rw [hγq]; norm_num)
  have i1 := cd_relIndex (by norm_num) (by norm_num) vHurwitz det_coordMatrix_vHurwitz oneIQ hv1
    oneIQ_mul_vHurwitz_mem 2 (by rw [nrd_oneIQ]; norm_num)
  have leγ := cd_le (by norm_num) (by norm_num) vHurwitz det_coordMatrix_vHurwitz (γ : ℍ[ℚ, -1, -1]) hvγ hγv
  rw [range_realBasis, range_realBasis] at iγ i1 leγ
  have hmul := AddSubgroup.relIndex_mul_relIndex _ _ _ (Submodule.toAddSubgroup_mono hle)
    (Submodule.toAddSubgroup_mono leγ)
  rw [iγ, i1] at hmul
  have h1 : hurLat'.toAddSubgroup.relIndex
      (Submodule.span ℤ (Set.range fun i => realEmb ((γ : ℍ[ℚ, -1, -1]) * vHurwitz i))).toAddSubgroup = 1 := by
    have h4 : (2 : ℕ) ^ 2 ≠ 0 := by norm_num
    exact (Nat.mul_eq_right h4).mp hmul
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp h1) hle

/-- **Every Hurwitz modification at `2` has `hurMod`'s lattices**: for `γ` of the form `gamma_two` gives and any `E` with
`IsCdInf vHurwitz γ 2 E`, `E.L = hurMod.L` and `E.L' = hurMod.L'`. -/
theorem hurMod_eq_of_gamma (γ : (ℍ[ℚ, -1, -1])ˣ) (hγq : nrd (γ : ℍ[ℚ, -1, -1]) = 2)
    (hγ : ∀ h : ℍ[ℚ, -1, -1], h ∈ γ • Submodule.span ℤ (Set.range vHurwitz) ↔
      h ∈ Submodule.span ℤ (Set.range vHurwitz) ∧ (h = 0 ∨ 1 ≤ padicValRat 2 (nrd h)))
    (E : InfModification (Fin 4)) (hE : IsCdInf vHurwitz (γ : ℍ[ℚ, -1, -1]) 2 E) :
    E.L = hurMod.L ∧ E.L' = hurMod.L' := by
  obtain ⟨hL, hL', -⟩ := isCdInf_hurMod
  refine ⟨by rw [hE.1, hL], ?_⟩
  rw [hE.2.1, hL', span_gamma_eq γ hγq hγ]

/-- **The restriction, with `gamma_two`'s `γ`.** There is `γ` with `nrd γ = 2` and a Čerednik–Drinfeld modification
`E` of the Hurwitz order at `2` (`IsCdInf vHurwitz γ 2 E`: `down = 2²`, `up = 1`, scale `1/2`, balanced with `∞` as a
leg) whose `L` and `L'` are `octInfMod`'s cut by the Hurwitz line; the line is an isometric quaternion subalgebra and
`octInfMod` has the same leg and scale with `down = 2⁴`. -/
theorem oct_restrict_two :
    (∀ p q : ℍ[ℤ], ofQuatH (p * q) = Oct.mul (ofQuatH p) (ofQuatH q)) ∧ ofQuatH oneI = g ∧
    (∀ y : Fin 4 → ℝ, ∑ k, lineHom y k ^ 2 = ∑ j, y j ^ 2) ∧
    ∃ γ : (ℍ[ℚ, -1, -1])ˣ, nrd (γ : ℍ[ℚ, -1, -1]) = 2 ∧ ∃ E : InfModification (Fin 4),
      IsCdInf vHurwitz (γ : ℍ[ℚ, -1, -1]) 2 E ∧
      E.L.map lineHom = octInfMod.L ⊓ lineHom.range ∧ E.L'.map lineHom = octInfMod.L' ⊓ lineHom.range ∧
      E.legs = octInfMod.legs ∧ E.scale = octInfMod.scale ∧ E.down = 2 ^ 2 ∧ octInfMod.down = 2 ^ 4 := by
  refine ⟨ofQuatH_mul, ofQuatH_oneI, sum_sq_lineHom, ?_⟩
  obtain ⟨-, γ, hγq, hγ⟩ := gamma_two
  rw [← span_vHurwitz] at hγ
  refine ⟨γ, hγq, ?_⟩
  obtain ⟨E, hE⟩ := exists_cdInfMod (by norm_num) (by norm_num) vHurwitz (span_vHurwitz ▸ isOrder_hurwitzOrder) 2 γ
    (by rw [hγq]; norm_num) hγ
  obtain ⟨hEL, hEL'⟩ := hurMod_eq_of_gamma γ hγq hγ E hE
  obtain ⟨r1, r2⟩ := octInfMod_restrict
  refine ⟨E, hE, by rw [hEL, r1], by rw [hEL', r2], by rw [hE.2.2.1]; rfl, ?_, hE.2.2.2.1, octInfMod_down_up.1⟩
  rw [hE.2.2.2.2.2.1]
  show ((2 : ℕ) : ℝ)⁻¹ = 2⁻¹
  norm_num

end RH.OctavianLift
