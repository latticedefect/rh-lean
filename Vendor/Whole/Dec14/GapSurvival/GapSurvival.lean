import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke
import Vendor.Whole.Dec14.Exchange167.Exchange167
import Vendor.Nov01.Ramanujan167
import Vendor.Nov02.EsTower
import Vendor.Whole.Nov11.FiniteMassGap

/-!
# Gap survival, the α domain and the α fixed point at level 167, read through the boost

Tom, 2026-12-14: "put it all in the tree"; and for §5, "the banach. contraction".

`RH.BoostRotation` reads a step of degree `q + 1` under Ramanujan as special relativity at the rapidity `η_q = ½ log q`:
the vacuum is the boost `q + 1 = 2√q cosh η_q`, matter the rotation `λ = 2√q cos θ`. This module reads the thesis's gap,
α and resolvent facts at level 167 that way, on the tree's `B₂(167)` (`B167`) and `B₃(167)` (`B3_167`).

* **§1 Gap survival is the time-dilation bound** (Chapter 15, lines 112–118). The normalised floor
  `(√q − 1)²/(q + 1) = 1 − sech η_q` (`gap_floor_eq`); under Ramanujan `(q + 1 − λ)/(q + 1) ≥ 1 − sech η_q`
  (`normalised_gap_ge`). At 167, from the tree's `L167_ramanujan_abs`: every cusp eigenvalue of `B₂(167)` has
  `(3 − λ)/3 ≥ 1 − 2√2/3` (`gap_survival_two`) and is below `T_min` of every AdS₅ hole (`matter_colder_two`). For
  `q = 3` the tree had no Ramanujan statement; it is cheap the way `brandt167_ramanujan` was: `83·M(12 − B₃²) + 4 m mᵀ
  = L D Lᵀ`, `D ≥ 0`, checked by the kernel (`N3_ldl`, `ramanujan_three`). Then `(4 − λ)/4 ≥ 1 − √3/2`
  (`gap_survival_three`) and AdS₄ (`matter_colder_three`).
* **§2 The α domain is a rapidity ordering** (THE_PICTURE lines 301, 316; Chapter 10 line 1329). At any boost
  `x = 2√q cosh η_x` (every `x ≥ 2√q` is one, `exists_rapidity`): `λ/x = cos θ/cosh η_x` (`decay_ratio_at`), the mode
  factor of `det(I − uB)` is `1 − cos θ/cosh η_x` (`mode_factor`), the Ward factor `1 − (q + 1)/x = 1 − cosh η_q/cosh η_x`
  (`ward_factor`), and `u = 1/x < κ_c = 1/(q + 1)` iff `η_x > η_q` (`below_critical_iff`); in the spectral parameter,
  `x = q^s + q^{1−s} = 2√q cosh((2s − 1)η_q)` and the domain is `s > 1` (`spectral_rapidity`, `alpha_domain_spectral`).
  Under Ramanujan each cusp factor is in `[1 − sech η_x, 1 + sech η_x]`, positive off `η_x = 0` (`cusp_factor_bounds`).
  At 167: `alpha_domain_two`, `alpha_domain_two_x`, `cusp_angle_two`, `alpha_domain_three`.
* **§3 The concentration bound and the doubling defect** (Chapter 15 §15.10.9, lines 1417–1456). For finitely many
  energies, one zero and the rest `≥ d`: `1 − Tr(ρ_t P_E) ≤ (H − 1)e^{−dt}` (`concentration`, and
  `≤ e^{−(dt − log H)}`, `concentration_exp`); the doubling defect `p(t) = 2 log Z(t) − log Z(2t)` is the collision
  entropy `−log Tr ρ_t²` (`doublingDefect_eq`), so `0 ≤ p(t)`, and `p(t) ≤ 2(H − 1)e^{−dt}` (`doublingDefect_le`).
  Instantiated with `d = (√ℓ − 1)²` from `RH.YMDictionary.finite_massGap` on any Brandt level (`massGap_concentration`)
  and at 167 from Ramanujan, `d = (√2 − 1)²` (`concentration_167`, with the vacuum unique: `eigen_three_photon`).
* **§4 The α backbone 144 is the range-6 Hecke harmonic.** `nb6_is_144` is `Tr p₆(B₂(167))`, `p₆ = heckePow 2 · 6`
  (`heckePow_six`, `heckeMat_six`, `trace_p6_two`). For any matrix with row sums `r`, `Tr p_k(T) = p_k(r) +
  Tr p_k(T | cusp)` (`trace_heckeMat_split`, via `cuspMat_mul`, `cuspMat_heckeMat`). At 167: `144 = 127 + 17`, the
  vacuum's `1 + 2 + ⋯ + 64` and the cusp's 17 (`alpha_backbone_split`). The tree's name `nb6` is not the Ihara–Bass
  non-backtracking count: that polynomial is `p₆ − p₄`, trace `144 − 38 = 106` (`trace_p4_two`).
* **§5 The α Banach fixed point in boost form** (Chapter 6 §6.1.1, lines 119–165). The resolvent term `λ/(x − λ)` is
  `cos θ/(cosh η_x − cos θ)`, the vacuum's `cosh η_q/(cosh η_x − cosh η_q)` (`resolvent_boost`,
  `resolvent_boost_of_ramanujan`); `f(β) = c + Σ λ_i/(β − λ_i)` is Lipschitz with `K = Σ|λ_i|/(x₀ − λ_i)²` on
  `[x₀, ∞)` (`alphaMap_lipschitz`), whose hypothesis holds iff `η_{x₀} > η_q` (`poles_below_iff`); Banach on an interval
  (`banach_Icc`, Mathlib's `ContractingWith`). At 167, `δ = 0`: `B₂(167)` is diagonalised over `ℝ` through its
  mass-symmetrisation (`B167_diag`), `f(β) = 137 + Tr[B(βI − B)⁻¹]` (`alpha167_eq_trace`), `|λ_i| ≤ 3`, `f` maps
  `[135, 138]` into itself with `K ≤ 5/1936` (`alpha167_maps`, `contraction167_le`), and its unique fixed point there lies
  in `[137.0315, 137.0322]` and is above the photon in rapidity (`alpha_fixed_point_167`, `alpha167_boost_terms`).

Data entered here: only `L3`, `D3` (the `q = 3` certificate, exact fractions). Everything else is the tree's.
-/

set_option autoImplicit false

namespace RH.GapSurvival

open Real Matrix RH.BoostRotation
open RH.Thesis.Framework.Brandt (B167 B3_167)
open RH.Thesis.Ramanujan167 (brandt167 mass167)

/-! ## 1. Gap survival is the time-dilation bound -/

/-- **The normalised gap floor is one minus the time dilation**: `(√q − 1)²/(q + 1) = 1 − sech η_q`. -/
theorem gap_floor_eq {q : ℝ} (hq : 0 < q) : (√q - 1) ^ 2 / (q + 1) = 1 - 1 / cosh (rapidity q) := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have hq1 : 0 < q + 1 := by linarith
  rw [cosh_rapidity hq, one_div_div]
  field_simp
  linear_combination hss

/-- The floor is positive away from `q = 1`. -/
theorem gap_floor_pos {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : 0 < 1 - 1 / cosh (rapidity q) := by
  have := time_dilation_lt_one hq h1
  linarith

/-- **Gap survival is the time-dilation bound**: under Ramanujan `|λ| ≤ 2√q`, the normalised gap
`(q + 1 − λ)/(q + 1)` is at least `1 − sech η_q`. -/
theorem normalised_gap_ge {q lam : ℝ} (hq : 0 < q) (hR : |lam| ≤ 2 * √q) :
    1 - 1 / cosh (rapidity q) ≤ (q + 1 - lam) / (q + 1) := by
  have hq1 : 0 < q + 1 := by linarith
  have h := decay_le_time_dilation hq hR
  have h2 : lam / (q + 1) ≤ |lam| / (q + 1) := div_le_div_of_nonneg_right (le_abs_self lam) hq1.le
  rw [sub_div, div_self hq1.ne']
  linarith

/-- At `q = 2`: `1 − sech η₂ = 1 − 2√2/3`. -/
theorem floor_two : 1 - 1 / cosh (rapidity 2) = 1 - 2 * √2 / 3 := by
  rw [cosh_rapidity (by norm_num), one_div_div]; norm_num

/-- At `q = 3`: `1 − sech η₃ = 1 − √3/2`. -/
theorem floor_three : 1 - 1 / cosh (rapidity 3) = 1 - √3 / 2 := by
  rw [cosh_rapidity (by norm_num), one_div_div]; ring

/-! ### Level 167 -/

/-- A cusp eigenpair of an integer matrix at level 167: a nonzero real eigenvector, mass-orthogonal to the photon
`mass167` (the tree's `RH.Thesis.Ramanujan167.mass167 = 6/w`). -/
def IsCuspEigen (T : Matrix (Fin 15) (Fin 15) ℤ) (v : Fin 15 → ℝ) (lam : ℝ) : Prop :=
  v ≠ 0 ∧ (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0 ∧ T.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v

/-- The tree's two transcriptions of `B₂(167)` are the same matrix. -/
theorem B167_eq_brandt : B167 = brandt167 := rfl

/-- **Ramanujan at 167, `q = 2`**: the tree's `RH.EsTower.L167_ramanujan_abs` (from the kernel-checked certificate
`RH.Thesis.Ramanujan167.brandt167_ramanujan`). -/
theorem ramanujan_two {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B167 v lam) : |lam| ≤ 2 * √2 :=
  RH.EsTower.L167_ramanujan_abs_vendored v lam h.1 h.2.1 h.2.2

/-- **Gap survival at 167, `q = 2`**: every cusp eigenvalue of `B₂(167)` has normalised gap `(3 − λ)/3` at least
`1 − sech η₂ = 1 − 2√2/3 > 0`. -/
theorem gap_survival_two {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B167 v lam) :
    1 - 1 / cosh (rapidity 2) ≤ (3 - lam) / 3 ∧ 1 - 1 / cosh (rapidity 2) = 1 - 2 * √2 / 3 ∧
      0 < 1 - 1 / cosh (rapidity 2) := by
  have hR := ramanujan_two h
  have := normalised_gap_ge (q := 2) (by norm_num) hR
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at this
  exact ⟨this, floor_two, gap_floor_pos (by norm_num) (by norm_num)⟩

/-- **Matter at 167 is colder than the coldest black hole** (`q = 2`, `AdS₅`): every cusp eigenvalue of `B₂(167)` is
at or below the Hecke temperature `λ(ρ) = 4πRT/(d − 2)` of every AdS₅–Schwarzschild horizon, in particular below
`T_min`, where `λ = 2√2` (`RH.HorizonHecke.matter_le_hecke`, `hecke_min`). -/
theorem matter_colder_two {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B167 v lam) :
    (∀ ρ : ℝ, 0 < ρ → lam ≤ RH.HorizonHecke.hecke 4 ρ) ∧
      lam ≤ RH.HorizonHecke.hecke 4 (1 / √(RH.HorizonHecke.degree 4)) ∧
      RH.HorizonHecke.hecke 4 (1 / √(RH.HorizonHecke.degree 4)) = 2 * √2 := by
  have hR : |lam| ≤ 2 * √(RH.HorizonHecke.degree 4) := by
    rw [RH.HorizonHecke.degree_four]; exact ramanujan_two h
  have hmin : RH.HorizonHecke.hecke 4 (1 / √(RH.HorizonHecke.degree 4)) = 2 * √2 := by
    rw [RH.HorizonHecke.hecke_min (by norm_num), RH.HorizonHecke.degree_four]
  refine ⟨fun ρ hρ => RH.HorizonHecke.matter_le_hecke (by norm_num) hR hρ, ?_, hmin⟩
  exact RH.HorizonHecke.matter_le_hecke (by norm_num) hR
    (one_div_pos.2 (sqrt_pos.2 (RH.HorizonHecke.degree_pos (by norm_num))))

/-! ### `q = 3`: a Ramanujan certificate for `B₃(167)`

The tree has no Ramanujan statement for `B₃(167)`. It is cheap in the way `brandt167_ramanujan` was done for `B₂`:
`N₃ = 83·M(12 − B₃²) + 4·m mᵀ` (`M = diag(mass167)`) is `L D Lᵀ` with `D ≥ 0`, checked over `ℚ` by the kernel. The
coefficient `4 = (q − 1)²` makes the photon a null vector (`83·(12 − 16) + 4·83 = 0`); exactly one pivot, the last, is
`0`. New data here: `L3`, `D3`, computed with exact fractions by `compute/sage/gap_survival/ldl_three.py` and rechecked
from the tree's sources by `compute/sage/gap_survival/gap_survival.py`. -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a photon-free eigenvector the form `a·M(b − B²) + c·m mᵀ` is `a (b − λ²) Σ mᵢ vᵢ²`. -/
theorem qform_gen (m : n → ℝ) (B : Matrix n n ℝ) (a b c lam : ℝ) (v : n → ℝ) (hv : B *ᵥ v = lam • v)
    (hperp : m ⬝ᵥ v = 0) :
    v ⬝ᵥ ((a • (diagonal m * (b • 1 - B * B)) + c • vecMulVec m m) *ᵥ v)
      = a * (b - lam ^ 2) * ∑ i, m i * v i ^ 2 := by
  have hBB : (B * B) *ᵥ v = lam ^ 2 • v := by
    rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, sq]
  rw [add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hBB,
    vecMulVec_mulVec, hperp]
  simp only [dotProduct, mulVec_diagonal, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    MulOpposite.op_zero, zero_smul, smul_zero, Pi.zero_apply, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The form, cast from `ℚ` to `ℝ`. -/
theorem map_form (m : n → ℚ) (B : Matrix n n ℤ) (a b c : ℚ) :
    ((a • (diagonal m * (b • 1 - B.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ))) +
        c • vecMulVec m m).map (Rat.cast : ℚ → ℝ))
      = (a : ℝ) • (diagonal (fun i => (m i : ℝ)) *
          ((b : ℝ) • 1 - B.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ))) +
        (c : ℝ) • vecMulVec (fun i => (m i : ℝ)) (fun i => (m i : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, diagonal_apply, Matrix.sub_apply, Matrix.one_apply]
  split_ifs <;> simp

end General

/-- The unit lower-triangular factor of `N₃`. -/
def L3 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (6/169), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (6/169), (-121/1400), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (6/169), (6/175), (48/1279), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (6/169), (-121/1400), (-121/1279), (-847/8010), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (6/169), (6/175), (-2368/11511), (-847/8010), (-15391/64709), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (6/169), (-121/1400), (-121/1279), (-847/8010), (-15391/64709), (-1385190/3726821), 1, 0, 0, 0, 0, 0, 0, 0, 0;
  (-71/338), (-71/350), (-1156/11511), (29/445), (1116/64709), (165149/3726821), (-2691271/25109320), 1, 0, 0, 0, 0,
    0, 0, 0;
  (-71/338), (-71/350), (-1156/11511), (29/445), (-6894/64709), (26630/3726821), (-180339/25109320),
    (-83697349/189994239), 1, 0, 0, 0, 0, 0, 0;
  (-71/338), (27/700), (-2314/11511), (79/1335), (-14178/64709), (-1405438/3726821), (-287711/627733),
    (-5257060/189994239), (-525706/10629689), 1, 0, 0, 0, 0, 0;
  (6/169), (-121/1400), (311/11511), (-1087/4005), (508/64709), (-150619/532403), (-221515/2510932),
    (-17004290/189994239), (-1700429/10629689), (-10966666/106488297), 1, 0, 0, 0, 0;
  (2/169), (2/175), (16/1279), (-389/2670), (129/64709), (11610/3726821), (10191/2510932), (1651150/63331413),
    (495345/10629689), (4690262/106488297), (-218705986/417425195), 1, 0, 0, 0;
  (-71/338), (-71/350), (244/11511), (-1042/4005), (-7862/64709), (4219/3726821), (-451797/2510932),
    (-55769530/189994239), (-5576953/10629689), (-1610761/11832033), (-122534568/417425195),
    (-197381854/608832237), 1, 0, 0;
  (-77/169), (3/70), (60/1279), (-1069/4005), (1966/64709), (176940/3726821), (77657/1255466),
    (3667780/189994239), (366778/10629689), (-33250034/106488297), (-696496/37947745), (-35950981/46833249),
    (-1102559549/2489541130), 1, 0;
  (6/169), (-29/140), (-4010/11511), (32/445), (-8712/64709), (-266408/3726821), (-141280/627733),
    (-36887240/189994239), (-3688724/10629689), (-52465010/106488297), (-13704637/83485039),
    (55912370/608832237), (-1386981581/2489541130), -1, 1]

/-- The pivots of `N₃`: fourteen positive, the last `0` (the photon). -/
def D3 : Fin 15 → ℚ :=
  ![2028, (697200/169), (2866239/700), (3988980/1279), (5370847/1335), (618652286/194127),
    (12504441360/3726821), (47308565511/12554660), (192333592766/63331413), (26515585953/10629689),
    (69292582370/35496099), (303198454026/417425195), (413263827580/202944079), (468261411333/1244770565), 0]

/-- `N₃ = 83·M(12 − B₃²) + 4·m mᵀ`. -/
def N3 : Matrix (Fin 15) (Fin 15) ℚ :=
  (83 : ℚ) • (diagonal (fun i => (mass167 i : ℚ)) *
    ((12 : ℚ) • 1 - B3_167.map (Int.cast : ℤ → ℚ) * B3_167.map (Int.cast : ℤ → ℚ)))
  + (4 : ℚ) • vecMulVec (fun i => (mass167 i : ℚ)) (fun i => (mass167 i : ℚ))

/-- The certificate, checked by the kernel over `ℚ`. -/
theorem N3_ldl : N3 = L3 * diagonal D3 * L3ᵀ := by decide +kernel

theorem D3_nonneg : ∀ i, 0 ≤ D3 i := by decide +kernel

/-- **Ramanujan at 167, `q = 3`**: a cusp eigenvalue of `B₃(167)` has `λ² ≤ 12 = (2√3)²`. -/
theorem ramanujan_three_sq {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B3_167 v lam) : lam ^ 2 ≤ 12 := by
  obtain ⟨hne, hperp, hv⟩ := h
  have hcast := map_form (fun i => (mass167 i : ℚ)) B3_167 83 12 4
  have hnn := RH.Thesis.Ramanujan167.qform_ldl_nonneg (L3.map (Rat.cast : ℚ → ℝ)) (fun i => (D3 i : ℝ))
    (fun i => by exact_mod_cast D3_nonneg i) v
  rw [← RH.Thesis.Ramanujan167.map_ldl, ← N3_ldl] at hnn
  rw [show N3.map (Rat.cast : ℚ → ℝ) = _ from hcast] at hnn
  simp only [Rat.cast_intCast, Rat.cast_ofNat] at hnn
  rw [qform_gen _ _ _ _ _ lam v hv hperp] at hnn
  have hpos : 0 < ∑ i, (mass167 i : ℝ) * v i ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hne
    have hm : ∀ i, (2 : ℝ) ≤ mass167 i := by
      intro i; have : (2 : ℤ) ≤ mass167 i := by revert i; decide
      exact_mod_cast this
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => (mass167 i : ℝ) * v i ^ 2)
      (fun i _ => mul_nonneg (by linarith [hm i]) (sq_nonneg _)) (Finset.mem_univ j))
    exact mul_pos (by linarith [hm j]) (by positivity)
  nlinarith

/-- `|λ| ≤ 2√3` for every cusp eigenvalue of `B₃(167)`. -/
theorem ramanujan_three {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B3_167 v lam) : |lam| ≤ 2 * √3 := by
  have h2 : (2 * √3) ^ 2 = 12 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  exact abs_le_of_sq_le_sq' (by rw [h2]; exact ramanujan_three_sq h) (by positivity) |> abs_le.mpr

/-- **Gap survival at 167, `q = 3`**: every cusp eigenvalue of `B₃(167)` has normalised gap `(4 − λ)/4` at least
`1 − sech η₃ = 1 − √3/2 > 0`. -/
theorem gap_survival_three {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B3_167 v lam) :
    1 - 1 / cosh (rapidity 3) ≤ (4 - lam) / 4 ∧ 1 - 1 / cosh (rapidity 3) = 1 - √3 / 2 ∧
      0 < 1 - 1 / cosh (rapidity 3) := by
  have := normalised_gap_ge (q := 3) (by norm_num) (ramanujan_three h)
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at this
  exact ⟨this, floor_three, gap_floor_pos (by norm_num) (by norm_num)⟩

/-- **Matter at 167 is colder than the coldest black hole** (`q = 3`, `AdS₄`). -/
theorem matter_colder_three {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B3_167 v lam) :
    (∀ ρ : ℝ, 0 < ρ → lam ≤ RH.HorizonHecke.hecke 3 ρ) ∧
      lam ≤ RH.HorizonHecke.hecke 3 (1 / √(RH.HorizonHecke.degree 3)) ∧
      RH.HorizonHecke.hecke 3 (1 / √(RH.HorizonHecke.degree 3)) = 2 * √3 := by
  have hR : |lam| ≤ 2 * √(RH.HorizonHecke.degree 3) := by
    rw [RH.HorizonHecke.degree_three]; exact ramanujan_three h
  have hmin : RH.HorizonHecke.hecke 3 (1 / √(RH.HorizonHecke.degree 3)) = 2 * √3 := by
    rw [RH.HorizonHecke.hecke_min (by norm_num), RH.HorizonHecke.degree_three]
  refine ⟨fun ρ hρ => RH.HorizonHecke.matter_le_hecke (by norm_num) hR hρ, ?_, hmin⟩
  exact RH.HorizonHecke.matter_le_hecke (by norm_num) hR
    (one_div_pos.2 (sqrt_pos.2 (RH.HorizonHecke.degree_pos (by norm_num))))

/-! ## 2. The α domain is a rapidity ordering

The Wilson determinant of the Brandt graph is `det(I − uB) = Π_a (1 − uλ_a)`, `u = κ = 1/x`, critical at
`κ_c = 1/(q + 1)` (Chapter 10 §10.2, line 1329). Write the point as a boost of the same walk, `x = 2√q cosh η_x`
(every `x ≥ 2√q` is one, `exists_rapidity`). Then `decay_ratio` holds at `x` as at `q + 1`, each mode factor is
`1 − cos θ_a/cosh η_x` and the Ward factor `1 − 3u` is `1 − cosh η_q/cosh η_x`. -/

/-- Every `x ≥ 2√q` is a boost of the walk: `x = 2√q cosh η` with `η ≥ 0`. -/
theorem exists_rapidity {q x : ℝ} (hq : 0 < q) (hx : 2 * √q ≤ x) : ∃ η : ℝ, 0 ≤ η ∧ x = 2 * √q * cosh η := by
  have hs : 0 < 2 * √q := by have := sqrt_pos.2 hq; linarith
  set c := x / (2 * √q) with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ hs]; linarith
  refine ⟨arsinh √(c ^ 2 - 1), arsinh_nonneg_iff.2 (sqrt_nonneg _), ?_⟩
  rw [cosh_arsinh, sq_sqrt (by nlinarith), show 1 + (c ^ 2 - 1) = c ^ 2 by ring,
    sqrt_sq (by linarith), hc]
  field_simp

/-- **`decay_ratio` at any boost**: at `x = 2√q cosh η`, a rotation `λ = 2√q cos θ` has `λ/x = cos θ/cosh η`.
At `η = η_q` this is `RH.BoostRotation.decay_ratio` (`decay_ratio_at_vacuum`). -/
theorem decay_ratio_at {q : ℝ} (hq : 0 < q) (θ η : ℝ) :
    2 * √q * cos θ / (2 * √q * cosh η) = cos θ / cosh η := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hc := cosh_pos η
  field_simp

theorem decay_ratio_at_vacuum {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    2 * √q * cos θ / (2 * √q * cosh (rapidity q)) = 2 * √q * cos θ / (q + 1) := by
  rw [← vacuum_eq hq]

/-- **Each mode factor**: `1 − λ_a/x = 1 − cos θ_a/cosh η_x`. -/
theorem mode_factor {q : ℝ} (hq : 0 < q) (θ η : ℝ) :
    1 - 2 * √q * cos θ / (2 * √q * cosh η) = 1 - cos θ / cosh η := by
  rw [decay_ratio_at hq]

/-- **The Ward factor**: `1 − (q + 1)/x = 1 − cosh η_q/cosh η_x`. -/
theorem ward_factor {q : ℝ} (hq : 0 < q) (η : ℝ) :
    1 - (q + 1) / (2 * √q * cosh η) = 1 - cosh (rapidity q) / cosh η := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hc := cosh_pos η
  rw [vacuum_eq hq]
  field_simp

/-- **The α domain is a rapidity ordering**: `u = 1/x < κ_c = 1/(q + 1)` iff `η_x > η_q` (`q ≥ 1`, `η_x ≥ 0`). -/
theorem below_critical_iff {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η) :
    1 / (2 * √q * cosh η) < 1 / (q + 1) ↔ rapidity q < η := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 hq0
  have hx : 0 < 2 * √q * cosh η := by have := cosh_pos η; positivity
  have hηq : 0 ≤ rapidity q := by unfold rapidity; have := Real.log_nonneg hq; linarith
  rw [one_div_lt_one_div hx (by linarith), vacuum_eq hq0, mul_lt_mul_iff_right₀ (by positivity),
    cosh_lt_cosh, abs_of_nonneg hηq, abs_of_nonneg hη]

/-- The Ward factor is positive exactly on the α domain. -/
theorem ward_factor_pos_iff {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η) :
    0 < 1 - (q + 1) / (2 * √q * cosh η) ↔ rapidity q < η := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 hq0
  have hx : 0 < 2 * √q * cosh η := by have := cosh_pos η; positivity
  rw [← below_critical_iff hq hη, sub_pos, div_lt_one hx, one_div_lt_one_div hx (by linarith)]

/-- **Under Ramanujan the sign of every cusp factor is fixed**: `1 − sech η_x ≤ 1 − λ/x ≤ 1 + sech η_x`. -/
theorem cusp_factor_bounds {q lam : ℝ} (hq : 0 < q) (hR : |lam| ≤ 2 * √q) (η : ℝ) :
    1 - 1 / cosh η ≤ 1 - lam / (2 * √q * cosh η) ∧ 1 - lam / (2 * √q * cosh η) ≤ 1 + 1 / cosh η := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hc := cosh_pos η
  have hx : 0 < 2 * √q * cosh η := by positivity
  have e : 2 * √q / (2 * √q * cosh η) = 1 / cosh η := by field_simp
  have h1 : lam / (2 * √q * cosh η) ≤ 2 * √q / (2 * √q * cosh η) :=
    div_le_div_of_nonneg_right ((le_abs_self lam).trans hR) hx.le
  have h2 : -(2 * √q) / (2 * √q * cosh η) ≤ lam / (2 * √q * cosh η) :=
    div_le_div_of_nonneg_right (by linarith [neg_abs_le lam]) hx.le
  rw [neg_div, e] at h2
  rw [e] at h1
  constructor <;> linarith

/-- `1 − sech η > 0` for `η ≠ 0`. -/
theorem one_sub_sech_pos {η : ℝ} (hη : η ≠ 0) : 0 < 1 - 1 / cosh η := by
  have := one_lt_cosh.2 hη
  rw [sub_pos, div_lt_one (by linarith)]; exact this

/-- On the α domain every cusp factor is at least `1 − sech η_x > 0`. -/
theorem cusp_factor_pos {q lam η : ℝ} (hq : 1 ≤ q) (hR : |lam| ≤ 2 * √q) (hη : rapidity q < η) :
    0 < 1 - 1 / cosh η ∧ 1 - 1 / cosh η ≤ 1 - lam / (2 * √q * cosh η) := by
  have hηq : 0 ≤ rapidity q := by unfold rapidity; have := Real.log_nonneg hq; linarith
  exact ⟨one_sub_sech_pos (by linarith), (cusp_factor_bounds (by linarith) hR η).1⟩

/-- **The α domain at 167, `q = 2`**: for `η_x > η₂` (`x = 2√2 cosh η_x > 3`, `u = 1/x < κ_c = 1/3`) the Ward factor
`1 − 3/x` is positive and every cusp factor `1 − λ/x` of `det(I − uB₂(167))` is at least `1 − sech η_x > 0`. -/
theorem alpha_domain_two {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B167 v lam) {η : ℝ}
    (hη : rapidity 2 < η) :
    1 / (2 * √2 * cosh η) < 1 / 3 ∧ 0 < 1 - 3 / (2 * √2 * cosh η) ∧
      0 < 1 - 1 / cosh η ∧ 1 - 1 / cosh η ≤ 1 - lam / (2 * √2 * cosh η) := by
  have hη0 : 0 ≤ η := le_trans (by unfold rapidity; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith)
    hη.le
  have h1 := (below_critical_iff (q := 2) (by norm_num) hη0).2 hη
  have h2 := (ward_factor_pos_iff (q := 2) (by norm_num) hη0).2 hη
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h1 h2
  exact ⟨h1, h2, cusp_factor_pos (q := 2) (by norm_num) (ramanujan_two h) hη⟩

/-- At 167 every cusp factor is a rotation over the boost: `λ = 2√2 cos θ` and `1 − λ/x = 1 − cos θ/cosh η_x`. -/
theorem cusp_angle_two {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B167 v lam) (η : ℝ) :
    ∃ θ : ℝ, lam = 2 * √2 * cos θ ∧ 1 - lam / (2 * √2 * cosh η) = 1 - cos θ / cosh η := by
  obtain ⟨θ, hθ⟩ := angle_of_ramanujan (q := 2) (by norm_num) (ramanujan_two h)
  exact ⟨θ, hθ, by rw [hθ, mode_factor (by norm_num)]⟩

/-- **The spectral parameter is a rapidity**: `q^s + q^{1−s} = 2√q cosh((2s − 1)η_q)` (Chapter 11's tree coordinate
`x = 2^s + 2^{1−s}` at `q = 2`). -/
theorem spectral_rapidity {q : ℝ} (hq : 0 < q) (s : ℝ) :
    q ^ s + q ^ (1 - s) = 2 * √q * cosh ((2 * s - 1) * rapidity q) := by
  rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hq, cosh_eq, ← exp_rapidity hq]
  have e1 : Real.log q * s = rapidity q + (2 * s - 1) * rapidity q := by unfold rapidity; ring
  have e2 : Real.log q * (1 - s) = rapidity q + -((2 * s - 1) * rapidity q) := by unfold rapidity; ring
  rw [e1, e2, exp_add, exp_add]
  ring

/-- **The α domain in the spectral parameter** (THE_PICTURE §9b): for `q > 1` and `s ≥ ½`, the point
`x = q^s + q^{1−s}` is sub-critical, `1/x < 1/(q + 1)`, exactly when `s > 1`, beyond the tree's unitary dual. -/
theorem alpha_domain_spectral {q s : ℝ} (hq : 1 < q) (hs : 1 / 2 ≤ s) :
    1 / (q ^ s + q ^ (1 - s)) < 1 / (q + 1) ↔ 1 < s := by
  have hq0 : 0 < q := by linarith
  have hηq : 0 < rapidity q := by unfold rapidity; have := Real.log_pos hq; linarith
  rw [spectral_rapidity hq0, below_critical_iff hq.le (by nlinarith)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The same in the coordinate `x`: for `x > 3` every factor of `det(I − B₂(167)/x)` on the cusp is at least
`1 − 2√2/x > 0`, and the Ward factor `1 − 3/x` is positive. -/
theorem alpha_domain_two_x {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B167 v lam) {x : ℝ} (hx : 3 < x) :
    0 < 1 - 3 / x ∧ 0 < 1 - 2 * √2 / x ∧ 1 - 2 * √2 / x ≤ 1 - lam / x := by
  have hx0 : 0 < x := by linarith
  have hs : 2 * √2 < 3 := by
    have : √2 < 3 / 2 := by
      rw [sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hR := ramanujan_two h
  refine ⟨by rw [sub_pos, div_lt_one hx0]; exact hx, by rw [sub_pos, div_lt_one hx0]; linarith, ?_⟩
  have : lam / x ≤ 2 * √2 / x := div_le_div_of_nonneg_right ((le_abs_self lam).trans hR) hx0.le
  linarith

/-- **The α domain at 167, `q = 3`** (`κ_c = 1/4`, `x = 2√3 cosh η_x > 4`). -/
theorem alpha_domain_three {v : Fin 15 → ℝ} {lam : ℝ} (h : IsCuspEigen B3_167 v lam) {η : ℝ}
    (hη : rapidity 3 < η) :
    1 / (2 * √3 * cosh η) < 1 / 4 ∧ 0 < 1 - 4 / (2 * √3 * cosh η) ∧
      0 < 1 - 1 / cosh η ∧ 1 - 1 / cosh η ≤ 1 - lam / (2 * √3 * cosh η) := by
  have hη0 : 0 ≤ η := le_trans (by unfold rapidity; have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num); linarith)
    hη.le
  have h1 := (below_critical_iff (q := 3) (by norm_num) hη0).2 hη
  have h2 := (ward_factor_pos_iff (q := 3) (by norm_num) hη0).2 hη
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at h1 h2
  exact ⟨h1, h2, cusp_factor_pos (q := 3) (by norm_num) (ramanujan_three h) hη⟩

/-! ## 3. The concentration bound and the doubling defect

Chapter 15 §15.10.9 (lines 1417–1456): for a finite spectrum `{0} ∪ [d, ∞)` with `H` states the Gibbs state
`ρ_t = e^{−tL}/Z(t)` puts weight `1/Z(t)` on the vacuum, so `1 − Tr(ρ_t P_E) ≤ (H − 1)e^{−dt}`. The doubling defect
`p(t) = 2 log Z(t) − log Z(2t)` is the collision (Rényi-2) entropy `−log Tr ρ_t²` of the same state
(`doublingDefect_eq`), so it is `≥ 0`, and it is at most `2(H − 1)e^{−dt}`. Stated for a finite family of energies. -/

section Concentration

variable {ι : Type*} [Fintype ι]

/-- The partition function `Z(t) = Σ_i e^{−t E_i}`. -/
noncomputable def partition (E : ι → ℝ) (t : ℝ) : ℝ := ∑ i, exp (-(t * E i))

/-- The weight of state `i` in the Gibbs state `ρ_t`. -/
noncomputable def gibbs (E : ι → ℝ) (t : ℝ) (i : ι) : ℝ := exp (-(t * E i)) / partition E t

/-- The doubling defect `p(t) = 2 log Z(t) − log Z(2t)`. -/
noncomputable def doublingDefect (E : ι → ℝ) (t : ℝ) : ℝ :=
  2 * Real.log (partition E t) - Real.log (partition E (2 * t))

variable {E : ι → ℝ} {i₀ : ι} {d t : ℝ}

theorem partition_eq [DecidableEq ι] (h0 : E i₀ = 0) (t : ℝ) :
    partition E t = 1 + ∑ i ∈ Finset.univ.erase i₀, exp (-(t * E i)) := by
  unfold partition
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), h0, mul_zero, neg_zero, exp_zero]

theorem one_le_partition (h0 : E i₀ = 0) (t : ℝ) : 1 ≤ partition E t := by
  classical
  rw [partition_eq h0]
  have : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, exp (-(t * E i)) :=
    Finset.sum_nonneg fun i _ => (exp_pos _).le
  linarith

theorem partition_pos (h0 : E i₀ = 0) (t : ℝ) : 0 < partition E t :=
  lt_of_lt_of_le one_pos (one_le_partition h0 t)

/-- `Z(t) − 1 ≤ (H − 1)e^{−dt}` for `t ≥ 0`. -/
theorem partition_sub_one_le (h0 : E i₀ = 0) (hgap : ∀ i, i ≠ i₀ → d ≤ E i) (ht : 0 ≤ t) :
    partition E t - 1 ≤ ((Fintype.card ι : ℝ) - 1) * exp (-(d * t)) := by
  classical
  rw [partition_eq h0, add_sub_cancel_left]
  have hle : ∀ i ∈ Finset.univ.erase i₀, exp (-(t * E i)) ≤ exp (-(d * t)) := by
    intro i hi
    apply exp_le_exp.2
    have := hgap i (Finset.ne_of_mem_erase hi)
    nlinarith
  calc ∑ i ∈ Finset.univ.erase i₀, exp (-(t * E i))
      ≤ ∑ _i ∈ Finset.univ.erase i₀, exp (-(d * t)) := Finset.sum_le_sum hle
    _ = ((Fintype.card ι : ℝ) - 1) * exp (-(d * t)) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
          Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i₀⟩), Nat.cast_one]

/-- The vacuum's weight in `ρ_t` is `Tr(ρ_t P_E) = 1/Z(t)`. -/
theorem gibbs_vacuum (h0 : E i₀ = 0) (t : ℝ) : gibbs E t i₀ = 1 / partition E t := by
  rw [gibbs, h0, mul_zero, neg_zero, exp_zero]

/-- `ρ_t` is a probability vector. -/
theorem gibbs_sum (h0 : E i₀ = 0) (t : ℝ) : ∑ i, gibbs E t i = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (partition_pos h0 t).ne'

/-- **The concentration bound**: `1 − Tr(ρ_t P_E) ≤ (H − 1)e^{−dt}`. -/
theorem concentration (h0 : E i₀ = 0) (hgap : ∀ i, i ≠ i₀ → d ≤ E i) (ht : 0 ≤ t) :
    1 - gibbs E t i₀ ≤ ((Fintype.card ι : ℝ) - 1) * exp (-(d * t)) := by
  have hZ := one_le_partition h0 t
  have hZ0 : 0 < partition E t := by linarith
  rw [gibbs_vacuum h0]
  have h1 : 1 - 1 / partition E t ≤ partition E t - 1 := by
    rw [sub_le_iff_le_add]
    have : 1 / partition E t + partition E t ≥ 2 := by
      rw [ge_iff_le, div_add' _ _ _ hZ0.ne', le_div_iff₀ hZ0]
      nlinarith [sq_nonneg (partition E t - 1)]
    linarith
  exact h1.trans (partition_sub_one_le h0 hgap ht)

/-- The bound in the form of the two limits: `1 − Tr(ρ_t P_E) ≤ e^{−(dt − log H)}`. A uniform concentration as
`H → ∞` needs `dt − log H → ∞`. -/
theorem concentration_exp (h0 : E i₀ = 0) (hgap : ∀ i, i ≠ i₀ → d ≤ E i) (ht : 0 ≤ t) :
    1 - gibbs E t i₀ ≤ exp (-(d * t - Real.log (Fintype.card ι))) := by
  have hH : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine (concentration h0 hgap ht).trans ?_
  rw [show -(d * t - Real.log (Fintype.card ι)) = Real.log (Fintype.card ι) + -(d * t) by ring, exp_add,
    exp_log hH]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-- `Σ_i ρ_i² = Z(2t)/Z(t)²`: the purity of `ρ_t`. -/
theorem purity (t : ℝ) : ∑ i, gibbs E t i ^ 2 = partition E (2 * t) / partition E t ^ 2 := by
  unfold gibbs
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  congr 1
  unfold partition
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← exp_nat_mul]
  congr 1; push_cast; ring

/-- **The doubling defect is the collision entropy of `ρ_t`**: `p(t) = −log Σ_i ρ_i²`. -/
theorem doublingDefect_eq (h0 : E i₀ = 0) (t : ℝ) :
    doublingDefect E t = -Real.log (∑ i, gibbs E t i ^ 2) := by
  have hZ := partition_pos h0 t
  have hZ2 := partition_pos h0 (2 * t)
  rw [purity, Real.log_div hZ2.ne' (by positivity), Real.log_pow, doublingDefect]
  push_cast; ring

/-- `Z(2t) ≤ Z(t)²`. -/
theorem partition_two_le (h0 : E i₀ = 0) (t : ℝ) : partition E (2 * t) ≤ partition E t ^ 2 := by
  have hZ := partition_pos h0 t
  have h := purity (E := E) t
  have hle : ∑ i, gibbs E t i ^ 2 ≤ 1 := by
    calc ∑ i, gibbs E t i ^ 2 ≤ (∑ i, gibbs E t i) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => div_nonneg (exp_pos _).le hZ.le
      _ = 1 := by rw [gibbs_sum h0, one_pow]
  rw [h, div_le_one (by positivity)] at hle
  exact hle

/-- The doubling defect is nonnegative. -/
theorem doublingDefect_nonneg (h0 : E i₀ = 0) (t : ℝ) : 0 ≤ doublingDefect E t := by
  have hZ := partition_pos h0 t
  have hZ2 := partition_pos h0 (2 * t)
  have := Real.log_le_log hZ2 (partition_two_le h0 t)
  rw [Real.log_pow] at this
  unfold doublingDefect
  push_cast at this
  linarith

/-- **The doubling defect bound**: `p(t) ≤ 2(H − 1)e^{−dt}`. -/
theorem doublingDefect_le (h0 : E i₀ = 0) (hgap : ∀ i, i ≠ i₀ → d ≤ E i) (ht : 0 ≤ t) :
    doublingDefect E t ≤ 2 * (((Fintype.card ι : ℝ) - 1) * exp (-(d * t))) := by
  have hZ := one_le_partition h0 t
  have hZ2 := one_le_partition h0 (2 * t)
  have hlog2 : 0 ≤ Real.log (partition E (2 * t)) := Real.log_nonneg hZ2
  have hlog : Real.log (partition E t) ≤ partition E t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have := partition_sub_one_le h0 hgap ht
  unfold doublingDefect
  linarith

end Concentration

/-! ### Instantiation: the Jaffe–Witten gap of a Brandt level

`RH.YMDictionary.finite_massGap`: on a Brandt level `B`, at a prime `ℓ ∤ p`, `H_ℓ = (ℓ + 1) − T_ℓ` has kernel the photon
line and every other eigenvalue real and `≥ (√ℓ − 1)²`. So any linearly independent family of eigenvectors of `H_ℓ`
with the vacuum at `i₀` has energies in `{0} ∪ [(√ℓ − 1)², ∞)`, with the vacuum the only zero. -/

/-- Two members of a linearly independent family are never on one line. -/
theorem not_parallel {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] {w : ι → M}
    (hli : LinearIndependent K w) {i j : ι} (hij : i ≠ j) {u : M} {c d : K} (hi : w i = c • u)
    (hj : w j = d • u) : False := by
  classical
  have hd : d ≠ 0 := by
    rintro rfl
    exact hli.ne_zero j (by rw [hj, zero_smul])
  have hsum : ∑ k ∈ ({i, j} : Finset ι), (fun k => if k = i then d else -c) k • w k = 0 := by
    rw [Finset.sum_pair hij]
    simp only [if_true, if_neg hij.symm]
    rw [hi, hj, smul_smul, smul_smul, neg_mul, neg_smul, mul_comm, add_neg_cancel]
  have := linearIndependent_iff'.1 hli {i, j} (fun k => if k = i then d else -c) hsum i
    (Finset.mem_insert_self _ _)
  simp only [if_true] at this
  exact hd this

/-- **The gap hypotheses from `finite_massGap`.** -/
theorem massGap_energies {p : ℕ} (B : RH.BrandtTower p) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    {ι : Type*} (w : ι → Fin B.H → ℂ) (hli : LinearIndependent ℂ w) (Eℓ : ι → ℂ)
    (hE : ∀ i, RH.KreinLanger.ham B ℓ *ᵥ w i = Eℓ i • w i) (i₀ : ι) (h0 : Eℓ i₀ = 0) :
    (Eℓ i₀).re = 0 ∧ ∀ i, i ≠ i₀ → (√(ℓ : ℝ) - 1) ^ 2 ≤ (Eℓ i).re := by
  classical
  obtain ⟨-, -, hker, -, hspec⟩ := RH.YMDictionary.finite_massGap B hℓ hℓp
  refine ⟨by simp [h0], fun i hi => ?_⟩
  rcases hspec (w i) (hli.ne_zero i) (Eℓ i) (hE i) with hz | ⟨-, hlo, -⟩
  · obtain ⟨c, hc⟩ := (hker (w i)).1 (by rw [hE i, hz, zero_smul])
    obtain ⟨c₀, hc₀⟩ := (hker (w i₀)).1 (by rw [hE i₀, h0, zero_smul])
    exact (not_parallel hli hi hc hc₀).elim
  · exact hlo

/-- **The concentration and doubling bounds on a Brandt level**, with `d = (√ℓ − 1)²` from `finite_massGap`: for a
linearly independent family of eigenvectors of `H_ℓ` (an eigenbasis has `H = card ι` members) with the vacuum at `i₀`,
the Gibbs state of the energies concentrates on the vacuum, `1 − ρ_t(vacuum) ≤ (H − 1)e^{−(√ℓ − 1)² t}`, and the
doubling defect lies in `[0, 2(H − 1)e^{−(√ℓ − 1)² t}]`. -/
theorem massGap_concentration {p : ℕ} (B : RH.BrandtTower p) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    {ι : Type*} [Fintype ι] (w : ι → Fin B.H → ℂ) (hli : LinearIndependent ℂ w) (Eℓ : ι → ℂ)
    (hE : ∀ i, RH.KreinLanger.ham B ℓ *ᵥ w i = Eℓ i • w i) (i₀ : ι) (h0 : Eℓ i₀ = 0) {t : ℝ} (ht : 0 ≤ t) :
    1 - gibbs (fun i => (Eℓ i).re) t i₀ ≤ ((Fintype.card ι : ℝ) - 1) * exp (-((√(ℓ : ℝ) - 1) ^ 2 * t)) ∧
      0 ≤ doublingDefect (fun i => (Eℓ i).re) t ∧
      doublingDefect (fun i => (Eℓ i).re) t ≤
        2 * (((Fintype.card ι : ℝ) - 1) * exp (-((√(ℓ : ℝ) - 1) ^ 2 * t))) := by
  obtain ⟨h0', hgap⟩ := massGap_energies B hℓ hℓp w hli Eℓ hE i₀ h0
  exact ⟨concentration (E := fun i => (Eℓ i).re) h0' hgap ht,
    doublingDefect_nonneg (E := fun i => (Eℓ i).re) h0' t,
    doublingDefect_le (E := fun i => (Eℓ i).re) h0' hgap ht⟩

/-! ### Instantiation at level 167, from Ramanujan

At 167 the same bounds hold for the real Brandt matrix itself, with `d = (√2 − 1)²` from `L167_ramanujan_abs`:
the energies are `3 − λ_i` (the Laplacian `L = 3I − B₂(167)` of §15.10.9), the photon is the only vacuum, and every
other eigenvector is a cusp eigenvector. -/

theorem photon_mulVec : B167.map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • fun _ => (1 : ℝ) := by
  funext i
  have h := RH.Exchange167.rowsum_two i
  simp only [mulVec, dotProduct, Matrix.map_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast h

theorem photon_vecMul_cast (j : Fin 15) :
    ∑ i, (mass167 i : ℝ) * (B167 i j : ℝ) = 3 * (mass167 j : ℝ) := by
  have h : ∀ j : Fin 15, ∑ i, mass167 i * B167 i j = 3 * mass167 j := by decide +kernel
  exact_mod_cast h j

/-- An eigenvector of `B₂(167)` with eigenvalue `λ ≠ 3` is mass-orthogonal to the photon. -/
theorem perp_of_ne_three {v : Fin 15 → ℝ} {lam : ℝ} (hv : B167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hl : lam ≠ 3) : (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0 := by
  have h : (fun i => (mass167 i : ℝ)) ⬝ᵥ (B167.map (Int.cast : ℤ → ℝ) *ᵥ v) =
      3 * ((fun i => (mass167 i : ℝ)) ⬝ᵥ v) := by
    rw [dotProduct_mulVec]
    simp only [dotProduct, vecMul, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (v j) * photon_vecMul_cast j
  rw [hv, dotProduct_smul, smul_eq_mul] at h
  have : (lam - 3) * ((fun i => (mass167 i : ℝ)) ⬝ᵥ v) = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hl)

/-- **At 167 the vacuum is unique**: the `3`-eigenspace of `B₂(167)` is the photon line (by Ramanujan). -/
theorem eigen_three_photon {v : Fin 15 → ℝ} (hv : B167.map (Int.cast : ℤ → ℝ) *ᵥ v = (3 : ℝ) • v) :
    ∃ c : ℝ, v = c • fun _ => (1 : ℝ) := by
  set m : Fin 15 → ℝ := fun i => (mass167 i : ℝ) with hm
  have hm83 : m ⬝ᵥ (fun _ => (1 : ℝ)) = 83 := by
    have : ∑ i, (mass167 i : ℝ) = 83 := by exact_mod_cast RH.Exchange167.mass_sum
    simpa [dotProduct, hm] using this
  set c := (m ⬝ᵥ v) / 83 with hc
  refine ⟨c, ?_⟩
  by_contra hne
  have hw : v - c • (fun _ => (1 : ℝ)) ≠ 0 := sub_ne_zero.2 hne
  have hperp : m ⬝ᵥ (v - c • fun _ => (1 : ℝ)) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hm83, smul_eq_mul, hc]; ring
  have hev : B167.map (Int.cast : ℤ → ℝ) *ᵥ (v - c • fun _ => (1 : ℝ)) = (3 : ℝ) • (v - c • fun _ => (1 : ℝ)) := by
    rw [mulVec_sub, mulVec_smul, photon_mulVec, hv, smul_sub, smul_comm]
  have := ramanujan_two ⟨hw, hperp, hev⟩
  have h8 : (2 * √2) ^ 2 = 8 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  have h3 : (3 : ℝ) ≤ 2 * √2 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this; exact this
  nlinarith [sqrt_nonneg 2]

/-- **The gap hypotheses at 167**: for a linearly independent family of real eigenvectors of `B₂(167)` with the vacuum
at `i₀`, the energies `3 − λ_i` are `0` at `i₀` and at least `(√2 − 1)²` elsewhere. -/
theorem energies_167 {ι : Type*} (v : ι → Fin 15 → ℝ) (hli : LinearIndependent ℝ v) (lam : ι → ℝ)
    (hev : ∀ i, B167.map (Int.cast : ℤ → ℝ) *ᵥ v i = lam i • v i) (i₀ : ι) (h0 : lam i₀ = 3) :
    3 - lam i₀ = 0 ∧ ∀ i, i ≠ i₀ → (√2 - 1) ^ 2 ≤ 3 - lam i := by
  refine ⟨by rw [h0]; ring, fun i hi => ?_⟩
  by_cases hl : lam i = 3
  · obtain ⟨c, hc⟩ := eigen_three_photon (by rw [hev i, hl])
    obtain ⟨c₀, hc₀⟩ := eigen_three_photon (by rw [hev i₀, h0])
    exact (not_parallel hli hi hc hc₀).elim
  · have hR := ramanujan_two ⟨hli.ne_zero i, perp_of_ne_three (hev i) hl, hev i⟩
    have := gap_ge (q := 2) (by norm_num) ((le_abs_self _).trans hR)
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at this
    exact this

/-- **Concentration at 167**: the Gibbs state of `L = 3I − B₂(167)` on a linearly independent family of eigenvectors
(an eigenbasis has 15) concentrates on the photon, `1 − ρ_t(vacuum) ≤ (H − 1)e^{−(√2 − 1)² t}`, and its doubling
defect lies in `[0, 2(H − 1)e^{−(√2 − 1)² t}]`. -/
theorem concentration_167 {ι : Type*} [Fintype ι] (v : ι → Fin 15 → ℝ) (hli : LinearIndependent ℝ v)
    (lam : ι → ℝ) (hev : ∀ i, B167.map (Int.cast : ℤ → ℝ) *ᵥ v i = lam i • v i) (i₀ : ι) (h0 : lam i₀ = 3)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - gibbs (fun i => 3 - lam i) t i₀ ≤ ((Fintype.card ι : ℝ) - 1) * exp (-((√2 - 1) ^ 2 * t)) ∧
      0 ≤ doublingDefect (fun i => 3 - lam i) t ∧
      doublingDefect (fun i => 3 - lam i) t ≤ 2 * (((Fintype.card ι : ℝ) - 1) * exp (-((√2 - 1) ^ 2 * t))) := by
  obtain ⟨h0', hgap⟩ := energies_167 v hli lam hev i₀ h0
  exact ⟨concentration (E := fun i => 3 - lam i) h0' hgap ht,
    doublingDefect_nonneg (E := fun i => 3 - lam i) h0' t,
    doublingDefect_le (E := fun i => 3 - lam i) h0' hgap ht⟩

/-! ## 4. The α backbone 144 is the range-6 Hecke harmonic

`nb6_is_144` is `Tr(B⁶) − 10 Tr(B⁴) + 24 Tr(B²) − 8·15 = 144` at `B = B₂(167)`. The polynomial is Hecke's recursion at
`q = 2` taken six times, `p₆ = heckePow 2 · 6` (`heckePow_six`, `heckeMat_six`): gluing six times at the prime 2. For any
matrix with constant row sums `r`, the trace of `p_k(T)` splits into the vacuum's `p_k(r)` and the trace on the cusp
(`trace_heckeMat_split`, through `cuspMat` of `RH.Exchange167`). At 167 the vacuum gives `p₆(3) = 1 + 2 + ⋯ + 64 = 127`
(`heckePow_vacuum`) and the cusp gives `17` (`alpha_backbone_split`). -/

section Harmonic

variable {R : Type*} [CommRing R]

/-- Hecke's recursion in a commutative ring: `a₀ = 1`, `a₁ = λ`, `a_{k+2} = λ a_{k+1} − q a_k` (over `ℝ` it is
`RH.BoostRotation.heckePow`, `heckePow_eq_heckeSeq`). -/
def heckeSeq (q lam : R) : ℕ → R
  | 0 => 1
  | 1 => lam
  | k + 2 => lam * heckeSeq q lam (k + 1) - q * heckeSeq q lam k

theorem heckePow_eq_heckeSeq (q lam : ℝ) (k : ℕ) : heckePow q lam k = heckeSeq q lam k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckePow, heckeSeq]
    | 1, _ => simp [heckePow, heckeSeq]
    | k + 2, ih =>
      simp only [heckePow, heckeSeq]
      rw [ih (k + 1) (by omega), ih k (by omega)]

theorem heckeSeq_cast (q lam : ℤ) (k : ℕ) : ((heckeSeq q lam k : ℤ) : ℝ) = heckeSeq (q : ℝ) (lam : ℝ) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckeSeq]
    | 1, _ => simp [heckeSeq]
    | k + 2, ih =>
      simp only [heckeSeq]
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]

/-- **`p₆ = heckePow 2 · 6`**: `p₆(λ) = λ⁶ − 10λ⁴ + 24λ² − 8`. -/
theorem heckePow_six (lam : ℝ) : heckePow 2 lam 6 = lam ^ 6 - 10 * lam ^ 4 + 24 * lam ^ 2 - 8 := by
  simp only [heckePow]; ring

/-- Gluing `k` times at one prime, on a matrix: `P₀ = 1`, `P₁ = T`, `P_{k+2} = T P_{k+1} − q P_k`. -/
def heckeMat {ι : Type*} [Fintype ι] [DecidableEq ι] (q : R) (T : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | 1 => T
  | k + 2 => T * heckeMat q T (k + 1) - q • heckeMat q T k

/-- **The vacuum at range `k`**: if every row of `T` sums to `r`, every row of `p_k(T)` sums to `p_k(r)`. -/
theorem heckeMat_rowsum {ι : Type*} [Fintype ι] [DecidableEq ι] (q : R) (T : Matrix ι ι R) (r : R)
    (hr : ∀ i, ∑ j, T i j = r) (k : ℕ) : ∀ i, ∑ j, heckeMat q T k i j = heckeSeq q r k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ =>
      intro i
      simp [heckeMat, heckeSeq, Matrix.one_apply]
    | 1, _ => exact hr
    | k + 2, ih =>
      intro i
      simp only [heckeMat, heckeSeq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ih (k + 1) (by omega), ih k (by omega), ← Finset.sum_mul, hr]

end Harmonic

section CuspAlgebra

open RH.Exchange167 (cuspMat cuspMat_apply)

variable {R : Type*} [CommRing R] {n : ℕ}

theorem cuspMat_sub (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : cuspMat (A - B) = cuspMat A - cuspMat B := by
  ext i k; simp only [cuspMat_apply, Matrix.sub_apply]; ring

theorem cuspMat_smul (c : R) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : cuspMat (c • A) = c • cuspMat A := by
  ext i k; simp only [cuspMat_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem cuspMat_one : cuspMat (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1 := by
  ext i k
  simp only [cuspMat_apply, Matrix.one_apply, Fin.castSucc_inj, (Fin.castSucc_ne_last k).symm, if_false, sub_zero]

/-- **`cuspMat` is multiplicative** when the left factor has constant row sums: the action on the degree-zero vectors
of a product is the product of the actions. -/
theorem cuspMat_mul (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : R) (hA : ∀ i, ∑ j, A i j = s) :
    cuspMat (A * B) = cuspMat A * cuspMat B := by
  ext i k
  have hi := hA i.castSucc
  have hl := hA (Fin.last n)
  rw [Fin.sum_univ_castSucc] at hi hl
  have e : (cuspMat A * cuspMat B) i k =
      ∑ j : Fin n, A i.castSucc j.castSucc * B j.castSucc k.castSucc -
        (∑ j : Fin n, A i.castSucc j.castSucc) * B (Fin.last n) k.castSucc -
        ∑ j : Fin n, A (Fin.last n) j.castSucc * B j.castSucc k.castSucc +
        (∑ j : Fin n, A (Fin.last n) j.castSucc) * B (Fin.last n) k.castSucc := by
    simp only [Matrix.mul_apply, cuspMat_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  rw [e, cuspMat_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  linear_combination (B (Fin.last n) k.castSucc) * (hi - hl)

/-- **The trace splits into the vacuum and the cusp**: if every row of `A` sums to `s`, `Tr A = s + Tr(cuspMat A)`. -/
theorem trace_eq_add_trace_cuspMat (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : R) (hs : ∀ i, ∑ j, A i j = s) :
    A.trace = s + (cuspMat A).trace := by
  have hl := hs (Fin.last n)
  rw [Fin.sum_univ_castSucc] at hl
  simp only [Matrix.trace, Matrix.diag, cuspMat_apply, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc]
  linear_combination hl

/-- `p_k` commutes with passing to the cusp. -/
theorem cuspMat_heckeMat (q : R) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r : R) (hr : ∀ i, ∑ j, T i j = r)
    (k : ℕ) : cuspMat (heckeMat q T k) = heckeMat q (cuspMat T) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp only [heckeMat, cuspMat_one]
    | 1, _ => rfl
    | k + 2, ih =>
      simp only [heckeMat]
      rw [cuspMat_sub, cuspMat_smul, cuspMat_mul T _ r hr, ih (k + 1) (by omega), ih k (by omega)]

/-- **The split of the range-`k` harmonic**: for `T` with constant row sums `r`,
`Tr p_k(T) = p_k(r) + Tr p_k(T | cusp)`. -/
theorem trace_heckeMat_split (q : R) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r : R) (hr : ∀ i, ∑ j, T i j = r)
    (k : ℕ) : (heckeMat q T k).trace = heckeSeq q r k + (heckeMat q (cuspMat T) k).trace := by
  rw [trace_eq_add_trace_cuspMat _ _ (heckeMat_rowsum q T r hr k), cuspMat_heckeMat q T r hr k]

end CuspAlgebra

section Level167

open RH.Exchange167 (cuspMat)

/-- `p₆` on a matrix: `heckeMat 2 T 6 = T⁶ − 10T⁴ + 24T² − 8`. -/
theorem heckeMat_six {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℤ) :
    heckeMat (2 : ℤ) T 6 = T ^ 6 - (10 : ℤ) • T ^ 4 + (24 : ℤ) • T ^ 2 - (8 : ℤ) • 1 := by
  simp only [heckeMat]
  noncomm_ring

/-- `p₄` on a matrix: `heckeMat 2 T 4 = T⁴ − 6T² + 4`. -/
theorem heckeMat_four {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℤ) :
    heckeMat (2 : ℤ) T 4 = T ^ 4 - (6 : ℤ) • T ^ 2 + (4 : ℤ) • 1 := by
  simp only [heckeMat]
  noncomm_ring

/-- **The α backbone is the range-6 harmonic**: `Tr p₆(B₂(167)) = 144` (the tree's `nb6_is_144`). -/
theorem trace_p6_two : (heckeMat (2 : ℤ) B167 6).trace = 144 := by
  rw [heckeMat_six, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have := RH.Thesis.Framework.Brandt.nb6_is_144
  simp only [smul_eq_mul]
  push_cast
  linarith

/-- The vacuum's share: `p₆(3) = 1 + 2 + ⋯ + 64 = 127` (`heckePow_vacuum` at `q = 2`, `k = 6`). -/
theorem vacuum_p6 : heckeSeq (2 : ℤ) 3 6 = 127 ∧ heckePow 2 (2 + 1) 6 = ∑ j ∈ Finset.range 7, (2 : ℝ) ^ j ∧
    ∑ j ∈ Finset.range 7, (2 : ℝ) ^ j = 127 := by
  refine ⟨by decide, heckePow_vacuum 2 6, by norm_num [Finset.sum_range_succ]⟩

/-- **The split at 167**: `144 = 127 + 17`, the vacuum's `p₆(3) = 127` and the cusp's `Tr p₆(B₂(167) | cusp) = 17`,
the sum of `p₆(λ)` over the 14 cusp eigenvalues. -/
theorem alpha_backbone_split :
    (heckeMat (2 : ℤ) B167 6).trace = heckeSeq (2 : ℤ) 3 6 + (heckeMat (2 : ℤ) (cuspMat B167) 6).trace ∧
      (heckeMat (2 : ℤ) B167 6).trace = 144 ∧ heckeSeq (2 : ℤ) 3 6 = 127 ∧
      (heckeMat (2 : ℤ) (cuspMat B167) 6).trace = 17 := by
  have hsplit := trace_heckeMat_split (2 : ℤ) B167 3 RH.Exchange167.rowsum_two 6
  have h144 := trace_p6_two
  have h127 : heckeSeq (2 : ℤ) 3 6 = 127 := vacuum_p6.1
  refine ⟨hsplit, h144, h127, ?_⟩
  rw [h144, h127] at hsplit
  linarith

/-- The range-4 harmonic: `Tr p₄(B₂(167)) = 278 − 6·50 + 4·15 = 38`. (So the non-backtracking polynomial
`p₆ − p₄` of the Ihara–Bass recursion has trace `106`, not `144`: the tree's name `nb6` is the Hecke harmonic.) -/
theorem trace_p4_two : (heckeMat (2 : ℤ) B167 4).trace = 38 := by
  rw [heckeMat_four, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, RH.Thesis.Framework.Brandt.b167_four_trace, RH.Thesis.Framework.Brandt.b167_sq_trace]
  decide

end Level167

/-! ## 5. The α Banach fixed point in boost form

Chapter 6 §6.1.1 (`06_alpha/chapter.md` lines 119–165): `α⁻¹` is the fixed point of
`f(β) = 137 + Tr[B(βI − B)⁻¹] + δ`, `B = B₂(167)`. On a spectrum `{q + 1} ∪ {λ_a}` the resolvent is
`Σ λ/(β − λ)`; at `β = 2√q cosh η_β` each cusp term is the rotation over its lag behind the fixed point's boost,
`cos θ_a/(cosh η_β − cos θ_a)`, and the vacuum term is `cosh η_q/(cosh η_β − cosh η_q)` (`resolvent_boost`). On
`[x₀, ∞)` above every pole, `f` is Lipschitz with `K = Σ|λ_i|/(x₀ − λ_i)²` (`alphaMap_lipschitz`); the poles are all
below `x₀` exactly when `η_{x₀} > η_q`, the fixed point hotter than Hawking–Page (`poles_below_iff`). -/

section Banach

/-- `c a/(c b − c a) = a/(b − a)` for `c ≠ 0`. -/
theorem scale_ratio {c a b : ℝ} (hc : c ≠ 0) : c * a / (c * b - c * a) = a / (b - a) := by
  rw [← mul_sub, mul_div_mul_left _ _ hc]

/-- **A resolvent term is a rotation over its lag**: at `x = 2√q cosh η`, `λ = 2√q cos θ`,
`λ/(x − λ) = cos θ/(cosh η − cos θ)`. -/
theorem resolvent_term {q : ℝ} (hq : 0 < q) (θ η : ℝ) :
    2 * √q * cos θ / (2 * √q * cosh η - 2 * √q * cos θ) = cos θ / (cosh η - cos θ) :=
  scale_ratio (by have := sqrt_pos.2 hq; positivity)

/-- **The vacuum term**: `(q + 1)/(x − (q + 1)) = cosh η_q/(cosh η − cosh η_q)`. -/
theorem resolvent_vacuum {q : ℝ} (hq : 0 < q) (η : ℝ) :
    (q + 1) / (2 * √q * cosh η - (q + 1)) = cosh (rapidity q) / (cosh η - cosh (rapidity q)) := by
  rw [vacuum_eq hq]
  exact scale_ratio (by have := sqrt_pos.2 hq; positivity)

/-- **The resolvent as lags**, for a spectrum `{q + 1} ∪ {2√q cos θ_a}` at `x = 2√q cosh η`. -/
theorem resolvent_boost {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) (θ : ι → ℝ) (η : ℝ) :
    (q + 1) / (2 * √q * cosh η - (q + 1)) +
        ∑ a, 2 * √q * cos (θ a) / (2 * √q * cosh η - 2 * √q * cos (θ a)) =
      cosh (rapidity q) / (cosh η - cosh (rapidity q)) + ∑ a, cos (θ a) / (cosh η - cos (θ a)) := by
  rw [resolvent_vacuum hq]
  congr 1
  exact Finset.sum_congr rfl fun a _ => resolvent_term hq (θ a) η

/-- The same for a spectrum given by its values under Ramanujan `|λ_a| ≤ 2√q`: each value has an angle. -/
theorem resolvent_boost_of_ramanujan {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) (lam : ι → ℝ)
    (hR : ∀ a, |lam a| ≤ 2 * √q) (η : ℝ) :
    ∃ θ : ι → ℝ, (∀ a, lam a = 2 * √q * cos (θ a)) ∧
      (q + 1) / (2 * √q * cosh η - (q + 1)) + ∑ a, lam a / (2 * √q * cosh η - lam a) =
        cosh (rapidity q) / (cosh η - cosh (rapidity q)) + ∑ a, cos (θ a) / (cosh η - cos (θ a)) := by
  choose θ hθ using fun a => angle_of_ramanujan hq (hR a)
  refine ⟨θ, hθ, ?_⟩
  rw [← resolvent_boost hq θ η]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [hθ a]

/-- The α map at the eigenvalue level: `f(β) = c + Σ_i λ_i/(β − λ_i)`. With `c = 137` and `λ` the spectrum of
`B₂(167)` it is Chapter 6's map with `δ = 0` (`alpha167_eq_trace`). -/
noncomputable def alphaMap {ι : Type*} [Fintype ι] (c : ℝ) (lam : ι → ℝ) (β : ℝ) : ℝ :=
  c + ∑ i, lam i / (β - lam i)

/-- The contraction constant on `[x₀, ∞)`: `K = Σ_i |λ_i|/(x₀ − λ_i)²`. -/
noncomputable def contractionConst {ι : Type*} [Fintype ι] (lam : ι → ℝ) (x₀ : ℝ) : ℝ :=
  ∑ i, |lam i| / (x₀ - lam i) ^ 2

/-- One term: `|λ/(x − λ) − λ/(y − λ)| ≤ |λ|/(x₀ − λ)² · |x − y|` for `x, y ≥ x₀ > λ`. -/
theorem term_lipschitz {lam x₀ x y : ℝ} (h0 : lam < x₀) (hx : x₀ ≤ x) (hy : x₀ ≤ y) :
    |lam / (x - lam) - lam / (y - lam)| ≤ |lam| / (x₀ - lam) ^ 2 * |x - y| := by
  have ha : 0 < x₀ - lam := by linarith
  have hxl : 0 < x - lam := by linarith
  have hyl : 0 < y - lam := by linarith
  have e : lam / (x - lam) - lam / (y - lam) = lam * (y - x) / ((x - lam) * (y - lam)) := by
    field_simp; ring
  have hden : (x₀ - lam) ^ 2 ≤ (x - lam) * (y - lam) := by nlinarith
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hxl hyl), abs_sub_comm y x, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- **The contraction criterion**: for `x, y ≥ x₀` above every pole, `|f(x) − f(y)| ≤ K|x − y|`,
`K = Σ|λ_i|/(x₀ − λ_i)²`. -/
theorem alphaMap_lipschitz {ι : Type*} [Fintype ι] (c : ℝ) (lam : ι → ℝ) {x₀ x y : ℝ} (h0 : ∀ i, lam i < x₀)
    (hx : x₀ ≤ x) (hy : x₀ ≤ y) :
    |alphaMap c lam x - alphaMap c lam y| ≤ contractionConst lam x₀ * |x - y| := by
  unfold alphaMap contractionConst
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => term_lipschitz (h0 i) hx hy)

/-- `x₀ = 2√q cosh η₀` is above the photon `q + 1` iff `η₀ > η_q` (`q ≥ 1`, `η₀ ≥ 0`). -/
theorem above_photon_iff {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η) : q + 1 < 2 * √q * cosh η ↔ rapidity q < η := by
  have hq0 : 0 < q := by linarith
  have hx : 0 < 2 * √q * cosh η := by have := sqrt_pos.2 hq0; have := cosh_pos η; positivity
  rw [← below_critical_iff hq hη, one_div_lt_one_div hx (by linarith)]

/-- **The poles are all below `x₀` exactly when `η₀ > η_q`**: for a spectrum with the vacuum `q + 1` at `i₀` and
Ramanujan cusp values elsewhere, the hypothesis of `alphaMap_lipschitz` holds at `x₀ = 2√q cosh η₀` iff the boost of
`x₀` exceeds the vacuum's: the fixed point hotter than the Hawking–Page point. -/
theorem poles_below_iff {ι : Type*} {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η) (lam : ι → ℝ) (i₀ : ι)
    (hvac : lam i₀ = q + 1) (hR : ∀ i, i ≠ i₀ → |lam i| ≤ 2 * √q) :
    (∀ i, lam i < 2 * √q * cosh η) ↔ rapidity q < η := by
  rw [← above_photon_iff hq hη]
  refine ⟨fun h => hvac ▸ h i₀, fun h i => ?_⟩
  by_cases hi : i = i₀
  · rw [hi, hvac]; exact h
  · have hss : √q ^ 2 = q := sq_sqrt (by linarith)
    have hamgm : 2 * √q ≤ q + 1 := by nlinarith [sq_nonneg (√q - 1)]
    linarith [(le_abs_self (lam i)).trans (hR i hi)]

/-- **Banach on a closed interval**: a self-map of `[a, b]` with a Lipschitz constant `K < 1` has exactly one fixed
point there, and the iteration from every start in `[a, b]` converges to it. -/
theorem banach_Icc {f : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hmaps : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc a b)
    (hK1 : K < 1) (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y|) :
    ∃ x, x ∈ Set.Icc a b ∧ f x = x ∧ (∀ y ∈ Set.Icc a b, f y = y → y = x) ∧
      ∀ y ∈ Set.Icc a b, Filter.Tendsto (fun n => f^[n] y) Filter.atTop (nhds x) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.2 hab⟩⟩
  have : CompleteSpace (Set.Icc a b) := isClosed_Icc.completeSpace_coe
  let g : Set.Icc a b → Set.Icc a b := fun x => ⟨f x, hmaps x x.2⟩
  have hg : ContractingWith (Real.toNNReal K) g := by
    refine ⟨Real.toNNReal_lt_one.2 hK1, LipschitzWith.of_dist_le' fun x y => ?_⟩
    simp only [Subtype.dist_eq, Real.dist_eq, g]
    exact hlip x x.2 y y.2
  set p := ContractingWith.fixedPoint g hg
  have hp : g p = p := hg.fixedPoint_isFixedPt
  have hfp : f p = p := congrArg Subtype.val hp
  refine ⟨p, p.2, hfp, fun y hy hfy => ?_, fun y hy => ?_⟩
  · have h := hlip y hy p p.2
    rw [hfy, hfp] at h
    have h0 : |y - (p : ℝ)| ≤ 0 := by nlinarith [abs_nonneg (y - (p : ℝ))]
    have := abs_nonpos_iff.1 h0
    linarith
  · have hit : ∀ n, ((g^[n] ⟨y, hy⟩ : Set.Icc a b) : ℝ) = f^[n] y := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have := (continuous_subtype_val.tendsto p).comp (hg.tendsto_iterate_fixedPoint ⟨y, hy⟩)
    simpa [Function.comp_def, hit] using this

end Banach

/-! ### At level 167, with no digits (`δ = 0`)

`B₂(167)` is self-adjoint for the mass weights, so `S = M^{1/2} B M^{−1/2}` is symmetric and the spectral theorem
gives `B = P diag(λ) P⁻¹` with 15 real eigenvalues `spec167` (`B167_diag`). Then `Tr[B(βI − B)⁻¹] = Σ λ_i/(β − λ_i)`
(`alpha167_eq_trace`), every `|λ_i| ≤ 3` (the photon, or a cusp value under Ramanujan), and on `[135, 138]` the map is a
self-map with `K ≤ 45/132² = 5/1936` (Chapter 6's constant). Its fixed point is unique there, lies in
`[137.0315, 137.0322]` (from `Tr B = 4`, `Tr B² = 50`), and is above the photon in rapidity. -/

section Spectrum

/-- **The resolvent of a diagonalised matrix**: if `B = P diag(d) Q` with `Q P = 1` and `β` is not an eigenvalue,
`Tr[B(βI − B)⁻¹] = Σ_i d_i/(β − d_i)`. -/
theorem trace_resolvent_of_diag {n : Type*} [Fintype n] [DecidableEq n] (B P Q : Matrix n n ℝ) (d : n → ℝ)
    (hQP : Q * P = 1) (hB : B = P * diagonal d * Q) (β : ℝ) (hβ : ∀ i, d i ≠ β) :
    (B * (β • (1 : Matrix n n ℝ) - B)⁻¹).trace = ∑ i, d i / (β - d i) := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have hdiag : diagonal (fun i => β - d i) = β • (1 : Matrix n n ℝ) - diagonal d := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hsub : β • (1 : Matrix n n ℝ) - B = P * diagonal (fun i => β - d i) * Q := by
    rw [hB, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ]
  have hD : diagonal (fun i => β - d i) * diagonal (fun i => 1 / (β - d i)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have : β - d i ≠ 0 := sub_ne_zero.2 (hβ i).symm
    field_simp
  have hX : (β • (1 : Matrix n n ℝ) - B) * (P * diagonal (fun i => 1 / (β - d i)) * Q) = 1 := by
    rw [hsub]
    calc P * diagonal (fun i => β - d i) * Q * (P * diagonal (fun i => 1 / (β - d i)) * Q)
        = P * diagonal (fun i => β - d i) * (Q * P) * diagonal (fun i => 1 / (β - d i)) * Q := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQP, Matrix.mul_one, Matrix.mul_assoc P, hD, Matrix.mul_one, hPQ]
  rw [Matrix.inv_eq_right_inv hX, hB]
  calc (P * diagonal d * Q * (P * diagonal (fun i => 1 / (β - d i)) * Q)).trace
      = (P * (diagonal d * diagonal (fun i => 1 / (β - d i))) * Q).trace := by
        rw [show P * diagonal d * Q * (P * diagonal (fun i => 1 / (β - d i)) * Q)
            = P * diagonal d * (Q * P) * diagonal (fun i => 1 / (β - d i)) * Q by simp only [Matrix.mul_assoc],
          hQP, Matrix.mul_one, Matrix.mul_assoc P]
    _ = ((Q * P) * (diagonal d * diagonal (fun i => 1 / (β - d i)))).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ i, d i / (β - d i) := by
        rw [hQP, Matrix.one_mul, diagonal_mul_diagonal, Matrix.trace_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- `B₂(167)` over `ℝ`. -/
noncomputable abbrev BR : Matrix (Fin 15) (Fin 15) ℝ := B167.map (Int.cast : ℤ → ℝ)

theorem mass167_pos_real (i : Fin 15) : (0 : ℝ) < mass167 i := by
  have : ∀ i, 0 < mass167 i := by decide +kernel
  exact_mod_cast this i

/-- `√mᵢ`. -/
noncomputable def sqm (i : Fin 15) : ℝ := √(mass167 i : ℝ)

theorem sqm_pos (i : Fin 15) : 0 < sqm i := sqrt_pos.2 (mass167_pos_real i)

theorem sqm_mul_self (i : Fin 15) : sqm i * sqm i = mass167 i := mul_self_sqrt (mass167_pos_real i).le

/-- The symmetrisation `S = M^{1/2} B₂(167) M^{−1/2}`. -/
noncomputable def S167 : Matrix (Fin 15) (Fin 15) ℝ := Matrix.of fun i j => sqm i * (B167 i j : ℝ) / sqm j

theorem S167_herm : S167.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, S167, Matrix.of_apply]
  have hb : (mass167 j : ℝ) * B167 j i = mass167 i * B167 i j := by
    exact_mod_cast RH.Exchange167.photon_balance_two j i
  rw [div_eq_div_iff (sqm_pos i).ne' (sqm_pos j).ne']
  linear_combination (B167 j i : ℝ) * sqm_mul_self j - (B167 i j : ℝ) * sqm_mul_self i + hb

/-- The 15 real eigenvalues of `B₂(167)` (those of its symmetrisation). -/
noncomputable def spec167 : Fin 15 → ℝ := S167_herm.eigenvalues

/-- The eigenvector matrix of the symmetrisation. -/
noncomputable def U167 : Matrix (Fin 15) (Fin 15) ℝ := (S167_herm.eigenvectorUnitary : Matrix (Fin 15) (Fin 15) ℝ)

theorem S167_mul_U : S167 * U167 = U167 * diagonal spec167 := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have h := congrFun (S167_herm.mulVec_eigenvectorBasis j) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [U167, Matrix.IsHermitian.eigenvectorUnitary_apply, spec167]
  rw [h, mul_comm]

/-- `P = M^{−1/2} U`. -/
noncomputable def P167 : Matrix (Fin 15) (Fin 15) ℝ := diagonal (fun i => 1 / sqm i) * U167

/-- `Q = Uᵀ M^{1/2}`. -/
noncomputable def Q167 : Matrix (Fin 15) (Fin 15) ℝ := star U167 * diagonal sqm

theorem Q_mul_P : Q167 * P167 = 1 := by
  have hD : diagonal sqm * diagonal (fun i => 1 / sqm i) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have := (sqm_pos i).ne'
    field_simp
  rw [Q167, P167, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal sqm), hD, Matrix.one_mul]
  exact Unitary.coe_star_mul_self S167_herm.eigenvectorUnitary

theorem BR_mul_P : BR * P167 = P167 * diagonal spec167 := by
  have h1 : BR * diagonal (fun i => 1 / sqm i) = diagonal (fun i => 1 / sqm i) * S167 := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [BR, Matrix.map_apply, S167, Matrix.of_apply]
    have := (sqm_pos i).ne'
    field_simp
  rw [P167, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, S167_mul_U, Matrix.mul_assoc]

/-- **`B₂(167)` is diagonalised**: `B = P diag(λ) Q`, `Q P = 1`. -/
theorem B167_diag : BR = P167 * diagonal spec167 * Q167 := by
  have hPQ : P167 * Q167 = 1 := mul_eq_one_comm.1 Q_mul_P
  calc BR = BR * (P167 * Q167) := by rw [hPQ, Matrix.mul_one]
    _ = P167 * diagonal spec167 * Q167 := by rw [← Matrix.mul_assoc, BR_mul_P]

/-- Each `spec167 i` is an eigenvalue of `B₂(167)` with a real eigenvector. -/
theorem spec167_eigen (i : Fin 15) :
    P167 *ᵥ Pi.single i 1 ≠ 0 ∧ BR *ᵥ (P167 *ᵥ Pi.single i 1) = spec167 i • (P167 *ᵥ Pi.single i 1) := by
  constructor
  · intro h
    have h1 : Q167 *ᵥ (P167 *ᵥ Pi.single i (1 : ℝ)) = Pi.single i 1 := by
      rw [mulVec_mulVec, Q_mul_P, one_mulVec]
    rw [h, mulVec_zero] at h1
    have := congrFun h1 i
    simp at this
  · rw [mulVec_mulVec, BR_mul_P, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul]
    congr 1
    funext k
    simp [Pi.single_apply]

/-- **Every eigenvalue of `B₂(167)` has `|λ| ≤ 3`**: the photon, or a cusp value under Ramanujan. -/
theorem abs_spec167_le (i : Fin 15) : |spec167 i| ≤ 3 := by
  obtain ⟨hne, hev⟩ := spec167_eigen i
  by_cases h3 : spec167 i = 3
  · rw [h3]; norm_num
  · have hR := ramanujan_two ⟨hne, perp_of_ne_three hev h3, hev⟩
    have : 2 * √2 ≤ 3 := by
      have : √2 ≤ 3 / 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
      linarith
    linarith

/-- The α map at 167 with no digits: `f(β) = 137 + Σ_i λ_i/(β − λ_i)` over the spectrum of `B₂(167)`. -/
noncomputable def alpha167 (β : ℝ) : ℝ := alphaMap 137 spec167 β

/-- **It is Chapter 6's map**: `f(β) = 137 + Tr[B₂(167)(βI − B₂(167))⁻¹]` for `β > 3`. -/
theorem alpha167_eq_trace {β : ℝ} (hβ : 3 < β) :
    alpha167 β = 137 + (BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace := by
  rw [trace_resolvent_of_diag BR P167 Q167 spec167 Q_mul_P B167_diag β fun i h => by
    have := (le_abs_self (spec167 i)).trans (abs_spec167_le i); linarith]
  rfl

end Spectrum

section Fixed167

theorem spec167_le (i : Fin 15) : spec167 i ≤ 3 := (le_abs_self _).trans (abs_spec167_le i)

theorem sum_const_fin15 (c : ℝ) : ∑ _i : Fin 15, c = 15 * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- `|λ/(β − λ)| ≤ 3/132` for `|λ| ≤ 3`, `β ≥ 135`. -/
theorem abs_term_le {lam β : ℝ} (hl : |lam| ≤ 3) (hβ : 135 ≤ β) : |lam / (β - lam)| ≤ 3 / 132 := by
  have h1 : lam ≤ 3 := (le_abs_self _).trans hl
  have hpos : 0 < β - lam := by linarith
  rw [abs_div, abs_of_pos hpos]
  exact div_le_div₀ (by norm_num) hl (by norm_num) (by linarith)

/-- **`f` maps `[135, 138]` into itself**: `|Tr[B(βI − B)⁻¹]| ≤ 15·3/132 < 1`. -/
theorem alpha167_maps (β : ℝ) (hβ : β ∈ Set.Icc (135 : ℝ) 138) : alpha167 β ∈ Set.Icc (135 : ℝ) 138 := by
  have hsum : |∑ i, spec167 i / (β - spec167 i)| ≤ 15 * (3 / 132) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => abs_term_le (abs_spec167_le i) hβ.1).trans (sum_const_fin15 _).le)
  have := abs_le.1 hsum
  unfold alpha167 alphaMap
  constructor <;> linarith [this.1, this.2]

/-- **The contraction constant at 167**: `K = Σ|λ_i|/(135 − λ_i)² ≤ 15·3/132² = 5/1936`. -/
theorem contraction167_le : contractionConst spec167 135 ≤ 5 / 1936 := by
  unfold contractionConst
  calc ∑ i, |spec167 i| / (135 - spec167 i) ^ 2 ≤ ∑ _i : Fin 15, (3 : ℝ) / 132 ^ 2 :=
        Finset.sum_le_sum fun i _ => div_le_div₀ (by norm_num) (abs_spec167_le i) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (by linarith [spec167_le i]) 2)
    _ = 5 / 1936 := by rw [sum_const_fin15]; norm_num

theorem alpha167_lipschitz {x y : ℝ} (hx : 135 ≤ x) (hy : 135 ≤ y) :
    |alpha167 x - alpha167 y| ≤ 5 / 1936 * |x - y| :=
  (alphaMap_lipschitz 137 spec167 (fun i => by linarith [spec167_le i]) hx hy).trans
    (mul_le_mul_of_nonneg_right contraction167_le (abs_nonneg _))

/-! The window: `λ/(β − λ) = λ/β + λ²/β² + λ³/(β²(β − λ))`, `Σλ = Tr B = 4`, `Σλ² = Tr B² = 50`. -/

theorem trace_conj {n : Type*} [Fintype n] [DecidableEq n] (P Q M : Matrix n n ℝ) (hQP : Q * P = 1) :
    (P * M * Q).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

theorem sum_spec167 : ∑ i, spec167 i = 4 := by
  have h1 : BR.trace = ∑ i, spec167 i := by
    rw [B167_diag, trace_conj _ _ _ Q_mul_P, Matrix.trace_diagonal]
  have h2 : BR.trace = 4 := by
    have h := RH.Thesis.Framework.Brandt.b167_trace
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply] at h ⊢
    exact_mod_cast h
  rw [← h1, h2]

theorem sum_sq_spec167 : ∑ i, spec167 i ^ 2 = 50 := by
  have hPQ : P167 * Q167 = 1 := mul_eq_one_comm.1 Q_mul_P
  have h1 : (BR * BR).trace = ∑ i, spec167 i ^ 2 := by
    have e : BR * BR = P167 * (diagonal spec167 * diagonal spec167) * Q167 := by
      conv_lhs => rw [B167_diag]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q167 P167, Q_mul_P, Matrix.one_mul]
    rw [e, trace_conj _ _ _ Q_mul_P, diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (BR * BR).trace = 50 := by
    have h := RH.Thesis.Framework.Brandt.b167_sq_trace
    rw [sq] at h
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, Matrix.mul_apply] at h ⊢
    exact_mod_cast h
  rw [← h1, h2]

theorem term_expand {lam β : ℝ} (hβ : β ≠ 0) (hl : β - lam ≠ 0) :
    lam / (β - lam) = lam / β + lam ^ 2 / β ^ 2 + lam ^ 3 / (β ^ 2 * (β - lam)) := by
  field_simp; ring

theorem abs_tail_le {lam β : ℝ} (hl : |lam| ≤ 3) (hβ : 3 < β) :
    |lam ^ 3 / (β ^ 2 * (β - lam))| ≤ 27 / (β ^ 2 * (β - 3)) := by
  have h1 : lam ≤ 3 := (le_abs_self _).trans hl
  have hpos : 0 < β - 3 := by linarith
  have hl' : 0 < β - lam := by linarith
  have hden : 0 < β ^ 2 * (β - lam) := by positivity
  rw [abs_div, abs_of_pos hden, abs_pow]
  refine div_le_div₀ (by norm_num) ?_ (by positivity) ?_
  · calc |lam| ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hl 3
      _ = 27 := by norm_num
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- `f(β) = 137 + 4/β + 50/β² + E`, `|E| ≤ 405/(β²(β − 3))`. -/
theorem alpha167_expand {β : ℝ} (hβ : 3 < β) :
    |alpha167 β - (137 + 4 / β + 50 / β ^ 2)| ≤ 405 / (β ^ 2 * (β - 3)) := by
  have hβ0 : β ≠ 0 := by linarith
  have hsplit : alpha167 β = 137 + (∑ i, spec167 i) / β + (∑ i, spec167 i ^ 2) / β ^ 2 +
      ∑ i, spec167 i ^ 3 / (β ^ 2 * (β - spec167 i)) := by
    unfold alpha167 alphaMap
    rw [Finset.sum_div, Finset.sum_div]
    rw [Finset.sum_congr rfl fun i _ => term_expand (lam := spec167 i) hβ0 (by linarith [spec167_le i])]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  rw [hsplit, sum_spec167, sum_sq_spec167, show 137 + 4 / β + 50 / β ^ 2 +
      ∑ i, spec167 i ^ 3 / (β ^ 2 * (β - spec167 i)) - (137 + 4 / β + 50 / β ^ 2) =
      ∑ i, spec167 i ^ 3 / (β ^ 2 * (β - spec167 i)) by ring]
  calc |∑ i, spec167 i ^ 3 / (β ^ 2 * (β - spec167 i))|
      ≤ ∑ i, |spec167 i ^ 3 / (β ^ 2 * (β - spec167 i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 15, 27 / (β ^ 2 * (β - 3)) :=
        Finset.sum_le_sum fun i _ => abs_tail_le (abs_spec167_le i) hβ
    _ = 405 / (β ^ 2 * (β - 3)) := by rw [sum_const_fin15]; ring

/-- **The certified window maps into itself**: `f([137.0315, 137.0322]) ⊆ [137.0315, 137.0322]`. -/
theorem alpha167_window_maps (β : ℝ) (hβ : β ∈ Set.Icc (1370315 / 10000 : ℝ) (1370322 / 10000)) :
    alpha167 β ∈ Set.Icc (1370315 / 10000 : ℝ) (1370322 / 10000) := by
  obtain ⟨ha, hb⟩ := hβ
  have h3 : 3 < β := by linarith
  have hE := abs_le.1 (alpha167_expand h3)
  have hβ0 : 0 < β := by linarith
  have e1 : 4 / (1370322 / 10000 : ℝ) ≤ 4 / β := div_le_div_of_nonneg_left (by norm_num) hβ0 hb
  have e2 : 4 / β ≤ 4 / (1370315 / 10000 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have e3 : 50 / (1370322 / 10000 : ℝ) ^ 2 ≤ 50 / β ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hβ0.le hb 2)
  have e4 : 50 / β ^ 2 ≤ 50 / (1370315 / 10000 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) ha 2)
  have e5 : 405 / (β ^ 2 * (β - 3)) ≤ 405 / ((1370315 / 10000 : ℝ) ^ 2 * (1370315 / 10000 - 3)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 2) (by linarith) (by norm_num) (by positivity))
  have n1 : (1370315 / 10000 : ℝ) ≤ 137 + 4 / (1370322 / 10000) + 50 / (1370322 / 10000) ^ 2 -
      405 / ((1370315 / 10000 : ℝ) ^ 2 * (1370315 / 10000 - 3)) := by norm_num
  have n2 : 137 + 4 / (1370315 / 10000 : ℝ) + 50 / (1370315 / 10000) ^ 2 +
      405 / ((1370315 / 10000 : ℝ) ^ 2 * (1370315 / 10000 - 3)) ≤ 1370322 / 10000 := by norm_num
  constructor <;> linarith [hE.1, hE.2]

/-- **The α fixed point at 167, `δ = 0`.** `f(β) = 137 + Tr[B₂(167)(βI − B₂(167))⁻¹]` has exactly one fixed point
`β*` in `[135, 138]`, reached by iteration from every start there; `β* ∈ [137.0315, 137.0322]` (Sage: `137.03186702…`);
and `β* = 2√2 cosh η` with `η > η₂`: the fixed point is above the photon, hotter than Hawking–Page. -/
theorem alpha_fixed_point_167 :
    ∃ β : ℝ, β ∈ Set.Icc (135 : ℝ) 138 ∧ alpha167 β = β ∧
      (∀ y ∈ Set.Icc (135 : ℝ) 138, alpha167 y = y → y = β) ∧
      (∀ y ∈ Set.Icc (135 : ℝ) 138, Filter.Tendsto (fun n => alpha167^[n] y) Filter.atTop (nhds β)) ∧
      β = 137 + (BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace ∧
      β ∈ Set.Icc (1370315 / 10000 : ℝ) (1370322 / 10000) ∧
      ∃ η : ℝ, rapidity 2 < η ∧ β = 2 * √2 * cosh η := by
  obtain ⟨β, hβ, hfix, huniq, hconv⟩ := banach_Icc (f := alpha167) (a := 135) (b := 138) (K := 5 / 1936)
    (by norm_num) alpha167_maps (by norm_num) fun x hx y hy => alpha167_lipschitz hx.1 hy.1
  obtain ⟨w, hw, hwfix, -, -⟩ := banach_Icc (f := alpha167) (a := 1370315 / 10000) (b := 1370322 / 10000)
    (K := 5 / 1936) (by norm_num) alpha167_window_maps (by norm_num)
    fun x hx y hy => alpha167_lipschitz (by linarith [hx.1]) (by linarith [hy.1])
  have hwβ : w = β := huniq w ⟨by linarith [hw.1], by linarith [hw.2]⟩ hwfix
  have h3 : 3 < β := by linarith [hβ.1]
  have hs : 2 * √2 ≤ β := by
    have : √2 ≤ 3 / 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    linarith
  obtain ⟨η, hη0, hηβ⟩ := exists_rapidity (q := 2) (by norm_num) hs
  refine ⟨β, hβ, hfix, huniq, hconv, ?_, hwβ ▸ hw, η, ?_, hηβ⟩
  · rw [← alpha167_eq_trace h3, hfix]
  · rw [← above_photon_iff (q := 2) (by norm_num) hη0, ← hηβ]; linarith

/-- **The resolvent at 167 in boost form**: at `β = 2√2 cosh η > 3`, every term of `Tr[B(βI − B)⁻¹]` is either the
vacuum's `cosh η₂/(cosh η − cosh η₂)` (`λ = 3`) or a cusp rotation over its lag `cos θ/(cosh η − cos θ)`
(`λ = 2√2 cos θ`, by Ramanujan). -/
theorem alpha167_boost_terms {η : ℝ} (i : Fin 15) :
    (spec167 i = 3 ∧ spec167 i / (2 * √2 * cosh η - spec167 i) = cosh (rapidity 2) / (cosh η - cosh (rapidity 2))) ∨
      ∃ θ : ℝ, spec167 i = 2 * √2 * cos θ ∧
        spec167 i / (2 * √2 * cosh η - spec167 i) = cos θ / (cosh η - cos θ) := by
  obtain ⟨hne, hev⟩ := spec167_eigen i
  by_cases h3 : spec167 i = 3
  · left
    refine ⟨h3, ?_⟩
    rw [h3, show (3 : ℝ) = 2 + 1 by norm_num]
    exact resolvent_vacuum (by norm_num) η
  · right
    obtain ⟨θ, hθ⟩ := angle_of_ramanujan (q := 2) (by norm_num) (ramanujan_two ⟨hne, perp_of_ne_three hev h3, hev⟩)
    exact ⟨θ, hθ, by rw [hθ]; exact resolvent_term (by norm_num) θ η⟩

end Fixed167

end RH.GapSurvival
