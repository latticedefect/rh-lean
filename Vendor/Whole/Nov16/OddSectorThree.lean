-- VENDORED from intake/raw/plans_2026-11-16/odd_sector_three/OddSectorThree.lean@84ba7ef8d (whole file, sealed as it is; source sha256 abb808cd40c6d8312a67b06b6d4ce3f06f6e0ac074de4f1bdf6ca0d340c7e82e): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). The odd sector of the stationary Weil form at level 3, pole term included, on smooth odd windows,
-- and the Levinson door from level 3. Builds on `Odd3` (this folder) and the intake `OddSectorTwo`
-- (`plans_2026-11-13/levinson_step/`, whose function-form lemmas `coefG`, `hasSum_Phi`, `hasSum_coefG`, `coefG_psi`,
-- `coefG_zero`, `form_ge'`, polarization lemmas and door are used as they are). Compile with `test.sh`. Intake only.
import Vendor.Whole.Nov16.Odd3
import Vendor.Whole.Nov13.OddSectorTwo

/-!
# The odd sector at level 3 and the Levinson door from level 3

* `odd3_abstract`: for nonnegative coefficients `c` with the facts of an odd function's Fourier coefficients (sum, alternating
  sum zero, `c 0 = 0`, `c(±k) = A_k²/(4L²)`, the low-mode bound) and `Φ` their cosine series, `(1/200000) S ≤ archPair L Φ +
  ∫₀ᴸ 2cosh(y/2) Φ − (log 2/√2) Φ(log 2)`: the argument of `oddBound_three` with the coefficients abstract.
* `weilS_odd_three_eq`: for an odd window `g` of level 3, `weilS g = archPair L (2A_g) + ∫₀ᴸ 2cosh(y/2) (2A_g) −
  (log 2/√2) (2A_g(log 2))`, `L = log 3`: the level-2 join `weilS_odd_two_eq` with the prime 2's term.
* **`oddSector_three_ge`**: `(1/200000) ∫ g² ≤ weilS g` for every odd window `g` of level 3; **`oddPos_three : OddPos 3`**; **`statPos_log_three : StatPos (log 3)`**; `cross_two_three : Cross (log 2) (log 3)`;
  **`riemannHypothesis_of_cross_three`**: `Cross (log n) (log (n + 1))` for every `n ≥ 3` gives RH (the sealed door
  `riemannHypothesis_of_oddPos_three_of_cross` with `oddPos_three`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.OddThree

open MeasureTheory RH.ConnesVS RH.ConnesVSQuad RH.DoorH3 Finset Matrix RH.OddSectorTwo RH.LevinsonStep RH.Thesis RH.OddPrimeTwo

set_option maxHeartbeats 4000000 in
/-- **The low-mode bound at level 3 for a function.** For continuous `G`, `Σ_{j<8} m_j (∫₀ᴸ G ψ_{j+1})² ≤ L λ ∫₀ᴸ G²`,
`L = log 3`. On the path: the low modes of the odd sector of the stationary form at level 3. -/
theorem low_modes3_fun {G : ℝ → ℝ} (hGc : Continuous G) :
    ∑ j ∈ range 8, m3 j * (∫ x in (0:ℝ)..Real.log 3, G x * psi (Real.log 3) (j + 1) x) ^ 2
      ≤ Real.log 3 * lam3 * ∫ x in (0:ℝ)..Real.log 3, G x ^ 2 := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j => ∫ x in (0:ℝ)..Real.log 3,
      G x * psi (Real.log 3) (j + 1) x := ⟨_, rfl⟩
  have haj : ∀ j : ℕ, ∫ x in (0:ℝ)..Real.log 3, G x * psi (Real.log 3) (j + 1) x = a j :=
    fun j => by rw [ha]
  simp only [haj]
  have hh2 : IntervalIntegrable (fun x => G x ^ 2) volume 0 (Real.log 3) := (hGc.pow 2).intervalIntegrable _ _
  have hB := bessel_ge (L := Real.log 3) (n := 8) G (fun j => psi (Real.log 3) (j + 1))
    (fun j => (∑ l ∈ range 8, C3 j l * a l) / Real.log 3) hh2
    (fun k => (hGc.mul (psi_continuous (Real.log 3) (k + 1))).intervalIntegrable _ _)
    (fun j k => ((psi_continuous (Real.log 3) (j + 1)).mul (psi_continuous (Real.log 3) (k + 1))).intervalIntegrable _ _)
    hL.le
  have hg : ∀ j k : ℕ, ∫ x in (0:ℝ)..Real.log 3, psi (Real.log 3) (j + 1) x * psi (Real.log 3) (k + 1) x
      = Real.log 3 * ((if j + 1 = k + 1 then 1 / 2 else 0) + gB (j + 1) (k + 1) / Real.pi) :=
    fun j k => gram hL (by omega) (by omega)
  simp only [hg, haj] at hB
  have hπ0 := Real.pi_pos
  have ht0 : (100000000000 / 314159265359 : ℝ) ≤ Real.pi⁻¹ := by
    rw [show (100000000000 / 314159265359 : ℝ) = (314159265359 / 100000000000)⁻¹ by norm_num]
    exact inv_anti₀ hπ0 (by have := Real.pi_lt_d20; norm_num at this ⊢; linarith)
  have ht1 : Real.pi⁻¹ ≤ (50000000000 / 157079632679 : ℝ) := by
    rw [show (50000000000 / 157079632679 : ℝ) = (314159265358 / 100000000000)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by have := Real.pi_gt_d20; norm_num at this ⊢; linarith)
  have hc := cert3_quad (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) Real.pi⁻¹ ht0 ht1
  have hLne : Real.log 3 ≠ 0 := hL.ne'
  have hπne : Real.pi ≠ 0 := hπ0.ne'
  set Bes := 2 * ∑ k ∈ range 8, (∑ l ∈ range 8, C3 k l * a l) / Real.log 3 * a k
      - ∑ j ∈ range 8, ∑ k ∈ range 8, (∑ l ∈ range 8, C3 j l * a l) / Real.log 3 *
          ((∑ l ∈ range 8, C3 k l * a l) / Real.log 3) *
          (Real.log 3 * ((if j + 1 = k + 1 then 1 / 2 else 0) + gB (j + 1) (k + 1) / Real.pi)) with hBes
  have key : lam3 * Real.log 3 * Bes = certQ0 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
      - Real.pi⁻¹ * certQ1 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
      + ∑ j ∈ range 8, m3 j * a j ^ 2 := by
    rw [hBes]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, C3, m3, gB, lam3, certQ0, certQ1]
    norm_num
    field_simp
    ring
  have hl : 0 ≤ lam3 * Real.log 3 := by unfold lam3; positivity
  have := mul_le_mul_of_nonneg_left hB hl
  nlinarith [key, hc]

/-! ## The diagonal bound with abstract coefficients -/

section Abstract

variable {c : ℤ → ℝ} {Φ : ℝ → ℝ}

/-- **The level-3 diagonal bound for abstract coefficients.** -/
theorem form3_abs (hc0 : ∀ k, 0 ≤ c k) (hcs : Summable c)
    (hΦ : ∀ y, 0 ≤ y → y ≤ Real.log 3 → HasSum (fun k : ℤ => 4 * Real.log 3 * c k * Real.cos (Real.pi * k * y / Real.log 3)) (Φ y))
    (hLint : IntervalIntegrable (fun y => levyW y * (Φ 0 - Φ y)) volume 0 (Real.log 3))
    (e : ℤ → ℝ) {B : ℝ} (heB : ∀ k, |e k| ≤ B) (he : ∀ k, e k ≤ dEntry k) :
    4 * Real.log 3 * ∑' k, c k * e k ≤ archPair (Real.log 3) Φ + (∫ y in (0:ℝ)..Real.log 3, 2 * Real.cosh (y / 2) * Φ y)
      - Real.log 2 / Real.sqrt 2 * Φ (Real.log 2) := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set ρ : ℤ → ℝ := fun k => -(Real.log 2 / Real.sqrt 2) * Real.cos (Real.pi * k * Real.log 2 / Real.log 3) with hρ
  set ω : ℤ → ℝ := fun k => 2 * (e k - cArch (Real.log 3) - poleCos (Real.log 3) k - ρ k) with hω
  have hS : |Real.log 2 / Real.sqrt 2| ≤ 1 := by
    have := S_bounds
    rw [abs_le]; constructor <;> nlinarith
  have hρB : ∀ k, |ρ k| ≤ 1 := fun k => by
    simp only [hρ]; rw [abs_mul, abs_neg]
    calc |Real.log 2 / Real.sqrt 2| * |Real.cos (Real.pi * k * Real.log 2 / Real.log 3)| ≤ 1 * 1 :=
          mul_le_mul hS (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  set B' := 2 * (|B| + |cArch (Real.log 3)| + 3 + 1) + 3 + 1 with hB'
  have hωB : ∀ k, |ω k| ≤ B' := fun k => by
    simp only [hω]
    have h1 := heB k; have h2 := abs_poleCos_three_le k; have h3 := hρB k
    have hB0 : B ≤ |B| := le_abs_self B
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have : |e k - cArch (Real.log 3) - poleCos (Real.log 3) k - ρ k| ≤ |B| + |cArch (Real.log 3)| + 3 + 1 := by
      calc |e k - cArch (Real.log 3) - poleCos (Real.log 3) k - ρ k|
          ≤ |e k| + |cArch (Real.log 3)| + |poleCos (Real.log 3) k| + |ρ k| := by
            have := abs_sub (e k - cArch (Real.log 3) - poleCos (Real.log 3) k) (ρ k)
            have := abs_sub (e k - cArch (Real.log 3)) (poleCos (Real.log 3) k)
            have := abs_sub (e k) (cArch (Real.log 3))
            linarith
        _ ≤ |B| + |cArch (Real.log 3)| + 3 + 1 := by linarith
    simp only [hB']; linarith [abs_nonneg B, abs_nonneg (cArch (Real.log 3))]
  have hπB : ∀ k, |poleCos (Real.log 3) k| ≤ B' := fun k => by
    have := abs_poleCos_three_le k; simp only [hB']; linarith [abs_nonneg B, abs_nonneg (cArch (Real.log 3))]
  have hωle : ∀ k, ω k ≤ levyCos (Real.log 3) k := fun k => by
    have := he k; simp only [hω, hρ]; unfold dEntry at this; linarith
  have H := form_ge' hL hc0 hcs hΦ hLint (cArch (Real.log 3)) le_rfl ω (poleCos (Real.log 3)) hωB hπB hωle (fun k => le_rfl)
  -- the prime 2
  have hl2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hl23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have H2 := (hΦ (Real.log 2) hl2 hl23).mul_left (-(Real.log 2 / Real.sqrt 2))
  have hsρ : Summable fun k => c k * ρ k :=
    summable_c_mul hc0 hcs (B := 1) hρB
  have hsω : Summable fun k => c k * (cArch (Real.log 3) + ω k / 2 + poleCos (Real.log 3) k) :=
    summable_c_mul hc0 hcs (B := |cArch (Real.log 3)| + B' / 2 + B') fun k => by
      have := hωB k; have := hπB k
      calc |cArch (Real.log 3) + ω k / 2 + poleCos (Real.log 3) k|
          ≤ |cArch (Real.log 3)| + |ω k| / 2 + |poleCos (Real.log 3) k| := by
            have := abs_add_le (cArch (Real.log 3) + ω k / 2) (poleCos (Real.log 3) k)
            have := abs_add_le (cArch (Real.log 3)) (ω k / 2)
            rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at this
            linarith
        _ ≤ |cArch (Real.log 3)| + B' / 2 + B' := by linarith
  have hprime : 4 * Real.log 3 * ∑' k, c k * ρ k = -(Real.log 2 / Real.sqrt 2) * Φ (Real.log 2) := by
    rw [← H2.tsum_eq, ← tsum_mul_left]
    congr 1; funext k; simp only [hρ]; ring
  have e1 : (fun k => c k * e k) = fun k => c k * (cArch (Real.log 3) + ω k / 2 + poleCos (Real.log 3) k) + c k * ρ k := by
    funext k; simp only [hω]; ring
  rw [e1, Summable.tsum_add hsω hsρ, mul_add, hprime]
  linarith

/-- **The level-3 odd-sector bound for abstract coefficients.** -/
theorem odd3_abstract {S : ℝ} (hc0 : ∀ k, 0 ≤ c k) (hsum : HasSum c (S / (2 * Real.log 3)))
    (halt : HasSum (fun k => c k * (-1 : ℝ) ^ k) 0)
    (hΦ : ∀ y, 0 ≤ y → y ≤ Real.log 3 → HasSum (fun k : ℤ => 4 * Real.log 3 * c k * Real.cos (Real.pi * k * y / Real.log 3)) (Φ y))
    (hLint : IntervalIntegrable (fun y => levyW y * (Φ 0 - Φ y)) volume 0 (Real.log 3))
    (hcz : c 0 = 0) (A : ℕ → ℝ) (hcA : ∀ j : ℕ, c j = A j ^ 2 / (4 * Real.log 3 ^ 2) ∧ c (-(j : ℤ)) = A j ^ 2 / (4 * Real.log 3 ^ 2))
    (hlow : ∑ j ∈ Finset.range 8, m3 j * A (j + 1) ^ 2 ≤ Real.log 3 * lam3 * S) (hS0 : 0 ≤ S) :
    (1 / 200000) * S ≤ archPair (Real.log 3) Φ + (∫ y in (0:ℝ)..Real.log 3, 2 * Real.cosh (y / 2) * Φ y)
      - Real.log 2 / Real.sqrt 2 * Φ (Real.log 2) := by
  set L := Real.log 3 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have heB : ∀ k : ℤ, |eDiag k - tAlt * (-1 : ℝ) ^ k| ≤ |dEntry 0| + 11 := fun k => by
    have h1 := abs_eDiag_le k
    have ht : |tAlt| ≤ 1 := by unfold tAlt del9 del10; norm_num [abs_le]
    have h2 : |tAlt * (-1 : ℝ) ^ k| ≤ 1 := by
      rw [abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, mul_one]; exact ht
    calc |eDiag k - tAlt * (-1 : ℝ) ^ k| ≤ |eDiag k| + |tAlt * (-1 : ℝ) ^ k| := abs_sub _ _
      _ ≤ |dEntry 0| + 11 := by linarith
  have H := form3_abs hc0 hsum.summable hΦ hLint (fun k => eDiag k - tAlt * (-1 : ℝ) ^ k) heB
    (fun k => by have := eDiag_le k; linarith)
  refine le_trans ?_ H
  set f : ℤ → ℝ := fun k => c k * (eDiag k - dbar3) with hf
  have hf_supp : ∀ k ∉ Finset.Icc (-8 : ℤ) 8, f k = 0 := by
    intro k hk
    have hk' : ¬ k.natAbs ≤ 8 := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk; omega
    have hk0 : k ≠ 0 := by omega
    simp only [hf, eDiag, if_neg hk0, if_neg hk', sub_self, mul_zero]
  have hfs : Summable f := summable_of_ne_finset_zero (s := Finset.Icc (-8 : ℤ) 8) fun k hk => hf_supp k hk
  have hsplit : ∑' k, c k * (eDiag k - tAlt * (-1 : ℝ) ^ k) = dbar3 * (S / (2 * L)) + ∑' k, f k := by
    have e1 : (fun k => c k * (eDiag k - tAlt * (-1 : ℝ) ^ k))
        = fun k => (dbar3 * c k + f k) - tAlt * (c k * (-1 : ℝ) ^ k) := by
      funext k; simp only [hf]; ring
    rw [e1, Summable.tsum_sub ((hsum.summable.mul_left dbar3).add hfs) (halt.summable.mul_left tAlt),
      Summable.tsum_add (hsum.summable.mul_left dbar3) hfs, tsum_mul_left, tsum_mul_left, hsum.tsum_eq,
      halt.tsum_eq, mul_zero, sub_zero]
  rw [hsplit, tsum_eq_sum (s := Finset.Icc (-8 : ℤ) 8) fun k hk => hf_supp k hk]
  set X := ∑ j ∈ Finset.range 8, m3 j * A (j + 1) ^ 2 with hXdef
  have hfin : ∑ k ∈ Finset.Icc (-8 : ℤ) 8, f k = -X / (2 * L ^ 2) := by
    have hIcc : Finset.Icc (-8 : ℤ) 8 = {-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert (by decide : (-8 : ℤ) ∉ ({-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-7 : ℤ) ∉ ({-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-6 : ℤ) ∉ ({-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-5 : ℤ) ∉ ({-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-4 : ℤ) ∉ ({-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-3 : ℤ) ∉ ({-2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (3 : ℤ) ∉ ({4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (4 : ℤ) ∉ ({5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (5 : ℤ) ∉ ({6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (6 : ℤ) ∉ ({7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (7 : ℤ) ∉ ({8} : Finset ℤ)), Finset.sum_singleton]
    have p1 := hcA 1; have p2 := hcA 2; have p3 := hcA 3; have p4 := hcA 4
    have p5 := hcA 5; have p6 := hcA 6; have p7 := hcA 7; have p8 := hcA 8
    push_cast at p1 p2 p3 p4 p5 p6 p7 p8
    simp only [hf, hcz, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2, p8.1, p8.2]
    simp only [hXdef, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eDiag]
    norm_num [m3]
    field_simp
    ring
  rw [hfin]
  have e1 : 4 * L * (dbar3 * (S / (2 * L)) + -X / (2 * L ^ 2)) = 2 * dbar3 * S - 2 * (X / L) := by
    field_simp; ring
  have e2 : X / L ≤ lam3 * S := by
    rw [div_le_iff₀ hL]; linarith
  rw [e1]
  have hc : (1 / 200000 : ℝ) ≤ 2 * dbar3 - 2 * lam3 := by unfold dbar3 lam3; norm_num
  nlinarith

end Abstract

/-! ## The stationary form of an odd window at level 3 -/

section OddWindow

variable {g : ℝ → ℝ}

lemma levy_int_window3 {f : ℝ → ℝ} (hf : IsWindow 3 f) :
    IntervalIntegrable (fun y => levyW y * (2 * autocorr f 0 - 2 * autocorr f y)) volume 0 (Real.log 3) := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 := (integrableOn_levyW_mul hf).mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 0 (Real.log 3) ⊆ Set.Ioi 0)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  have e : (fun y => levyW y * (2 * autocorr f 0 - 2 * autocorr f y))
      = fun y => 2 * (levyW y * ((∫ w, f w ^ 2) - autocorr f y)) := by
    funext y; rw [autocorr_zero]; ring
  rw [e]
  exact h1.const_mul 2

lemma polar_odd_three (hg : IsOddWindow 3 g) (t : ℝ) :
    autocorr (anti 3 g) t + autocorr (deriv (deriv (anti 3 g))) t
      - autocorr (fun w => anti 3 g w + deriv (deriv (anti 3 g)) w) t = 2 * autocorr g t := by
  have h := autocorr_polar (isWindow_anti hg) t
  rw [show autocorr (deriv (anti 3 g)) t = autocorr g t by rw [deriv_anti hg]] at h
  exact h

lemma levy_int_odd_three (hg : IsOddWindow 3 g) :
    IntervalIntegrable (fun y => levyW y * (2 * autocorr g 0 - 2 * autocorr g y)) volume 0 (Real.log 3) :=
  levy_int_polar (polar_odd_three hg) (levy_int_window3 (isWindow_anti hg))
    (levy_int_window3 (isWindow_deriv2 (isWindow_anti hg)))
    (levy_int_window3 (isWindow_add (isWindow_anti hg) (isWindow_deriv2 (isWindow_anti hg))))

/-- **The stationary form of an odd window at level 3.** `weilS g = archPair L (2A_g) + ∫₀ᴸ 2cosh(y/2)(2A_g) −
(log 2/√2)(2A_g(log 2))`, `L = log 3`: the archimedean pairing, the pole density and the prime 2. -/
theorem weilS_odd_three_eq (hg : IsOddWindow 3 g) :
    weilS g = archPair (Real.log 3) (fun y => 2 * autocorr g y)
      + (∫ y in (0:ℝ)..Real.log 3, 2 * Real.cosh (y / 2) * (2 * autocorr g y))
      - Real.log 2 / Real.sqrt 2 * (2 * autocorr g (Real.log 2)) := by
  have h13 : (1 : ℝ) < 3 := by norm_num
  have hh : IsWindow 3 (anti 3 g) := isWindow_anti hg
  have hdg : deriv (anti 3 g) = g := deriv_anti hg
  have h2 := isWindow_deriv2 hh
  have hs := isWindow_add hh h2
  have pol := polar_odd_three hg
  have hA : (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
      = archPair (Real.log 3) (fun y => 2 * autocorr g y) := by
    have j1 := RH.Bet.integrableOn_sq_arch hh
    have j2 := RH.Bet.integrableOn_sq_arch h2
    have j3 := RH.Bet.integrableOn_sq_arch hs
    have e : (fun τ => (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
        = fun τ => (1 / 2) * ((cosTransform (anti 3 g) τ ^ 2 * archKernel τ
            + cosTransform (deriv (deriv (anti 3 g))) τ ^ 2 * archKernel τ)
          - cosTransform (fun w => anti 3 g w + deriv (deriv (anti 3 g)) w) τ ^ 2 * archKernel τ) := by
      funext τ
      have hS : sinTransform g τ = -τ * cosTransform (anti 3 g) τ := by
        have := sinTransform_deriv hh τ
        rwa [hdg] at this
      rw [cosTransform_of_odd hg.odd, hS]
      have ht := tau_sq_mul_sq hh τ
      linear_combination (archKernel τ) * ht
    have j12 : IntegrableOn (fun τ => cosTransform (anti 3 g) τ ^ 2 * archKernel τ
        + cosTransform (deriv (deriv (anti 3 g))) τ ^ 2 * archKernel τ) (Set.Ioi 0) := j1.add j2
    rw [e, integral_const_mul, integral_sub j12 j3, integral_add j1 j2]
    have a1 := arch_eq_archPair h13 hh
    have a2 := arch_eq_archPair h13 h2
    have a3 := arch_eq_archPair h13 hs
    have key := archPair_polar pol (levy_int_window3 hh) (levy_int_window3 h2) (levy_int_window3 hs)
    linear_combination (1 / 2) * a1 + (1 / 2) * a2 - (1 / 2) * a3 + (1 / 2) * key
  have hP : 2 * (poleP g * poleMoment g)
      = ∫ y in (0:ℝ)..Real.log 3, 2 * Real.cosh (y / 2) * (2 * autocorr g y) := by
    have p1 := two_poleMoment_sq h13 hh
    have p2 := two_poleMoment_sq h13 h2
    have p3 := two_poleMoment_sq h13 hs
    have key := pole_polar (L := Real.log 3) pol (continuous_autocorr hh) (continuous_autocorr h2)
      (continuous_autocorr hs)
    have m2 := poleMoment_deriv2_window hh
    have m3' : poleMoment (fun w => anti 3 g w + deriv (deriv (anti 3 g)) w)
        = poleMoment (anti 3 g) + poleMoment (deriv (deriv (anti 3 g))) := by
      unfold poleMoment
      rw [← integral_add (window_integrable_mul hh (by fun_prop)) (window_integrable_mul h2 (by fun_prop))]
      congr 1; funext w; ring
    have q1 : poleP g = -(1 / 2) * poleMoment (anti 3 g) := by
      have := poleP_deriv_window hh
      rw [hdg] at this
      rw [this, poleP_of_even hh.even]
    have q2 : poleMoment g = (1 / 2) * poleMoment (anti 3 g) := by
      have := poleMoment_deriv_window hh
      rw [hdg] at this
      exact this
    rw [m3', m2] at p3
    rw [m2] at p2
    rw [q1, q2]
    linear_combination (1 / 2) * key + (1 / 2) * p1 + (1 / 2) * p2 - (1 / 2) * p3
  have hb : IsBump (-(Real.log 3 / 2)) (Real.log 3 / 2) g :=
    ⟨hg.smooth, fun w hw => hg.support w (by
      rcases hw with hw | hw
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hw))⟩
  have hC : combS g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by
    have hN : Real.exp (Real.log 3 / 2 - -(Real.log 3 / 2)) < ((4 : ℕ) : ℝ) := by
      rw [show Real.log 3 / 2 - -(Real.log 3 / 2) = Real.log 3 by ring, Real.exp_log (by norm_num)]; norm_num
    rw [hb.combS_eq_sum hN]
    have hz : autocorr g (Real.log 3) = 0 := bump_autocorr_far_le hb (by linarith)
    have hΛ2 : (ArithmeticFunction.vonMangoldt 2 : ℝ) = Real.log 2 := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_num
    simp [Finset.sum_range_succ, hz, hΛ2]
  unfold weilS
  rw [hP, hA, hC]
  ring

/-- **The odd sector at level 3, pole term included.** `(1/200000) ∫ g² ≤ weilS g` for every odd window `g` of level 3.
On the path: the hypothesis `OddPos 3` of the Levinson door from level 3. -/
theorem oddSector_three_ge (hg : IsOddWindow 3 g) : (1 / 200000) * (∫ w, g w ^ 2) ≤ weilS g := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set G := shift (Real.log 3 / 2) g with hGdef
  have hGc : Continuous G := hg.smooth.continuous.comp (continuous_id.sub continuous_const)
  have hGs : ∀ x, x ∉ Set.Icc 0 (Real.log 3) → G x = 0 := by
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    refine hg.support _ ?_
    rcases hx with hx | hx
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (by linarith))
  have hGr : ∀ x, G (Real.log 3 - x) = -G x := by
    intro x
    simp only [hGdef, shift]
    rw [← hg.odd]
    congr 1; ring
  have hA : ∀ y, autocorr G y = autocorr g y := autocorr_shift _ g
  have hS : (∫ w, G w ^ 2) = ∫ w, g w ^ 2 :=
    integral_sub_right_eq_self (μ := volume) (fun w => g w ^ 2) (Real.log 3 / 2)
  have hΦ : ∀ y, 0 ≤ y → y ≤ Real.log 3 → HasSum (fun k : ℤ => 4 * Real.log 3
      * coefG (Real.log 3) G k * Real.cos (Real.pi * k * y / Real.log 3)) ((fun y => 2 * autocorr g y) y) := by
    intro y hy0 hyL
    have := hasSum_Phi hL hy0 hyL hGc hGs
    rwa [hA] at this
  have hb : IsBump (-(Real.log 3 / 2)) (Real.log 3 / 2) g :=
    ⟨hg.smooth, fun w hw => hg.support w (by
      rcases hw with hw | hw
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hw))⟩
  have hz : autocorr g (Real.log 3) = 0 := bump_autocorr_far_le hb (by linarith)
  have halt : HasSum (fun k => coefG (Real.log 3) G k * (-1 : ℝ) ^ k) 0 := by
    have h := hΦ (Real.log 3) hL.le le_rfl
    simp only [hz, mul_zero] at h
    have h2 := h.div_const (4 * Real.log 3)
    rw [zero_div] at h2
    refine h2.congr_fun fun k => ?_
    have hc : Real.cos (Real.pi * k * Real.log 3 / Real.log 3) = (-1 : ℝ) ^ k := by
      rw [show Real.pi * k * Real.log 3 / Real.log 3 = (k : ℝ) * Real.pi by field_simp, Real.cos_int_mul_pi]
    rw [hc]
    field_simp
  have hsum := hasSum_coefG hL hGc hGs
  rw [hS] at hsum
  have hlow := low_modes3_fun hGc
  rw [integral_supp_sq hL.le hGs, hS] at hlow
  have hodd := odd3_abstract (Φ := fun y => 2 * autocorr g y) (coefG_nonneg _ _) hsum halt hΦ (levy_int_odd_three hg)
    (coefG_zero hL hGc hGs hGr) (fun k => ∫ x in (0:ℝ)..Real.log 3, G x * psi (Real.log 3) k x)
    (fun j => coefG_psi hL hGc hGs hGr j) hlow (integral_nonneg fun w => sq_nonneg _)
  rw [weilS_odd_three_eq hg]
  exact hodd

/-- **The odd sector at level 3 is nonnegative.** -/
theorem oddPos_three : OddPos 3 := fun g hg =>
  le_trans (mul_nonneg (by norm_num) (integral_nonneg fun w => sq_nonneg _)) (oddSector_three_ge hg)

/-- **Stationary positivity at length `log 3`**: the even positivity at level 3 (`weilForm_nonneg_of_le_seven_halves`) and
`oddPos_three`. On the path: the base of Levinson's widening from `log 3`. -/
theorem statPos_log_three : StatPos (Real.log 3) :=
  statPos_of_sectors (by norm_num)
    (fun g hg => RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves (by norm_num) (by norm_num) g hg) oddPos_three

/-- **Levinson's first step** `Cross (log 2) (log 3)`: from the positivity at both lengths (`statPos_iff_cross`). On the path:
the `n = 2` instance of the Levinson route's open input, which the door from level 3 no longer needs. -/
theorem cross_two_three : Cross (Real.log 2) (Real.log 3) := by
  have h1 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 3 - Real.log 2 < Real.log 2 := by
    have : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  exact (statPos_iff_cross h1 h2 statPos_log_two).mp statPos_log_three

/-- **The Levinson door from level 3, its base shown.** The cross Cauchy–Schwarz inequalities for every `n ≥ 3` give RH. On
the path: the Levinson route's open input, `Cross (log n) (log (n + 1))`, now from `n = 3`. -/
theorem riemannHypothesis_of_cross_three
    (hc : ∀ n : ℕ, 3 ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : _root_.RiemannHypothesis :=
  RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross oddPos_three hc

end OddWindow

end RH.OddThree

#print axioms RH.OddThree.low_modes3_fun
#print axioms RH.OddThree.form3_abs
#print axioms RH.OddThree.odd3_abstract
#print axioms RH.OddThree.weilS_odd_three_eq
#print axioms RH.OddThree.oddSector_three_ge
#print axioms RH.OddThree.oddPos_three
#print axioms RH.OddThree.statPos_log_three
#print axioms RH.OddThree.cross_two_three
#print axioms RH.OddThree.riemannHypothesis_of_cross_three
