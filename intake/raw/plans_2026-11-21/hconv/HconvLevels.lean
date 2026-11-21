import TowerDoors

/-!
# HconvLevels: what was wrong with `hconv`, and `hconv` on the levels' own realisation

Tom, 2026-11-21: "hconv is different now", "change it something is wrong".

What was wrong, in Lean:

* `RH.HconvCore.DeficitLimit q` asks for some forms, nonnegative, converging to `ζ`'s deficit. It names no level: its `⇐` takes
  `ζ`'s deficit itself as the forms (`hconv_iff_ramanujanAt`).
* The tower door (`RH.TowerDoors.riemannHypothesis_of_tower`) leaves the maps `Φ n y v` from windows to the pages free.
  `tower_hypotheses_of_ramanujanAt`: under `RamanujanAt q` every tower whose pages carry a vector of mass zero and positive
  pencil meets the door's hypotheses with `Φ n y v = c · uₙ`, a multiple of one fixed vector per page, the multiple read off
  `ζ`'s deficit. `tower_door_says_nothing`: so for such a tower the door's input is RH and says nothing about the tower.
* In a level `ζ` is the photon: its Hecke polynomial `1 − (ℓ+1)u + ℓu²` is `(1 − u)(1 − ℓu)`, at `u = ℓ^{−s}` the Euler factors
  of `ζ(s)ζ(s − 1)` (`photon_factor`, `photon_factor_cpow`). The cusp forms, where geometry gives Ramanujan, are other
  `L`-functions.

The change: `hconv` on the levels' own realisation (`Realisation`): linear maps from windows to the pages that intertwine
`T_q` with the page's Hecke matrix, send pole-free windows to mass zero, and whose Gram forms converge to the Weil form.
`deficitLimit_of_realisation`: it gives the deficit doors' convergence, the pages' pencils converging to `ζ`'s deficit;
`riemannHypothesis_of_realisation`: RH. `riemannHypothesis_of_gram`: but RH already follows from the Gram forms converging
(a sum of squares is `≥ 0`), with neither the intertwining nor the pages' Ramanujan used: even on the levels' own maps the
geometry of the levels does no work in this door.
-/

set_option autoImplicit false
noncomputable section

namespace RH.HconvLevels

open Filter Topology RH.Thesis RH.BrandtLatch RH.BoundGivesHeat RH.LatchClose RH.TowerDoors

/-! ## In a level, `ζ` is the photon -/

/-- The photon's Hecke polynomial factors: `1 − (ℓ+1)u + ℓu² = (1 − u)(1 − ℓu)`. -/
theorem photon_factor (ℓ u : ℂ) : 1 - (ℓ + 1) * u + ℓ * u ^ 2 = (1 - u) * (1 - ℓ * u) := by ring

/-- At `u = ℓ^{−s}` the photon's factor is `(1 − ℓ^{−s})(1 − ℓ^{1−s})`: the Euler factors of `ζ(s)` and `ζ(s − 1)` at `ℓ`. -/
theorem photon_factor_cpow {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℂ) :
    1 - ((ℓ : ℂ) + 1) * (ℓ : ℂ) ^ (-s) + (ℓ : ℂ) * ((ℓ : ℂ) ^ (-s)) ^ 2 =
      (1 - (ℓ : ℂ) ^ (-s)) * (1 - (ℓ : ℂ) ^ (1 - s)) := by
  rw [photon_factor]
  congr 2
  rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ (by exact_mod_cast hℓ.ne'), Complex.cpow_one]

/-! ## What was wrong: the tower door's maps can ignore the levels -/

lemma sum_sq_smul {ι : Type*} [Fintype ι] (m x : ι → ℝ) (c : ℝ) :
    ∑ i, m i * (c * x i) ^ 2 = c ^ 2 * ∑ i, m i * x i ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The pencil is a quadratic form: `pencil(c u) = c² pencil(u)`. -/
theorem familyPencil_smul {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (c : ℝ) (u : ι → ℝ) :
    familyPencil F (c • u) = c ^ 2 * familyPencil F u := by
  unfold familyPencil
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ i, (∑ j, (F.count i j : ℝ) * (c * u j)) = c * ∑ j, (F.count i j : ℝ) * u j := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [sum_sq_smul, sum_sq_smul]
  ring

/-- **The tower door's hypotheses need no level.** Under `RamanujanAt q`, every tower whose pages carry a vector of mass zero
and positive pencil meets the door's hypotheses, with maps that send a window to a multiple of one fixed vector per page. -/
theorem tower_hypotheses_of_ramanujanAt {q : ℕ} (T : Tower q) (hR : RamanujanAt q)
    (hpos : ∀ n, ∃ u : T.ι n → ℝ, (∑ i, (T.page n).mass i * u i = 0) ∧ 0 < familyPencil (T.page n) u) :
    ∃ Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ,
      (∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0) ∧
      (∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
        Tendsto (fun n => familyPencil (T.page n) (Φ n y v)) atTop (𝓝 (zetaDeficit q y v))) := by
  choose u hu0 hupos using hpos
  refine ⟨fun n y v => Real.sqrt (max (zetaDeficit q y v) 0 / familyPencil (T.page n) (u n)) • u n, ?_, ?_⟩
  · intro n y v _ _ _
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i, (T.page n).mass i * (Real.sqrt (max (zetaDeficit q y v) 0 / familyPencil (T.page n) (u n)) * u n i)
        = Real.sqrt (max (zetaDeficit q y v) 0 / familyPencil (T.page n) (u n)) * ∑ i, (T.page n).mass i * u n i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hu0 n, mul_zero]
  · intro y v hy hv hTv hm
    have hd : 0 ≤ zetaDeficit q y v := by
      unfold zetaDeficit
      linarith [hR y hy v hv hTv hm]
    refine tendsto_const_nhds.congr fun n => ?_
    dsimp only
    rw [familyPencil_smul, Real.sq_sqrt (div_nonneg (le_max_right _ _) (hupos n).le), max_eq_left hd,
      div_mul_cancel₀ _ (hupos n).ne']

/-- **The tower door says nothing about the tower.** For a tower whose pages carry a vector of mass zero and positive pencil,
the door's input holds exactly when RH does. -/
theorem tower_door_says_nothing {q : ℕ} (hq : q.Prime) (T : Tower q)
    (hpos : ∀ n, ∃ u : T.ι n → ℝ, (∑ i, (T.page n).mass i * u i = 0) ∧ 0 < familyPencil (T.page n) u) :
    (∃ Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ,
      (∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0) ∧
      (∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
        Tendsto (fun n => familyPencil (T.page n) (Φ n y v)) atTop (𝓝 (zetaDeficit q y v)))) ↔
      _root_.RiemannHypothesis :=
  ⟨fun ⟨Φ, h1, h2⟩ => riemannHypothesis_of_tower hq T Φ h1 h2,
    fun hRH => tower_hypotheses_of_ramanujanAt T ((rh_iff_ramanujanAt hq).1 hRH) hpos⟩

/-! ## The change: `hconv` on the levels' own realisation -/

/-- **A realisation of the windows in the tower.** Linear maps from windows to each page that intertwine `T_q` with the
page's Hecke matrix, send pole-free windows to mass zero, and whose Gram forms converge to the Weil form. -/
structure Realisation {q : ℕ} (T : Tower q) where
  Φ : ∀ n, ℝ → (ℝ → ℝ) →ₗ[ℝ] (T.ι n → ℝ)
  hecke : ∀ n y v i, Φ n y (RH.NaturalHodge.heckeW q v) i = ∑ j, ((T.page n).count i j : ℝ) * Φ n y v j
  cusp : ∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0
  gram : ∀ y v, 1 < y → IsWindow y v →
    Tendsto (fun n => ∑ i, (T.page n).mass i * Φ n y v i ^ 2) atTop (𝓝 (weilForm y v))

/-- On a realisation the page's pencil is `4q·Gram(v) − Gram(T_q v)`. -/
theorem familyPencil_realisation {q : ℕ} {T : Tower q} (R : Realisation T) (n : ℕ) (y : ℝ) (v : ℝ → ℝ) :
    familyPencil (T.page n) (R.Φ n y v) = 4 * (q : ℝ) * ∑ i, (T.page n).mass i * R.Φ n y v i ^ 2 -
      ∑ i, (T.page n).mass i * R.Φ n y (RH.NaturalHodge.heckeW q v) i ^ 2 := by
  unfold familyPencil
  rw [T.page_q n]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [R.hecke]

/-- **The changed `hconv` gives the deficit doors' convergence**: on a realisation the pages' pencils converge to `ζ`'s
deficit, and they are nonnegative by the pages' Ramanujan. -/
theorem deficitLimit_of_realisation {q : ℕ} (T : Tower q) (R : Realisation T) : RH.HconvCore.DeficitLimit q := by
  refine ⟨fun n y v => familyPencil (T.page n) (R.Φ n y v), ?_, ?_⟩
  · intro n y v hy hv _ hm
    exact familyPencil_nonneg _ (T.ramanujan n) _ (R.cusp n y v hy hv hm)
  · intro y v hy hv hTv _
    have h := (tendsto_const_nhds (x := 4 * (q : ℝ))).mul (R.gram y v hy hv) |>.sub (R.gram y _ hy hTv)
    refine h.congr fun n => ?_
    dsimp only
    rw [familyPencil_realisation]

/-- **Door: a realisation in a tower gives RH.** -/
theorem riemannHypothesis_of_realisation {q : ℕ} (hq : q.Prime) (T : Tower q) (R : Realisation T) :
    _root_.RiemannHypothesis :=
  (RH.HconvCore.hconv_iff_rh hq).1 (deficitLimit_of_realisation T R)

/-- **The Gram forms alone give RH.** Neither the intertwining nor the pages' Ramanujan is used: a sum of squares with
positive masses is `≥ 0`, and the limit of the Gram forms is the Weil form. -/
theorem riemannHypothesis_of_gram {q : ℕ} (T : Tower q) (Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ)
    (gram : ∀ y v, 1 < y → IsWindow y v →
      Tendsto (fun n => ∑ i, (T.page n).mass i * Φ n y v i ^ 2) atTop (𝓝 (weilForm y v))) :
    _root_.RiemannHypothesis :=
  RH.HconvCore.intertwining_hconv_rh (fun n y v => ∑ i, (T.page n).mass i * Φ n y v i ^ 2)
    (fun n y v => Finset.sum_nonneg fun i _ => mul_nonneg ((T.page n).mass_pos i).le (sq_nonneg _)) gram

end RH.HconvLevels
