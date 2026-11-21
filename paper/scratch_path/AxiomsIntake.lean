import Vendor.Whole.Nov19.CoinDoor
import Vendor.Whole.Nov19.BrandtLatch
import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Nov20.GzDoor
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.IntegralDomain
import Vendor.Whole.Nov19.BoundGivesHeat
import Vendor.Whole.Nov19.HeatStep
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Nov16.HorizonWindow
import Vendor.Whole.Nov16.LightCone
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Whole.Nov16.Winding
import Vendor.Whole.Nov17.HeckeReality
import Vendor.Whole.Nov20.AlpoClose
import Theorems.Thm_RH_Connections_rungDefinite_all_iff_rh
import Theorems.Thm_RH_Counting_D_rh_iff_strip
import Theorems.Thm_RH_FoldOrbits_rh_iff_strip
import Theorems.Thm_RH_Paths_Scattering_rh_iff_resonances_quarter
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
-- Scratch for paper/path_2026-11-20.md: five intake files that import only built modules, copied verbatim
-- (imports merged at the top), with #print axioms. Run: LEAN_NUM_THREADS=4 lake env lean paper/scratch_path/AxiomsIntake.lean
-- ===== copied verbatim from intake/raw/plans_2026-11-20/coin_latch/CoinLatch.lean

/-!
# CoinLatch — the coin door joined to the latch

The coin door (`RH.CoinDoor`): at every height the strip's zeros are no more than the coin's zeros. The latch
(`RH.BrandtLatch`, on `RH.BoundGivesHeat`): the deficit of `ζ`'s Hecke step at one prime `q`, `4q · W(v) − W(T_q v)`, is
nonnegative on pole-free windows (`RamanujanAt q`), the limit the level pencils are asked to reach. Each is the Riemann
hypothesis (`rh_iff_coin_pays`, `rh_iff_ramanujanAt`); here they are joined to each other: the coin pays at every height
exactly when the deficit at `q` is nonnegative, and flips that pay give the latch's limit statement.
-/

set_option autoImplicit false

namespace RH.CoinLatch

open RH.CoinDoor RH.BoundGivesHeat RH.BrandtLatch RH.Thesis

/-- The coin pays at every height exactly when the window bound holds at the prime `q`. On the proof path it joins the coin
door to the one-prime door the latch feeds. -/
theorem coin_pays_iff_ramanujanAt {q : ℕ} (hq : q.Prime) :
    (∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard) ↔ RamanujanAt q :=
  rh_iff_coin_pays.symm.trans (rh_iff_ramanujanAt hq)

/-- If the coin's flips are at least the strip's zeros at every height, the window bound holds at every prime `q`. On the
proof path it is the coin door's open input giving the latch's conclusion. -/
theorem ramanujanAt_of_flips_pay (h : ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Flips T).encard) {q : ℕ} (hq : q.Prime) :
    RamanujanAt q :=
  ramanujanAt_of_rh (riemannHypothesis_of_flips_pay h) hq

/-- If the coin pays at every height, `ζ`'s deficit at the prime `q` is nonnegative on every pole-free window whose Hecke
image is a window: the limit of the latch. On the proof path it states the latch's target from the coin. -/
theorem zetaDeficit_nonneg_of_coin_pays (h : ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard) {q : ℕ} (hq : q.Prime)
    (y : ℝ) (hy : 1 < y) (v : ℝ → ℝ) (hv : IsWindow y v) (hTv : IsWindow y (RH.NaturalHodge.heckeW q v))
    (hm : poleMoment v = 0) : 0 ≤ zetaDeficit q y v := by
  have hR := (coin_pays_iff_ramanujanAt hq).1 h y hy v hv hTv hm
  unfold zetaDeficit
  linarith

/-- Forms that are nonnegative on pole-free windows and converge to `ζ`'s deficit at `q` make the coin pay at every height.
On the proof path it is the latch's limit door ending at the coin. -/
theorem coin_pays_of_deficit_limit {q : ℕ} (hq : q.Prime) (D : ℕ → ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ k y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 → 0 ≤ D k y v)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Filter.Tendsto (fun k => D k y v) Filter.atTop (nhds (zetaDeficit q y v))) :
    ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard :=
  rh_iff_coin_pays.1 (riemannHypothesis_of_deficit_limit hq D hD hconv)

end RH.CoinLatch

-- ===== copied verbatim from intake/raw/plans_2026-11-20/coin_latch/CoinPays.lean

/-!
# CoinPays — the coin pays every flip it owes, from the root

`RH.riemann_hypothesis` is the root of the proof path. Applied to the coin door's equivalence it gives the coin's statement
at every height, and applied to the one-prime door's equivalence it gives the window bound at every prime, the limit of the
latch. Both carry the root's axioms, so they are closed exactly when the root is.
-/

set_option autoImplicit false

namespace RH.CoinPays

open RH.CoinDoor RH.BoundGivesHeat

/-- At every height the strip's zeros are no more than the coin's zeros. On the proof path it is the coin door's statement
read off the root. -/
theorem coin_pays : ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard :=
  rh_iff_coin_pays.1 RH.riemann_hypothesis

/-- The window bound at every prime `q`. On the proof path it is the latch's limit statement read off the root. -/
theorem ramanujanAt {q : ℕ} (hq : q.Prime) : RamanujanAt q :=
  ramanujanAt_of_rh RH.riemann_hypothesis hq

end RH.CoinPays

-- ===== copied verbatim from intake/raw/plans_2026-11-20/stepanov_windows/StepanovWindows.lean

/-!
# StepanovWindows — the alpo.ge tree's Stepanov-type growth inequality, wired to our `Gz` door

Lifted verbatim (namespaces only changed) from the alpo.ge Lean tree, `Formalism/SizeWindowBrackets/ChainSlopeWindows/
LipschitzWeightAndMinimum.lean` (the `SZ` lemmas, lines 17–115, and `proposition_size_bound`, lines 507–592) and
`Formalism/SizeWindowBrackets/GrowthBoundGivesRiemannHypothesis.lean` (`SizeWindows`, `GrowthSizeBound`): Mathlib-only real
algebra. Their growth inequality `|TT| · m · b · (δ₂/2) · (Gz x − 4 x^{1/2+ε}) ≤ Err + 2|TT| m b/x` with the multiplicity
`x^{1/2−ε} ≤ m ≤ x^{1/2+ε/2}` (the chain of about `√x` theta lifts) is a count times a multiplicity times the excess of `Gz`
bounded by an error, Stepanov's inequality; `size_bound` turns it into `Gz x ≤ x^{1/2+(C+3)ε}`, and
`riemannHypothesis_of_stepanov_windows` composes it with our `RH.GzDoor.riemannHypothesis_of_Gz_bound`.
-/

set_option autoImplicit false

namespace RH.StepanovWindows

namespace SZ

lemma rp {x : ℝ} (hx0 : 0 < x) (u v : ℝ) : x ^ (u + v) = x ^ u * x ^ v := Real.rpow_add hx0 u v

lemma nT_bound {x ε : ℝ} {n nT : ℝ} (hx0 : 0 < x) (hnT : x ^ (-(ε / 8)) * n / 2 ≤ nT) :
    n ≤ 2 * nT * x ^ (ε / 8) := by
  have h8 : 0 < x ^ (ε / 8) := Real.rpow_pos_of_pos hx0 _
  have hinv : x ^ (-(ε / 8)) * x ^ (ε / 8) = 1 := by rw [← rp hx0]; simp
  have := mul_le_mul_of_nonneg_right hnT h8.le
  have e : x ^ (-(ε / 8)) * n / 2 * x ^ (ε / 8) = n / 2 := by
    calc x ^ (-(ε / 8)) * n / 2 * x ^ (ε / 8) = (x ^ (-(ε / 8)) * x ^ (ε / 8)) * n / 2 := by ring
      _ = n / 2 := by rw [hinv]; ring
  linarith

lemma T1 {x X Y m nT aE b : ℝ} (hxX : x ≤ X * m) (hXY : X ≤ Y) (hnT0 : 0 ≤ nT) (hm0 : 0 ≤ m) (hb : 0 ≤ b)
    (haE : aE ≤ 2 * x * b) : nT * aE ≤ 2 * Y * (nT * m * b) := by
  have h1 : nT * aE ≤ nT * (2 * x * b) := mul_le_mul_of_nonneg_left haE hnT0
  have h2 : 2 * x * b ≤ 2 * (Y * m) * b := by
    have : x ≤ Y * m := le_trans hxX (mul_le_mul_of_nonneg_right hXY hm0)
    nlinarith
  have h3 : nT * (2 * x * b) ≤ nT * (2 * (Y * m) * b) := mul_le_mul_of_nonneg_left h2 hnT0
  calc nT * aE ≤ nT * (2 * (Y * m) * b) := le_trans h1 h3
    _ = 2 * Y * (nT * m * b) := by ring

lemma T2 {x Y m nT aE b k : ℝ} (hx0 : 0 < x) (hY1 : 1 ≤ Y) (hnT0 : 0 ≤ nT) (hm0 : 0 ≤ m) (hb : 0 ≤ b)
    (hk0 : 0 < k) (hk1 : x * m ≤ k) (haE : aE ≤ 2 * x * b) :
    nT * aE * (m ^ 2 / k) ≤ 2 * Y * (nT * m * b) := by
  have hmk : m ^ 2 / k ≤ m / x := by
    rw [div_le_div_iff₀ hk0 hx0]; nlinarith
  have h1 : nT * aE * (m ^ 2 / k) ≤ nT * (2 * x * b) * (m / x) :=
    mul_le_mul (mul_le_mul_of_nonneg_left haE hnT0) hmk (by positivity) (by positivity)
  have h2 : nT * (2 * x * b) * (m / x) = 2 * (nT * m * b) := by field_simp
  have hQ : 0 ≤ nT * m * b := by positivity
  have h3 : 2 * (nT * m * b) ≤ 2 * Y * (nT * m * b) := by nlinarith
  linarith

lemma T3 {x ε Y m n nT b : ℝ} (hx0 : 0 < x) (hm0 : 0 ≤ m) (hb : 0 ≤ b)
    (hY : Y = x ^ ((1 : ℝ) / 2 + 13 * ε / 8)) (hm2 : m ≤ x ^ ((1 : ℝ) / 2 + ε / 2))
    (hnT : x ^ (-(ε / 8)) * n / 2 ≤ nT) (hn : 0 ≤ n) :
    m * ((2 * n) * m * b * x ^ ε) ≤ 4 * Y * (nT * m * b) := by
  have pe := Real.rpow_pos_of_pos hx0 ε
  have p8 := Real.rpow_pos_of_pos hx0 (ε / 8)
  have hY' : x ^ ((1 : ℝ) / 2 + ε / 2) * x ^ ε * x ^ (ε / 8) = Y := by
    rw [← rp hx0, ← rp hx0, hY]; ring_nf
  have hmY : m * x ^ ε * x ^ (ε / 8) ≤ Y := by
    rw [← hY']; gcongr
  have hnT' := nT_bound hx0 hnT
  have key : 2 * n * m * x ^ ε ≤ 4 * Y * nT := by
    have hme : 0 ≤ m * x ^ ε := by positivity
    have hnT0 : 0 ≤ nT := by nlinarith
    calc 2 * n * m * x ^ ε = 2 * n * (m * x ^ ε) := by ring
      _ ≤ 2 * (2 * nT * x ^ (ε / 8)) * (m * x ^ ε) := by gcongr
      _ = 4 * nT * (m * x ^ ε * x ^ (ε / 8)) := by ring
      _ ≤ 4 * nT * Y := by gcongr
      _ = 4 * Y * nT := by ring
  have hmb : 0 ≤ m * b := by positivity
  calc m * ((2 * n) * m * b * x ^ ε) = (2 * n * m * x ^ ε) * (m * b) := by ring
    _ ≤ (4 * Y * nT) * (m * b) := mul_le_mul_of_nonneg_right key hmb
    _ = 4 * Y * (nT * m * b) := by ring

lemma T4 {x ε Y m n nT nT2 b k : ℝ} (hx0 : 0 < x) (hx1 : 1 ≤ x) (hm0 : 0 ≤ m) (hb : 0 ≤ b) (hε : 0 < ε)
    (hY : Y = x ^ ((1 : ℝ) / 2 + 13 * ε / 8)) (hnT : x ^ (-(ε / 8)) * n / 2 ≤ nT) (hn : 0 < n)
    (hnT2 : nT2 ≤ n) (hk0 : 0 ≤ k) (hk2 : k ≤ n ^ 2 * x ^ ((1 : ℝ) / 2 - ε)) :
    m * (nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε)))) ≤ 2 * Y * (nT * m * b) := by
  have pe := Real.rpow_pos_of_pos hx0 ε
  have pne := Real.rpow_pos_of_pos hx0 (-ε)
  have p8 := Real.rpow_pos_of_pos hx0 (ε / 8)
  have hneg : x ^ (-ε) * x ^ ε = 1 := by rw [← rp hx0]; simp
  have he : m * (nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε))))
      = (m * b) * (nT2 * k * (x ^ ε * x ^ ε) / n ^ 2) := by
    have h2 : x ^ ε = 1 / x ^ (-ε) := by rw [eq_div_iff pne.ne', mul_comm, hneg]
    rw [h2]; field_simp
  rw [he]
  have hA : nT2 * k * (x ^ ε * x ^ ε) / n ^ 2 ≤ n * x ^ ((1 : ℝ) / 2 + ε) := by
    rw [div_le_iff₀ (by positivity)]
    have hxe : 0 ≤ x ^ ε * x ^ ε := by positivity
    have e2 : n * x ^ ((1 : ℝ) / 2 + ε) * n ^ 2 = n * (n ^ 2 * x ^ ((1 : ℝ) / 2 - ε)) * (x ^ ε * x ^ ε) := by
      rw [show (1 : ℝ) / 2 + ε = ((1 : ℝ) / 2 - ε) + ε + ε by ring, rp hx0, rp hx0]; ring
    rw [e2]
    have := mul_le_mul hnT2 hk2 hk0 hn.le
    exact mul_le_mul_of_nonneg_right this hxe
  have hnT' := nT_bound hx0 hnT
  have hXe : x ^ ((1 : ℝ) / 2 + ε) * x ^ (ε / 8) ≤ Y := by
    rw [← rp hx0, hY]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hB : n * x ^ ((1 : ℝ) / 2 + ε) ≤ 2 * Y * nT := by
    have hp := Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 2 + ε)
    have hnT0 : 0 ≤ nT := by nlinarith
    calc n * x ^ ((1 : ℝ) / 2 + ε) ≤ (2 * nT * x ^ (ε / 8)) * x ^ ((1 : ℝ) / 2 + ε) :=
          mul_le_mul_of_nonneg_right hnT' hp.le
      _ = 2 * nT * (x ^ ((1 : ℝ) / 2 + ε) * x ^ (ε / 8)) := by ring
      _ ≤ 2 * nT * Y := by gcongr
      _ = 2 * Y * nT := by ring
  have hmb : 0 ≤ m * b := by positivity
  calc (m * b) * (nT2 * k * (x ^ ε * x ^ ε) / n ^ 2) ≤ (m * b) * (n * x ^ ((1 : ℝ) / 2 + ε)) :=
        mul_le_mul_of_nonneg_left hA hmb
    _ ≤ (m * b) * (2 * Y * nT) := mul_le_mul_of_nonneg_left hB hmb
    _ = 2 * Y * (nT * m * b) := by ring

end SZ

/-- The size windows of the alpo.ge tree's growth inequality (`Formalism…GrowthBoundGivesRiemannHypothesis.SizeWindows`):
the multiplicity `m` between `x^{1/2−ε}` and `x^{1/2+ε/2}`, the counts `n, nT, nT2`, the costs `b, k, aE` and the error
`Err`. On the proof path they are the sizes the Stepanov-type inequality needs to force the power bound on `Gz`. -/
def SizeWindows (C ε x : ℝ) (n nT nT2 m : ℕ) (b k aE Err : ℝ) : Prop :=
  3 ≤ x ∧ 0 < ε ∧ 0 ≤ C ∧ 0 < n ∧ 0 < b ∧ 0 ≤ aE ∧ aE ≤ 2 * x * b ∧
  x ^ (-(ε / 8)) * n / 2 ≤ nT ∧
  x ^ (-ε) ≤ (nT2 : ℝ) / n ∧ nT2 ≤ n ∧
  x ^ ((1 : ℝ) / 2 - ε) ≤ m ∧ (m : ℝ) ≤ x ^ ((1 : ℝ) / 2 + ε / 2) ∧
  x * m ≤ k ∧ k ≤ (n : ℝ) ^ 2 * x ^ ((1 : ℝ) / 2 - ε) ∧
  Err ≤ x ^ (C * ε) * ((nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k)
    + m * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε))))) ∧
  26 ≤ x ^ (3 * ε / 8)

theorem size_bound : ∀ (C ε x : ℝ) (n nT nT2 m : ℕ) (b k aE Err Gx : ℝ), SizeWindows C ε x n nT nT2 m b k aE Err →
    (nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2) * (Gx - 4 * x ^ ((1 : ℝ) / 2 + ε)) ≤ Err + 2 * (nT : ℝ) * m * b / x →
    Gx ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by
  intro C ε x n nT nT2 m b k aE Err Gx hW hT
  obtain ⟨hx3, hε, hC, hn, hb, haE0, haE, hnT, hd2, hnT2, hm1, hm2, hk1, hk2, hErr, hbig⟩ := hW
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have pos : ∀ u : ℝ, 0 < x ^ u := fun u => Real.rpow_pos_of_pos hx0 u
  have mono : ∀ u v : ℝ, u ≤ v → x ^ u ≤ x ^ v := fun u v h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hP1 : 1 ≤ x ^ (C * ε) := Real.one_le_rpow hx1 (by positivity)
  have hY1 : 1 ≤ x ^ ((1 : ℝ) / 2 + 13 * ε / 8) := Real.one_le_rpow hx1 (by linarith)
  have hXY : x ^ ((1 : ℝ) / 2 + ε) ≤ x ^ ((1 : ℝ) / 2 + 13 * ε / 8) := mono _ _ (by linarith)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (pos _) hm1
  have hnT0 : (0 : ℝ) < nT := lt_of_lt_of_le (by have := pos (-(ε / 8)); positivity) hnT
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk1
  have hQ : 0 < (nT : ℝ) * m * b := by positivity
  have hxX : x ≤ x ^ ((1 : ℝ) / 2 + ε) * m := by
    have e : x ^ ((1 : ℝ) / 2 + ε) * x ^ ((1 : ℝ) / 2 - ε) = x := by
      rw [← SZ.rp hx0]; norm_num
    calc x = x ^ ((1 : ℝ) / 2 + ε) * x ^ ((1 : ℝ) / 2 - ε) := e.symm
      _ ≤ x ^ ((1 : ℝ) / 2 + ε) * m := mul_le_mul_of_nonneg_left hm1 (pos _).le
  have h1 := SZ.T1 hxX hXY hnT0.le hm0.le hb.le haE
  have h2 := SZ.T2 hx0 hY1 hnT0.le hm0.le hb.le hk0 hk1 haE
  have h3 := SZ.T3 (ε := ε) (n := (n : ℝ)) hx0 hm0.le hb.le rfl hm2 hnT hnR.le
  have h4 := SZ.T4 (nT2 := (nT2 : ℝ)) hx0 hx1 hm0.le hb.le hε rfl hnT hnR (by exact_mod_cast hnT2) hk0.le hk2
  have hErr' : Err ≤ 10 * x ^ (C * ε) * x ^ ((1 : ℝ) / 2 + 13 * ε / 8) * ((nT : ℝ) * m * b) := by
    refine le_trans hErr ?_
    have hsum : (nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k)
        + m * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε))))
        ≤ 10 * x ^ ((1 : ℝ) / 2 + 13 * ε / 8) * ((nT : ℝ) * m * b) := by
      have e : (nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k)
          + m * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε))))
          = (nT : ℝ) * aE + (nT : ℝ) * aE * ((m : ℝ) ^ 2 / k) + (m : ℝ) * ((2 * n) * m * b * x ^ ε)
            + (m : ℝ) * ((nT2 : ℝ) * k * b * x ^ ε / (n * (n * x ^ (-ε)))) := by ring
      rw [e]; linarith
    have hP0 : 0 ≤ x ^ (C * ε) := (pos _).le
    calc x ^ (C * ε) * ((nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k)
        + m * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε)))))
        ≤ x ^ (C * ε) * (10 * x ^ ((1 : ℝ) / 2 + 13 * ε / 8) * ((nT : ℝ) * m * b)) :=
          mul_le_mul_of_nonneg_left hsum hP0
      _ = 10 * x ^ (C * ε) * x ^ ((1 : ℝ) / 2 + 13 * ε / 8) * ((nT : ℝ) * m * b) := by ring
  generalize hPd : x ^ (C * ε) = P at hErr' hP1
  generalize hYd : x ^ ((1 : ℝ) / 2 + 13 * ε / 8) = Y at hErr' hY1 hXY
  generalize hXd : x ^ ((1 : ℝ) / 2 + ε) = X at hT hXY
  generalize hQd : (nT : ℝ) * m * b = Q at hErr' hQ
  have hT' : Q * ((nT2 : ℝ) / n / 2) * (Gx - 4 * X) ≤ Err + 2 * Q / x := by
    rw [← hQd]; simpa [mul_assoc] using hT
  generalize hδd : ((nT2 : ℝ) / n) = δ at hT' hd2
  have hδ0 : 0 < δ := lt_of_lt_of_le (pos _) hd2
  have hxδ : 1 ≤ x ^ ε * δ := by
    have := mul_le_mul_of_nonneg_left hd2 (pos ε).le
    have e : x ^ ε * x ^ (-ε) = 1 := by rw [← SZ.rp hx0]; simp
    linarith
  have h2x : 2 / x ≤ 1 := by rw [div_le_one hx0]; linarith
  have hPY : 1 ≤ P * Y := by nlinarith
  have hmain : δ * (Gx - 4 * X) ≤ 22 * (P * Y) := by
    have h1 : Q * (δ / 2 * (Gx - 4 * X)) ≤ Q * (10 * P * Y + 2 / x) := by
      have e1 : Q * (δ / 2 * (Gx - 4 * X)) = Q * (δ / 2) * (Gx - 4 * X) := by ring
      have e2 : Q * (10 * P * Y + 2 / x) = 10 * P * Y * Q + 2 * Q / x := by ring
      rw [e1, e2]; linarith
    have h2 := le_of_mul_le_mul_left h1 hQ
    have e3 : δ * (Gx - 4 * X) = 2 * (δ / 2 * (Gx - 4 * X)) := by ring
    have e4 : 10 * P * Y = 10 * (P * Y) := by ring
    rw [e3]; rw [e4] at h2; linarith
  have hG : Gx - 4 * X ≤ 22 * (P * Y) * x ^ ε := by
    by_cases hc : Gx - 4 * X ≤ 0
    · have : 0 ≤ 22 * (P * Y) * x ^ ε := by have := pos ε; positivity
      linarith
    · have hc' : 0 < Gx - 4 * X := lt_of_not_ge hc
      have hxe := pos ε
      calc Gx - 4 * X ≤ (x ^ ε * δ) * (Gx - 4 * X) := le_mul_of_one_le_left hc'.le hxδ
        _ = x ^ ε * (δ * (Gx - 4 * X)) := by ring
        _ ≤ x ^ ε * (22 * (P * Y)) := mul_le_mul_of_nonneg_left hmain hxe.le
        _ = 22 * (P * Y) * x ^ ε := by ring
  have hZ : P * Y * x ^ ε = x ^ ((1 : ℝ) / 2 + (C + 21 / 8) * ε) := by
    rw [← hPd, ← hYd, ← SZ.rp hx0, ← SZ.rp hx0]; ring_nf
  have hXZ : X ≤ x ^ ((1 : ℝ) / 2 + (C + 21 / 8) * ε) := by
    rw [← hXd]; exact mono _ _ (by have := mul_nonneg hC hε.le; linarith)
  have hfin : x ^ (3 * ε / 8) * x ^ ((1 : ℝ) / 2 + (C + 21 / 8) * ε) = x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by
    rw [← SZ.rp hx0]; ring_nf
  have hZ0 := pos ((1 : ℝ) / 2 + (C + 21 / 8) * ε)
  have hG26 : Gx ≤ 26 * x ^ ((1 : ℝ) / 2 + (C + 21 / 8) * ε) := by
    have : 22 * (P * Y) * x ^ ε = 22 * x ^ ((1 : ℝ) / 2 + (C + 21 / 8) * ε) := by rw [mul_assoc, hZ]
    linarith
  rw [← hfin]
  calc Gx ≤ 26 * x ^ ((1 : ℝ) / 2 + (C + 21 / 8) * ε) := hG26
    _ ≤ x ^ (3 * ε / 8) * x ^ ((1 : ℝ) / 2 + (C + 21 / 8) * ε) := mul_le_mul_of_nonneg_right hbig hZ0.le

/-- **Door: the Stepanov-type growth inequality at every large `x` gives the Riemann hypothesis.** If for every small `ε`
there is `x₀` such that at every `x ≥ x₀` some data satisfy the size windows and
`nT · m · b · (nT2/n)/2 · (Gz x − 4 x^{1/2+ε}) ≤ Err + 2 nT m b/x`, then RH. On the proof path it is the alpo.ge tree's
`RiemannHypothesisOfBalanceAndGrowthData` read through our `Gz` door: the open input is the existence of the data (their
host facts, balance and theta-lift chains). -/
theorem riemannHypothesis_of_stepanov_windows (C ε₁ : ℝ) (hC : 0 ≤ C) (hε₁ : 0 < ε₁)
    (h : ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ (n nT nT2 m : ℕ) (b k aE Err : ℝ), SizeWindows C ε x n nT nT2 m b k aE Err ∧
        (nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2) * (RH.GzDoor.Gz x - 4 * x ^ ((1 : ℝ) / 2 + ε))
          ≤ Err + 2 * (nT : ℝ) * m * b / x) :
    _root_.RiemannHypothesis := by
  refine RH.GzDoor.riemannHypothesis_of_Gz_bound 1 (Or.inl rfl) fun ε' hε' => ?_
  have hC3 : 0 < C + 3 := by linarith
  set ε : ℝ := min (ε₁ / 2) (ε' / (C + 3)) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (div_pos hε' hC3)
  have hεε₁ : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεε' : (C + 3) * ε ≤ ε' := by
    have := min_le_right (ε₁ / 2) (ε' / (C + 3))
    rw [← hεdef] at this
    calc (C + 3) * ε ≤ (C + 3) * (ε' / (C + 3)) := mul_le_mul_of_nonneg_left this hC3.le
      _ = ε' := by field_simp
  obtain ⟨x₀, hx₀⟩ := h ε hε hεε₁
  refine ⟨1, max x₀ 3, fun x hx => ?_⟩
  obtain ⟨n, nT, nT2, m, b, k, aE, Err, hW, hT⟩ := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx1 : 1 ≤ x := le_trans (by norm_num) (le_trans (le_max_right _ _) hx)
  have hb := size_bound C ε x n nT nT2 m b k aE Err (RH.GzDoor.Gz x) hW hT
  calc 1 * RH.GzDoor.Gz x ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by rw [one_mul]; exact hb
    _ ≤ x ^ (1 / 2 + ε') := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ = 1 * x ^ (1 / 2 + ε') := (one_mul _).symm

end RH.StepanovWindows

-- ===== copied verbatim from intake/raw/plans_2026-11-20/letters_characters/LettersCharacters.lean

/-!
# LettersCharacters — the prime letters with holonomy, as Dirichlet characters, under the Riesz weight

The dictionary: a letter is a prime `p` of energy `log p`; the letter wound `k` times is `p^k`, of weight `Λ(p^k) = log p`;
the holonomy of a letter is `χ(p)`, of a word `n` it is `χ(n)`; the class of a word is `n mod N`; flat links are the
trivial character. Under the Riesz weight `(x/n − 1)` of `RH.GzDoor.Sz`:

* `Schi χ x = Σ_{n ≤ x} Λ(n) χ(n) (x/n − 1)`, the twisted Riesz sum; `Schi_one`: at the trivial character of modulus `1`
  it is `Sz x`.
* `re_Schi_le`, `neg_Sz_le_re_Schi`: `−Sz x ≤ Re Schi χ x ≤ Sz x` (each word's holonomy has modulus at most one), so the
  inert count `Sz x − Re Schi χ x` and the split count `Sz x + Re Schi χ x` are nonnegative.
* Coins (a real character: heads `χ(p) = 1`, tails `χ(p) = −1` on each prime letter, `0` on the ramified ones):
  `coin_memory` (`χ(p^k) = χ(p)^k`: the coin remembers), `tails_winding`, `heads_winding`; `Schi_eq_heads_sub_tails`,
  `Sz_eq_heads_add_tails`, `Sz_sub_re_Schi` (`= 2T + R`), `Sz_add_re_Schi` (`= 2H + R`): the two counts above are the
  tails and the heads; `tails_eq_odd_windings`: the tails are the odd windings of the tails letters.
* Two coins: `four_pairCount` (the four flip-pair counts in the four twisted sums), `Gsig_eq`
  (`Schi 1 + Schi ψ − Schi χ − Schi (χψ) = 4 · #(χ tails, ψ heads)`).
* `classCount_eq`: the count of the words in one unit class `a` is `(1/φ(N)) Σ_χ χ(a⁻¹) Schi χ x`.
* `weightCount_eq`: a class weight `w` on `(ZMod N)ˣ` gives `Σ_χ ŵ(χ) Schi χ x`.
* `subgroupCount_eq`, `subgroupCount_eq_re`: the count of the words whose class lies in a subgroup `H` is
  `(|H|/φ(N)) Σ_{χ trivial on H} Schi χ x`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.LettersCharacters

open scoped ArithmeticFunction
open RH.GzDoor

variable {N : ℕ}

/-! ## The twisted Riesz sum -/

/-- `Schi χ x = Σ_{1 ≤ n ≤ x} Λ(n) χ(n) (x/n − 1)`: the Riesz count of the words with their holonomy `χ(n)`. On the
proof path it is the character-twisted sum whose combinations over a family of characters feed the Landau door. -/
def Schi (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod N) * ((x / n - 1 : ℝ) : ℂ)

/-- At the trivial character of modulus `1` the twisted sum is `Sz x`: flat links give the untwisted Riesz sum of the
Guinand–Weil door. -/
theorem Schi_one (x : ℝ) : Schi (1 : DirichletCharacter ℂ 1) x = (Sz x : ℂ) := by
  unfold Schi Sz
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]

/-- On `1 ≤ n ≤ x` the Riesz weight `x/n − 1` is nonnegative. -/
theorem weight_nonneg {x : ℝ} {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) : 0 ≤ x / n - 1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hx0 : (0 : ℝ) ≤ x := by
    by_contra h
    push Not at h
    rw [Nat.floor_eq_zero.2 (by linarith)] at h2
    omega
  have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast h2) (Nat.floor_le hx0)
  rw [sub_nonneg, le_div_iff₀ hn0, one_mul]
  exact hnx

/-- The real part of one word's term is `Λ(n)(x/n − 1) Re χ(n)`. -/
theorem re_term (χ : DirichletCharacter ℂ N) (x : ℝ) (n : ℕ) :
    ((Λ n : ℂ) * χ (n : ZMod N) * ((x / n - 1 : ℝ) : ℂ)).re
      = (Λ n : ℝ) * (x / n - 1) * (χ (n : ZMod N)).re := by
  rw [mul_comm ((Λ n : ℂ)), mul_assoc, ← Complex.ofReal_mul, Complex.re_mul_ofReal]
  ring

/-- `Re Schi χ x = Σ_{n ≤ x} Λ(n)(x/n − 1) Re χ(n)`. -/
theorem re_Schi (χ : DirichletCharacter ℂ N) (x : ℝ) :
    (Schi χ x).re = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (x / n - 1) * (χ (n : ZMod N)).re := by
  unfold Schi
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ => re_term χ x n

/-- **The diamagnetic inequality for letters**: `Re Schi χ x ≤ Sz x`. It is `re_trace_phased_pow_le` (flat links
maximise every closed-walk sum) for the prime letters: each word carries the holonomy `χ(n)` of modulus at most one;
on the proof path it bounds every twisted count by the untwisted one. -/
theorem re_Schi_le (χ : DirichletCharacter ℂ N) (x : ℝ) : (Schi χ x).re ≤ Sz x := by
  rw [re_Schi]
  unfold Sz
  refine Finset.sum_le_sum fun n hn => ?_
  have hw := weight_nonneg hn
  have hre : (χ (n : ZMod N)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hΛ : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have := mul_le_mul_of_nonneg_left hre (mul_nonneg hΛ hw)
  simpa using this

/-- `−Sz x ≤ Re Schi χ x`: the twisted count is bounded below by minus the untwisted one; on the proof path it is the
other half of the diamagnetic pair. -/
theorem neg_Sz_le_re_Schi (χ : DirichletCharacter ℂ N) (x : ℝ) : -Sz x ≤ (Schi χ x).re := by
  rw [re_Schi]
  unfold Sz
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have hw := weight_nonneg hn
  have hre : -1 ≤ (χ (n : ZMod N)).re := by
    have := (Complex.abs_re_le_norm (χ (n : ZMod N))).trans (DirichletCharacter.norm_le_one χ _)
    linarith [neg_abs_le (χ (n : ZMod N)).re]
  have hΛ : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have := mul_le_mul_of_nonneg_left hre (mul_nonneg hΛ hw)
  linarith

/-- **The inert count is nonnegative**: `0 ≤ Sz x − Re Schi χ x = Σ_{n ≤ x} Λ(n)(x/n − 1)(1 − Re χ(n))`, the words
with nontrivial holonomy weighted by `1 − Re χ(n)`; on the proof path it is the index pair `Tr Bᵏ − Re Tr B_Aᵏ ≥ 0`
for the prime letters. -/
theorem inertCount_nonneg (χ : DirichletCharacter ℂ N) (x : ℝ) : 0 ≤ Sz x - (Schi χ x).re :=
  sub_nonneg.2 (re_Schi_le χ x)

/-- `0 ≤ Sz x + Re Schi χ x = Σ_{n ≤ x} Λ(n)(x/n − 1)(1 + Re χ(n))`, the Riesz count of the closed lifts of the
double cover; on the proof path it is the split-count half of the diamagnetic pair. -/
theorem splitCount_nonneg (χ : DirichletCharacter ℂ N) (x : ℝ) : 0 ≤ Sz x + (Schi χ x).re := by
  linarith [neg_Sz_le_re_Schi χ x]

/-! ## Coins: a real character is a coin on each prime letter -/

/-- `χ` is a **coin**: on every unit of `ZMod N` it is heads (`1`) or tails (`−1`); off the units (the ramified letters)
it is `0`. A real Dirichlet character. On the proof path it is the two-sided holonomy whose counts split into heads and
tails. -/
def IsCoin (χ : DirichletCharacter ℂ N) : Prop := ∀ a : ZMod N, IsUnit a → χ a = 1 ∨ χ a = -1

/-- A character of order dividing two is a coin. -/
theorem isCoin_of_sq_eq_one {χ : DirichletCharacter ℂ N} (h : χ ^ 2 = 1) : IsCoin χ := by
  intro a ha
  have h2 : χ a * χ a = 1 := by
    have := congrArg (fun φ : DirichletCharacter ℂ N => φ a) h
    simpa [pow_two, MulChar.mul_apply, MulChar.one_apply ha] using this
  exact mul_self_eq_one_iff.1 h2

/-- Every word of a coin is heads, tails, or ramified (`0`). -/
theorem coin_trichotomy {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (a : ZMod N) :
    χ a = 1 ∨ χ a = -1 ∨ χ a = 0 := by
  by_cases ha : IsUnit a
  · rcases hχ a ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (MulChar.map_nonunit χ ha))

/-- **The coin remembers**: the `k`-th winding of a letter carries `χ(p^k) = χ(p)^k`. On the proof path it is why a
coin's count of a prime power is fixed by the letter's one flip. -/
theorem coin_memory (χ : DirichletCharacter ℂ N) (p k : ℕ) :
    χ ((p ^ k : ℕ) : ZMod N) = χ (p : ZMod N) ^ k := by
  rw [Nat.cast_pow, map_pow]

/-- On a tails letter the windings alternate: `χ(p) = −1 ⇒ χ(p^k) = (−1)^k`. -/
theorem tails_winding (χ : DirichletCharacter ℂ N) {p : ℕ} (h : χ (p : ZMod N) = -1) (k : ℕ) :
    χ ((p ^ k : ℕ) : ZMod N) = (-1) ^ k := by
  rw [coin_memory, h]

/-- On a heads letter every winding is heads: `χ(p) = 1 ⇒ χ(p^k) = 1`. -/
theorem heads_winding (χ : DirichletCharacter ℂ N) {p : ℕ} (h : χ (p : ZMod N) = 1) (k : ℕ) :
    χ ((p ^ k : ℕ) : ZMod N) = 1 := by
  rw [coin_memory, h, one_pow]

/-- The heads count `H x = Σ_{n ≤ x, χ(n) = 1} Λ(n)(x/n − 1)`. -/
def heads (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => χ (n : ZMod N) = 1), (Λ n : ℝ) * (x / n - 1)

/-- The tails count `T x = Σ_{n ≤ x, χ(n) = −1} Λ(n)(x/n − 1)`. -/
def tails (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => χ (n : ZMod N) = -1), (Λ n : ℝ) * (x / n - 1)

/-- The ramified count `Σ_{n ≤ x, χ(n) = 0} Λ(n)(x/n − 1)`: the words sharing a letter with the modulus. -/
def ramified (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => χ (n : ZMod N) = 0), (Λ n : ℝ) * (x / n - 1)

/-- **Heads minus tails**: for a coin, `Schi χ x = H x − T x`. On the proof path it reads the twisted Riesz sum of a
real character as the difference of its two flip counts. -/
theorem Schi_eq_heads_sub_tails {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    Schi χ x = ((heads χ x - tails χ x : ℝ) : ℂ) := by
  unfold Schi heads tails
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases coin_trichotomy hχ (n : ZMod N) with h | h | h <;> norm_num [h]

/-- **Heads plus tails plus ramified**: `Sz x = H x + T x + R x`. -/
theorem Sz_eq_heads_add_tails {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    Sz x = heads χ x + tails χ x + ramified χ x := by
  unfold Sz heads tails ramified
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases coin_trichotomy hχ (n : ZMod N) with h | h | h <;> norm_num [h]

/-- **The inert count is the tails**: for a coin, `Sz x − Re Schi χ x = 2 T x + R x`. On the proof path it names the
nonnegative count of `inertCount_nonneg`: twice the tails plus the ramified letters. -/
theorem Sz_sub_re_Schi {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    Sz x - (Schi χ x).re = 2 * tails χ x + ramified χ x := by
  rw [Schi_eq_heads_sub_tails hχ, Complex.ofReal_re, Sz_eq_heads_add_tails hχ]; ring

/-- **The split count is the heads**: for a coin, `Sz x + Re Schi χ x = 2 H x + R x`. -/
theorem Sz_add_re_Schi {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    Sz x + (Schi χ x).re = 2 * heads χ x + ramified χ x := by
  rw [Schi_eq_heads_sub_tails hχ, Complex.ofReal_re, Sz_eq_heads_add_tails hχ]; ring

/-- A winding `p^k` (`k ≥ 1`) of a coin is tails exactly when the letter is tails and the winding is odd. -/
theorem tails_pow_iff {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) {p k : ℕ} (hk : 0 < k) :
    χ ((p ^ k : ℕ) : ZMod N) = -1 ↔ χ (p : ZMod N) = -1 ∧ Odd k := by
  rw [coin_memory]
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rcases coin_trichotomy hχ (p : ZMod N) with h | h | h
  · rw [h, one_pow]; constructor
    · intro h'; exact absurd h'.symm hne
    · rintro ⟨h', _⟩; exact absurd h' (Ne.symm hne)
  · rw [h, neg_one_pow_eq_neg_one_iff_odd hne]; simp
  · rw [h, zero_pow hk.ne']; constructor
    · intro h'; norm_num at h'
    · rintro ⟨h', _⟩; norm_num at h'

open Classical in
/-- **The tails see only odd windings of tails letters**: `T x = Σ_{n = p^k ≤ x, χ(p) = −1, k odd} Λ(n)(x/n − 1)`, each
term `log p · (x/p^k − 1)` (`Λ(p^k) = log p`). On the proof path it is the outside tree's `askP`: the windings whose
flip lands outside the heads class. -/
theorem tails_eq_odd_windings {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    tails χ x = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ => ∃ p k : ℕ, p.Prime ∧ χ (p : ZMod N) = -1 ∧ Odd k ∧ p ^ k = n),
      (Λ n : ℝ) * (x / n - 1) := by
  classical
  unfold tails
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hΛ : (Λ n : ℝ) = 0
  · simp [hΛ]
  · have hiff : χ (n : ZMod N) = -1 ↔
        ∃ p k : ℕ, p.Prime ∧ χ (p : ZMod N) = -1 ∧ Odd k ∧ p ^ k = n := by
      constructor
      · intro hn
        obtain ⟨p, k, hp, hk, rfl⟩ :=
          (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
        obtain ⟨h1, h2⟩ := (tails_pow_iff hχ hk).1 hn
        exact ⟨p, k, hp, h1, h2, rfl⟩
      · rintro ⟨p, k, _, h1, h2, rfl⟩
        exact (tails_pow_iff hχ h2.pos).2 ⟨h1, h2⟩
    by_cases hn : χ (n : ZMod N) = -1
    · rw [if_pos hn, if_pos (hiff.1 hn)]
    · rw [if_neg hn, if_neg (mt hiff.2 hn)]

/-- The weight of one letter-winding: `Λ(p^k) = log p` for a prime `p` and `k ≥ 1`. -/
theorem vonMangoldt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : (Λ (p ^ k) : ℝ) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]

/-! ## Two coins -/

/-- The count of the words with flips `(s, t)` under the two coins `(χ, ψ)`:
`Σ_{n ≤ x, χ(n) = s, ψ(n) = t} Λ(n)(x/n − 1)`. -/
def pairCount (χ ψ : DirichletCharacter ℂ N) (s t : ℂ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => χ (n : ZMod N) = s ∧ ψ (n : ZMod N) = t),
    (Λ n : ℝ) * (x / n - 1)

/-- **The four class counts of two coins**: for flips `s, t ∈ {1, −1}`,
`4 · #(χ = s, ψ = t) = Schi 1 + s Schi χ + t Schi ψ + s t Schi (χψ)` (the trivial character of modulus `N`, so the
ramified letters drop out exactly). On the proof path it is the outside tree's two-coin group `E0` read on our letters. -/
theorem four_pairCount {χ ψ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (hψ : IsCoin ψ) {s t : ℂ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (x : ℝ) :
    4 * (pairCount χ ψ s t x : ℂ)
      = Schi (1 : DirichletCharacter ℂ N) x + s * Schi χ x + t * Schi ψ x + s * t * Schi (χ * ψ) x := by
  classical
  unfold pairCount Schi
  rw [Finset.sum_filter]
  push_cast
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MulChar.mul_apply]
  by_cases hu : IsUnit (n : ZMod N)
  · rw [MulChar.one_apply hu]
    rcases hχ _ hu with h1 | h1 <;> rcases hψ _ hu with h2 | h2 <;>
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [h1, h2] <;> ring
  · have h1 := MulChar.map_nonunit χ hu
    have h2 := MulChar.map_nonunit ψ hu
    simp only [h1, h2, MulChar.map_nonunit (1 : DirichletCharacter ℂ N) hu]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

/-- **The outside tree's `Gsig` on our letters**: `Schi 1 + Schi ψ − Schi χ − Schi (χψ) = 4 · #(χ tails, ψ heads)`. On
the proof path it is the signed combination whose positivity the outside tree's sign step reads. -/
theorem Gsig_eq {χ ψ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (hψ : IsCoin ψ) (x : ℝ) :
    Schi (1 : DirichletCharacter ℂ N) x + Schi ψ x - Schi χ x - Schi (χ * ψ) x = 4 * (pairCount χ ψ (-1) 1 x : ℂ) := by
  rw [four_pairCount hχ hψ (Or.inr rfl) (Or.inl rfl)]; ring

/-! ## Class counts by orthogonality -/

/-- The Riesz count of the words in the class `a`: `Σ_{n ≤ x, n ≡ a (mod N)} Λ(n)(x/n − 1)`. On the proof path it is
the count of the letters with one given holonomy class, which orthogonality expands in the twisted sums. -/
def classCount (a : ZMod N) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod N) = a), (Λ n : ℝ) * (x / n - 1)

/-- The class count as a sum over all words with the class indicator. -/
theorem classCount_eq_sum (a : ZMod N) (x : ℝ) :
    (classCount a x : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if a = (n : ZMod N) then (Λ n : ℂ) * ((x / n - 1 : ℝ) : ℂ) else 0 := by
  unfold classCount
  rw [Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : (n : ZMod N) = a
  · rw [if_pos h, if_pos h.symm]; push_cast; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

/-- **Class counts by orthogonality**: for a unit `a` of `ZMod N`,
`Σ_{n ≤ x, n ≡ a} Λ(n)(x/n − 1) = (1/φ(N)) Σ_χ χ(a⁻¹) Schi χ x`. On the proof path it writes the count of one class of
letters as a combination of the twisted Riesz sums. -/
theorem classCount_eq [NeZero N] {a : ZMod N} (ha : IsUnit a) (x : ℝ) :
    (classCount a x : ℂ)
      = (1 / (N.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * Schi χ x := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_neZero N)).ne'
  rw [classCount_eq_sum]
  unfold Schi
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hterm : ∀ χ : DirichletCharacter ℂ N,
      1 / (N.totient : ℂ) * (χ a⁻¹ * ((Λ n : ℂ) * χ (n : ZMod N) * ((x / n - 1 : ℝ) : ℂ)))
        = (1 / (N.totient : ℂ) * ((Λ n : ℂ) * ((x / n - 1 : ℝ) : ℂ))) * (χ a⁻¹ * χ (n : ZMod N)) := by
    intro χ; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  split_ifs
  · field_simp
  · simp

/-! ## Class weights -/

section Weights

variable [NeZero N]

open Classical in
/-- A class weight `w` on `(ZMod N)ˣ` extended by `0` to the non-units of `ZMod N`. -/
def wExt (w : (ZMod N)ˣ → ℂ) (b : ZMod N) : ℂ := if h : IsUnit b then w h.unit else 0

/-- The extended weight is the sum of `w` over the units equal to `b`. -/
theorem wExt_eq_sum (w : (ZMod N)ˣ → ℂ) (b : ZMod N) :
    wExt w b = ∑ a : (ZMod N)ˣ, if (a : ZMod N) = b then w a else 0 := by
  unfold wExt
  split_ifs with h
  · rw [Finset.sum_eq_single h.unit]
    · rw [if_pos (IsUnit.unit_spec h)]
    · intro a _ hne
      rw [if_neg]
      intro hab
      exact hne (Units.ext (hab.trans (IsUnit.unit_spec h).symm))
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro hab
    exact h (hab ▸ a.isUnit)

/-- The weighted Riesz count `Σ_{n ≤ x} Λ(n) w(n mod N) (x/n − 1)`, the words prime to `N` weighted by their class
(the others carry weight `0`). On the proof path it is the general class-weighted count of the letters. -/
def weightCount (w : (ZMod N)ˣ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * wExt w (n : ZMod N) * ((x / n - 1 : ℝ) : ℂ)

/-- The character transform of a class weight: `ŵ(χ) = (1/φ(N)) Σ_a w(a) χ(a⁻¹)`. -/
def hat (w : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) : ℂ :=
  (1 / (N.totient : ℂ)) * ∑ a : (ZMod N)ˣ, w a * χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N)

/-- The weighted count is the sum of `w` against the class counts. -/
theorem weightCount_eq_sum_classCount (w : (ZMod N)ˣ → ℂ) (x : ℝ) :
    weightCount w x = ∑ a : (ZMod N)ˣ, w a * (classCount (a : ZMod N) x : ℂ) := by
  unfold weightCount
  simp_rw [classCount_eq_sum, wExt_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases h : (a : ZMod N) = n
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; ring

/-- **A class weight in characters**: `Σ_{n ≤ x} Λ(n) w(n) (x/n − 1) = Σ_χ ŵ(χ) Schi χ x`. On the proof path it turns
any class-weighted count of the letters into a combination of the twisted Riesz sums with coefficients `ŵ(χ)`. -/
theorem weightCount_eq (w : (ZMod N)ˣ → ℂ) (x : ℝ) :
    weightCount w x = ∑ χ : DirichletCharacter ℂ N, hat w χ * Schi χ x := by
  rw [weightCount_eq_sum_classCount]
  simp_rw [classCount_eq (Units.isUnit _), ZMod.inv_coe_unit]
  unfold hat
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ## Subgroups: the split letters -/

/-- `χ` is trivial on the subgroup `H`: `χ(u) = 1` for every `u ∈ H`, i.e. `χ` factors through `(ZMod N)ˣ ⧸ H`. -/
def TrivialOn (H : Subgroup (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ u ∈ H, χ (u : ZMod N) = 1

open Classical in
/-- The class weight of a subgroup `H`: `1` on `H`, `0` off it. -/
def ind (H : Subgroup (ZMod N)ˣ) (a : (ZMod N)ˣ) : ℂ := if a ∈ H then 1 else 0

/-- `χ ∘ inv` restricted to `H`, as a monoid hom `H →* ℂ`. -/
def resInv (H : Subgroup (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : H →* ℂ where
  toFun h := χ (((h : (ZMod N)ˣ)⁻¹ : (ZMod N)ˣ) : ZMod N)
  map_one' := by simp
  map_mul' h k := by
    simp only [Subgroup.coe_mul, mul_inv, Units.val_mul, map_mul]

omit [NeZero N] in
theorem resInv_eq_one_iff (H : Subgroup (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    resInv H χ = 1 ↔ TrivialOn H χ := by
  constructor
  · intro h u hu
    have := DFunLike.congr_fun h ⟨u⁻¹, H.inv_mem hu⟩
    simpa [resInv] using this
  · intro h
    ext k
    simpa [resInv] using h _ (H.inv_mem k.2)

open Classical in
/-- **The transform of a subgroup's weight**: `ŵ(χ) = |H|/φ(N)` if `χ` is trivial on `H`, and `0` otherwise (the sum
of a nontrivial character over the finite group `H` vanishes). On the proof path it makes the split count a combination
of twisted sums with equal nonnegative coefficients. -/
theorem hat_ind (H : Subgroup (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    hat (ind H) χ = if TrivialOn H χ then (Nat.card H : ℂ) / (N.totient : ℂ) else 0 := by
  unfold hat ind
  have hsum : ∑ a : (ZMod N)ˣ, (if a ∈ H then (1 : ℂ) else 0) * χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N)
      = ∑ h : H, resInv H χ h := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun a => by simp) (fun a => χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N))
  rw [hsum, sum_hom_units, Nat.card_eq_fintype_card]
  by_cases h : TrivialOn H χ
  · rw [if_pos ((resInv_eq_one_iff H χ).2 h), if_pos h]; ring
  · rw [if_neg (mt (resInv_eq_one_iff H χ).1 h), if_neg h]; ring

open Classical in
/-- The Riesz count of the words whose class lies in `H`: `Σ_{n ≤ x, n mod N ∈ H} Λ(n)(x/n − 1)`. With `H` the kernel
of a quotient of `(ZMod N)ˣ` these are the words with trivial holonomy in the quotient (the split letters); on the proof
path it is the count a weighted-family Landau door takes as input. -/
def subgroupCount (H : Subgroup (ZMod N)ˣ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ u ∈ H, (u : ZMod N) = n), (Λ n : ℝ) * (x / n - 1)

open Classical in
theorem wExt_ind (H : Subgroup (ZMod N)ˣ) (b : ZMod N) :
    wExt (ind H) b = if ∃ u ∈ H, (u : ZMod N) = b then 1 else 0 := by
  classical
  unfold wExt ind
  by_cases hb : IsUnit b
  · rw [dif_pos hb]
    have : (hb.unit ∈ H) ↔ ∃ u ∈ H, (u : ZMod N) = b := by
      constructor
      · intro h; exact ⟨hb.unit, h, hb.unit_spec⟩
      · rintro ⟨u, hu, rfl⟩
        have : hb.unit = u := Units.ext hb.unit_spec
        rwa [this]
    by_cases h : hb.unit ∈ H
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (mt this.2 h)]
  · rw [dif_neg hb, if_neg]
    rintro ⟨u, _, rfl⟩
    exact hb u.isUnit

theorem subgroupCount_eq_weightCount (H : Subgroup (ZMod N)ˣ) (x : ℝ) :
    (subgroupCount H x : ℂ) = weightCount (ind H) x := by
  classical
  unfold subgroupCount weightCount
  rw [Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [wExt_ind]
  by_cases h : ∃ u ∈ H, (u : ZMod N) = n
  · rw [if_pos h, if_pos h]; push_cast; ring
  · rw [if_neg h, if_neg h]; simp

open Classical in
/-- **The split count in characters**: for a subgroup `H` of `(ZMod N)ˣ`,
`Σ_{n ≤ x, n mod N ∈ H} Λ(n)(x/n − 1) = (|H|/φ(N)) Σ_{χ trivial on H} Schi χ x`. On the proof path it is the input of
the weighted-family Landau door: the count of the split letters is a combination of the twisted Riesz sums over the
characters of `(ZMod N)ˣ ⧸ H`, all with the same nonnegative weight. -/
theorem subgroupCount_eq (H : Subgroup (ZMod N)ˣ) (x : ℝ) :
    (subgroupCount H x : ℂ)
      = ((Nat.card H : ℂ) / (N.totient : ℂ))
          * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (TrivialOn H), Schi χ x := by
  rw [subgroupCount_eq_weightCount, weightCount_eq, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [hat_ind]
  split_ifs <;> ring

open Classical in
/-- The split count in characters, real form:
`Σ_{n ≤ x, n mod N ∈ H} Λ(n)(x/n − 1) = (|H|/φ(N)) Σ_{χ trivial on H} Re Schi χ x`. On the proof path it is the real
statement the weighted-family door reads, with weights `|H|/φ(N) ≥ 0`. -/
theorem subgroupCount_eq_re (H : Subgroup (ZMod N)ˣ) (x : ℝ) :
    subgroupCount H x
      = ((Nat.card H : ℝ) / (N.totient : ℝ))
          * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (TrivialOn H), (Schi χ x).re := by
  have h := congrArg Complex.re (subgroupCount_eq H x)
  rw [Complex.ofReal_re] at h
  rw [h, ← Complex.re_sum]
  have : ((Nat.card H : ℂ) / (N.totient : ℂ)) = (((Nat.card H : ℝ) / (N.totient : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

end Weights

end RH.LettersCharacters

-- ===== copied verbatim from intake/raw/plans_2026-11-20/kerr_of_rh/KerrOfRH.lean

/-!
# The Kerr picture from any proof of the Riemann hypothesis

`KerrPicture` bundles the right-hand sides of the record's equivalences `RiemannHypothesis ↔ X` that read the zeros
of `ζ` as black-hole, light-cone and scattering data. `kerrPicture_of_rh` turns any `h : RiemannHypothesis` into the
whole picture; `kerrPicture_iff_rh` says the picture is RH.
-/

noncomputable section

namespace RH.KerrOfRH

open Complex

/-- The Kerr / spacetime reading of the zeros of `ζ`: each field is a statement the record proves equivalent to
Mathlib's `RiemannHypothesis`. On the proof path it is the dictionary that any proof of the root makes unconditional. -/
structure KerrPicture : Prop where
  /-- Every zero of `ξ` has its Hecke pair `q^ρ + q^{1−ρ}` within the Ramanujan circle `|·|² ≤ 4q` at every prime `q`. -/
  pairs_within : ∀ u : RH.Thesis.Xi.XiZeros, ∀ p : ℕ, p.Prime → RH.BoundGivesHeat.PairWithin p u.val
  /-- Every zero of `ξ` pays its heat by its turn at every prime `q`:
  `sinh²((Re ρ − ½) log q) ≤ sin²(Im ρ · log q)`. -/
  heat_paid_by_turn : ∀ u : RH.Thesis.Xi.XiZeros, ∀ p : ℕ, p.Prime →
    Real.sinh ((u.val.re - 1 / 2) * Real.log p) ^ 2 ≤ Real.sin (u.val.im * Real.log p) ^ 2
  /-- The window form of the Ramanujan bound `W(T_q v) ≤ 4q · W(v)` holds at every prime `q`. -/
  ramanujan_at : ∀ q : ℕ, q.Prime → RH.BoundGivesHeat.RamanujanAt q
  /-- The record's Ramanujan bound holds. -/
  ramanujan_bound : RH.Companion.RamanujanBound
  /-- At every integer level `n ≥ 4`, every zero pair off the line pays its heat with its own cold. -/
  pays_heat : ∀ n : ℕ, 4 ≤ n → RH.HeatStep.PaysHeatAt n
  /-- Up to every height `T ≥ 0`, the zeros owed in the strip are no more than the coin's zeros on the line. -/
  coin_pays : ∀ T : ℝ, 0 ≤ T → (RH.CoinDoor.Owed T).encard ≤ (RH.CoinDoor.Paid T).encard
  /-- Every rung `D > 2` in the confined phase (`z(y_D) ≤ 1`) is definite. -/
  confined_rungs : ∀ D : ℝ, 2 < D → RH.HawkingPage.z (RH.HawkingPage.yRung D) ≤ 1 → RH.FoldOrbits.RungDefinite D
  /-- Every rung `D > 2` strictly in the confined phase (`z(y_D) < 1`) is definite. -/
  strictly_confined_rungs :
    ∀ D : ℝ, 2 < D → RH.HawkingPage.z (RH.HawkingPage.yRung D) < 1 → RH.FoldOrbits.RungDefinite D
  /-- Every rung whose temperature lies in the window `(2√2, 3)` is definite. -/
  window_rungs : ∀ D : ℝ, 2 * √2 < RH.HorizonWindow.rungTemp D → RH.HorizonWindow.rungTemp D < 3 →
    RH.FoldOrbits.RungDefinite D
  /-- The two horizons of every nontrivial zero coincide: `‖2^{−s}‖ = ‖2^{s−1}‖`. -/
  zero_horizons_coincide : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    ‖((2 : ℝ) : ℂ) ^ (-s)‖ = ‖((2 : ℝ) : ℂ) ^ (s - 1)‖
  /-- Every nontrivial zero is confined on the light cone at `p = 2`: `λ = 2^s + 2^{1−s}` is real with `λ² ≤ 8`. -/
  zeros_confined : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    (RH.LightCone.lam 2 s).im = 0 ∧ (RH.LightCone.lam 2 s).re ^ 2 ≤ 4 * 2
  /-- Every nontrivial zero is confined on the light cone of every base `p > 1`: `λ = p^s + p^{1−s}` is real with
  `λ² ≤ 4p`. -/
  zeros_confined_every_base : ∀ p : ℝ, 1 < p → ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) →
    s ≠ 1 → (RH.LightCone.lam p s).im = 0 ∧ (RH.LightCone.lam p s).re ^ 2 ≤ 4 * p
  /-- Every rung `D` with `2 < D ≤ 4` is definite. -/
  rungs_definite : ∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D
  /-- Every nontrivial zero (open strip) lies on the line `Re = ½`. -/
  nontrivial_zeros_on_line : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ρ.re = 1 / 2
  /-- Every zero of `ζ` in the open strip lies on the line `Re = ½`. -/
  strip_zeros_on_line : ∀ ρ : ℂ, RH.FoldOrbits.StripZero ρ → ρ.re = 1 / 2
  /-- Every scattering resonance of the modular surface (a pole `s` of `φ` with `0 < Re s < ½`) has `Re s = ¼`. -/
  resonances_quarter : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s →
    s.re = 1 / 4
  /-- Every nontrivial zero sits in the gap between the slits: `3 − (2^ρ + 2^{1−ρ})` is real and in
  `[e^{−2 arsinh 1}, e^{2 arsinh 1}]`. -/
  zeros_in_gap : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → (RH.Bootstrap.Kerr.slitVar ρ).im = 0 ∧
    Real.exp (-(2 * Real.arsinh 1)) ≤ (RH.Bootstrap.Kerr.slitVar ρ).re ∧
    (RH.Bootstrap.Kerr.slitVar ρ).re ≤ Real.exp (2 * Real.arsinh 1)
  /-- At every nontrivial zero some level `ℓ > 1` keeps all its windings within `C (√ℓ)^k`. -/
  winding_bound : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ∃ ℓ : ℝ, 1 < ℓ ∧ ∃ C : ℝ, ∀ k : ℕ,
    ‖((ℓ : ℂ) ^ ρ) ^ k + ((ℓ : ℂ) ^ (1 - ρ)) ^ k‖ ≤ C * Real.sqrt ℓ ^ k
  /-- At every nontrivial zero the Hecke values at the primes 2 and 3 are real. -/
  real_hecke_two_three : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ →
    (((2 : ℝ) : ℂ) ^ ρ + ((2 : ℝ) : ℂ) ^ (1 - ρ)).im = 0 ∧
    (((3 : ℝ) : ℂ) ^ ρ + ((3 : ℝ) : ℂ) ^ (1 - ρ)).im = 0
  /-- The thesis statement of RH holds. -/
  thesis_rh : RH.Thesis.RiemannHypothesis

/-- Mathlib's `RiemannHypothesis` gives the whole Kerr picture. On the proof path it is the one line that turns any
proof of the root into every field of the dictionary. -/
theorem kerrPicture_of_rh (h : RiemannHypothesis) : KerrPicture where
  pairs_within := RH.BoundGivesHeat.rh_iff_pairsWithin.mp h
  heat_paid_by_turn := fun u p hp =>
    (RH.BoundGivesHeat.pairWithin_iff hp.pos u.val).mp (RH.BoundGivesHeat.rh_iff_pairsWithin.mp h u p hp)
  ramanujan_at := fun _ hq => (RH.BoundGivesHeat.rh_iff_ramanujanAt hq).mp h
  ramanujan_bound := RH.BoundGivesHeat.rh_iff_ramanujanBound.mp h
  pays_heat := RH.HeatStep.rh_iff_paysHeat.mp h
  coin_pays := RH.CoinDoor.rh_iff_coin_pays.mp h
  confined_rungs := RH.HawkingPage.rh_iff_confined_rungs.mp h
  strictly_confined_rungs := RH.HawkingPage.rh_iff_strictly_confined_rungs.mp h
  window_rungs := RH.HorizonWindow.rh_iff_window_rungs.mp h
  zero_horizons_coincide := RH.HorizonWindow.rh_iff_zero_horizons_coincide.mp h
  zeros_confined := RH.LightCone.rh_iff_zeros_confined.mp h
  zeros_confined_every_base := fun _ hp s hs hn h1 =>
    (RH.LightCone.re_half_iff_confined hp s).mp (h s hs hn h1)
  rungs_definite := RH.Connections.rungDefinite_all_iff_rh.mpr h
  nontrivial_zeros_on_line := RH.Counting.D.rh_iff_strip.mp h
  strip_zeros_on_line := RH.FoldOrbits.rh_iff_strip.mp h
  resonances_quarter := RH.Paths.Scattering.rh_iff_resonances_quarter.mp h
  zeros_in_gap := RH.Bootstrap.Kerr.rh_iff_zeros_in_gap.mp h
  winding_bound := RH.Bootstrap.Winding.rh_iff_winding_bound.mp h
  real_hecke_two_three := RH.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three.mp h
  thesis_rh := RH.Connections.thesisRH_iff_rh.mpr h

/-- The Kerr picture gives Mathlib's `RiemannHypothesis` (from its field `zero_horizons_coincide` alone). On the proof
path it says the picture is no weaker than the root. -/
theorem rh_of_kerrPicture (k : KerrPicture) : RiemannHypothesis :=
  RH.HorizonWindow.rh_iff_zero_horizons_coincide.mpr k.zero_horizons_coincide

/-- The Kerr picture holds iff Mathlib's `RiemannHypothesis` holds. On the proof path it is the dictionary as one
equivalence with the root. -/
theorem kerrPicture_iff_rh : KerrPicture ↔ RiemannHypothesis :=
  ⟨rh_of_kerrPicture, kerrPicture_of_rh⟩

/-- No Dirichlet `L`-function vanishes right of `Re = ½` (`EveryCharacter`) gives the whole Kerr picture. On the proof
path it is the picture from GRH for Dirichlet characters, through `riemannHypothesis_of_everyCharacter`. -/
theorem kerrPicture_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) : KerrPicture :=
  kerrPicture_of_rh (RH.AlpoClose.riemannHypothesis_of_everyCharacter h)

/-- Mathlib's `RiemannHypothesis` gives that the two horizons `‖2^{−s}‖` and `‖2^{s−1}‖` of every nontrivial zero
coincide. On the proof path it is the horizon field of the picture, cited alone. -/
theorem zero_horizons_coincide_of_rh (h : RiemannHypothesis) (s : ℂ) (hs : riemannZeta s = 0)
    (hn : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    ‖((2 : ℝ) : ℂ) ^ (-s)‖ = ‖((2 : ℝ) : ℂ) ^ (s - 1)‖ :=
  (kerrPicture_of_rh h).zero_horizons_coincide s hs hn h1

/-- Mathlib's `RiemannHypothesis` gives that every zero of `ξ` has its Hecke pair within the Ramanujan circle at every
prime. On the proof path it is the pair field of the picture, cited alone. -/
theorem pairs_within_of_rh (h : RiemannHypothesis) (u : RH.Thesis.Xi.XiZeros) (p : ℕ) (hp : p.Prime) :
    RH.BoundGivesHeat.PairWithin p u.val :=
  (kerrPicture_of_rh h).pairs_within u p hp

/-- Mathlib's `RiemannHypothesis` gives that every zero of `ξ` pays its heat by its turn at every prime `q`:
`sinh²((Re ρ − ½) log q) ≤ sin²(Im ρ · log q)`. On the proof path it is the heat field of the picture, cited alone. -/
theorem heat_paid_by_turn_of_rh (h : RiemannHypothesis) (u : RH.Thesis.Xi.XiZeros) (p : ℕ) (hp : p.Prime) :
    Real.sinh ((u.val.re - 1 / 2) * Real.log p) ^ 2 ≤ Real.sin (u.val.im * Real.log p) ^ 2 :=
  (kerrPicture_of_rh h).heat_paid_by_turn u p hp

/-- Mathlib's `RiemannHypothesis` gives that every nontrivial zero is confined on the light cone of every base
`p > 1`. On the proof path it is the light-cone field of the picture, cited alone. -/
theorem zeros_confined_of_rh (h : RiemannHypothesis) (p : ℝ) (hp : 1 < p) (s : ℂ) (hs : riemannZeta s = 0)
    (hn : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    (RH.LightCone.lam p s).im = 0 ∧ (RH.LightCone.lam p s).re ^ 2 ≤ 4 * p :=
  (kerrPicture_of_rh h).zeros_confined_every_base p hp s hs hn h1

/-- The Kerr picture off the repository's root `RH.riemann_hypothesis`. On the proof path it is the picture that
becomes unconditional when the root closes. -/
theorem kerrPicture : KerrPicture := kerrPicture_of_rh RH.riemann_hypothesis

end RH.KerrOfRH

#print axioms RH.CoinLatch.coin_pays_iff_ramanujanAt
#print axioms RH.CoinPays.coin_pays
#print axioms RH.CoinPays.ramanujanAt
#print axioms RH.StepanovWindows.size_bound
#print axioms RH.StepanovWindows.riemannHypothesis_of_stepanov_windows
#print axioms RH.LettersCharacters.re_Schi_le
#print axioms RH.LettersCharacters.coin_memory
#print axioms RH.LettersCharacters.tails_eq_odd_windings
#print axioms RH.LettersCharacters.Gsig_eq
#print axioms RH.LettersCharacters.subgroupCount_eq
#print axioms RH.KerrOfRH.kerrPicture_of_rh
#print axioms RH.KerrOfRH.rh_of_kerrPicture
#print axioms RH.KerrOfRH.kerrPicture_iff_rh
#print axioms RH.KerrOfRH.kerrPicture_of_everyCharacter
#print axioms RH.KerrOfRH.kerrPicture
