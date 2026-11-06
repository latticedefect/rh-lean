-- VENDORED from intake/raw/plans_2026-11-01/ruelle/AsanoLemma.lean@3fa75e06 (whole file; commit 3fa75e06, Asano contraction in general): the module laid out at Gate A as Plans.Nov01.Ruelle.AsanoLemma, minus the
-- declarations frozen in [], namespaces {'ClassicalRH.LeeYang': 'RH.Ruelle', 'ClassicalRH.BrandtData': 'RH.Ruelle.BrandtData'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit34. Do not edit; regenerate.
import Vendor.Nov01.Ruelle.Proof
import Definitions.Def_RH_Ruelle_Proof

/-!
# The Asano contraction lemma and the multi-affine split

## Corpus search record (2026-09-03, re-run per the rebuild rule)

`grep -rniE "asano|multiaffine|polydisc" .lake/packages/mathlib/Mathlib ClassicalRH RiemannHypothesis`
finds no Asano/multi-affine-polydisc lemma anywhere in Mathlib or in the sibling
corpora (`ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/`). Every
hit is either this file itself or a docstring in `NSpin.lean`, `Close.lean`,
`Full.lean`, `NSpinFull.lean` pointing back at the same gap recorded in
`NSpinFull.ruelle_core_vendored`'s docstring, or the unrelated `FlankStep.lean` /
`TheClose.lean` Weil-form flank step which explicitly records its own
"no Schur-complement / Asano-step / flank-domination lemma" finding. The
lemma below (`asano_general_vendored`) is therefore built from scratch, standing only
on Mathlib's triangle inequality (`norm_add_le`), `norm_sub_norm_le`, and
`le_on_closure` / `closure_ball` (to extend an open-disc inequality to the
closed disc by continuity) — no corpus file reduces this work.

## Contents

* `asano_general_vendored` — the general (non-Hermitian) 2-variable Asano contraction:
  if `A + Bx + Cy + Dxy ≠ 0` on the open bidisc, then `‖D‖ ≤ ‖A‖` and
  `A + Dz ≠ 0` on the open disc. This is the classical Asano 1970 /
  Ruelle 2010 Proposition 2.2 lemma, proved here by an elementary
  triangle-inequality argument (no Rouché / argument principle /
  Grace–Walsh–Szegő needed).
* `biaffine_split_vendored` — a purely combinatorial identity: any Finset-sum of the
  shape `Σ_S w(S) · ∏_{k∈S} z(k)` (multi-affine in each `z(k)` since the
  coefficients `w(S)` do not depend on `z`) splits, for two fixed distinct
  indices `i ≠ j`, into `A + z(i)·B + z(j)·C + z(i)·z(j)·D` with `A,B,C,D`
  given by explicit filtered sums. This is the generic engine behind the
  Ising partition function's bi-affine structure in any two spin variables;
  it does not reference `isingZ` (which lives in `NSpinFull.lean`, imported
  *after* this file) so it is proved here for a fully general weight `w`.
-/

namespace RH.Ruelle.AsanoLemma

open Complex RH.Ruelle.Proof

noncomputable section

/-! ## Step A: the general Asano contraction -/

/-- **Helper**: given nonzero `u v : ℂ`, there is a unit-norm `w` with
    `u * w` equal to the nonnegative real multiple `(‖u‖/‖v‖) • v` of `v`. -/
theorem exists_unit_aligning_vendored {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ u * w = ((‖u‖ / ‖v‖ : ℝ) : ℂ) * v := by
  have hun : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  have hd : (0 : ℝ) < ‖v‖ * ‖u‖ := mul_pos hvn hun
  have hune : ‖u‖ ≠ 0 := hun.ne'
  have hvne : ‖v‖ ≠ 0 := hvn.ne'
  refine ⟨(v * (starRingEnd ℂ) u) / ((‖v‖ * ‖u‖ : ℝ) : ℂ), ?_, ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd]
    exact div_self hd.ne'
  · have hkey : u * (v * (starRingEnd ℂ) u) = v * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [show u * (v * (starRingEnd ℂ) u) = v * (u * (starRingEnd ℂ) u) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hscalar : ((‖u‖ ^ 2 : ℝ) : ℂ) / ((‖v‖ * ‖u‖ : ℝ) : ℂ) = ((‖u‖ / ‖v‖ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]
      congr 1
      field_simp
    rw [← mul_div_assoc, hkey, mul_div_assoc, hscalar]
    ring

/-- **The general Asano contraction lemma** (Asano 1970 / Ruelle 2010,
    Proposition 2.2). If `A + Bx + Cy + Dxy` never vanishes on the open
    unit bidisc, then `‖D‖ ≤ ‖A‖`, and consequently `A + Dz` never
    vanishes on the open unit disc. Proved by an elementary
    triangle-inequality argument: the hypothesis is used to derive, for
    each fixed `y` (resp. `x`) in the closed disc, a norm inequality
    `‖B + Dy‖ ≤ ‖A + Cy‖` (resp. `‖C + Dx‖ ≤ ‖A + Bx‖`); specializing to
    two well-chosen unit vectors and combining the two resulting
    inequalities gives `‖D‖ ≤ ‖A‖`. -/
theorem asano_general_vendored (A B C D : ℂ)
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    ‖D‖ ≤ ‖A‖ ∧ ∀ z : ℂ, ‖z‖ < 1 → A + D * z ≠ 0 := by
  have hA0 : A ≠ 0 := by
    have h00 := h 0 0 (by norm_num) (by norm_num)
    simpa using h00
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  -- open-disc contraction inequalities, proved by solving for the other
  -- variable and invoking `h` at the resulting point.
  have hy_open : ∀ y : ℂ, ‖y‖ < 1 → ‖B + D * y‖ ≤ ‖A + C * y‖ := by
    intro y hy
    by_contra hcon
    push_neg at hcon
    have hBDy : B + D * y ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hcon
      exact absurd hcon (not_lt.mpr (norm_nonneg _))
    have hxnorm : ‖(-(A + C * y) / (B + D * y))‖ < 1 := by
      rw [norm_div, norm_neg]
      exact (div_lt_one (norm_pos_iff.mpr hBDy)).mpr hcon
    have hcancel : (-(A + C * y) / (B + D * y)) * (B + D * y) = -(A + C * y) :=
      div_mul_cancel₀ _ hBDy
    apply h _ y hxnorm hy
    calc A + B * (-(A + C * y) / (B + D * y)) + C * y
          + D * ((-(A + C * y) / (B + D * y)) * y)
        = (A + C * y) + (-(A + C * y) / (B + D * y)) * (B + D * y) := by ring
      _ = (A + C * y) + -(A + C * y) := by rw [hcancel]
      _ = 0 := by ring
  have hx_open : ∀ x : ℂ, ‖x‖ < 1 → ‖C + D * x‖ ≤ ‖A + B * x‖ := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have hCDx : C + D * x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hcon
      exact absurd hcon (not_lt.mpr (norm_nonneg _))
    have hynorm : ‖(-(A + B * x) / (C + D * x))‖ < 1 := by
      rw [norm_div, norm_neg]
      exact (div_lt_one (norm_pos_iff.mpr hCDx)).mpr hcon
    have hcancel : (-(A + B * x) / (C + D * x)) * (C + D * x) = -(A + B * x) :=
      div_mul_cancel₀ _ hCDx
    apply h x _ hx hynorm
    calc A + B * x + C * (-(A + B * x) / (C + D * x))
          + D * (x * (-(A + B * x) / (C + D * x)))
        = (A + B * x) + (-(A + B * x) / (C + D * x)) * (C + D * x) := by ring
      _ = (A + B * x) + -(A + B * x) := by rw [hcancel]
      _ = 0 := by ring
  -- extend both inequalities from the open to the closed disc by continuity
  have hy_closed : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖B + D * y‖ ≤ ‖A + C * y‖ := by
    intro y hy
    have hmem : y ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hy
    rw [← closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hmem
    have hcont1 : ContinuousOn (fun y : ℂ => ‖B + D * y‖) (closure (Metric.ball (0 : ℂ) 1)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).norm.continuousOn
    have hcont2 : ContinuousOn (fun y : ℂ => ‖A + C * y‖) (closure (Metric.ball (0 : ℂ) 1)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).norm.continuousOn
    exact le_on_closure (fun x hx => hy_open x (by simpa using hx)) hcont1 hcont2 hmem
  have hx_closed : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖C + D * x‖ ≤ ‖A + B * x‖ := by
    intro x hx
    have hmem : x ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hx
    rw [← closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hmem
    have hcont1 : ContinuousOn (fun x : ℂ => ‖C + D * x‖) (closure (Metric.ball (0 : ℂ) 1)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).norm.continuousOn
    have hcont2 : ContinuousOn (fun x : ℂ => ‖A + B * x‖) (closure (Metric.ball (0 : ℂ) 1)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).norm.continuousOn
    exact le_on_closure (fun x hx => hx_open x (by simpa using hx)) hcont1 hcont2 hmem
  have hBleA : ‖B‖ ≤ ‖A‖ := by simpa using hy_closed 0 (by norm_num)
  have hCleA : ‖C‖ ≤ ‖A‖ := by simpa using hx_closed 0 (by norm_num)
  have hDleA : ‖D‖ ≤ ‖A‖ := by
    rcases eq_or_ne D 0 with hD0 | hD0
    · simp [hD0, hAnorm.le]
    · have hI1 : ‖B‖ + ‖D‖ ≤ ‖A‖ + ‖C‖ := by
        rcases eq_or_ne B 0 with hB0 | hB0
        · have h1 := hy_closed 1 (by norm_num)
          simp only [hB0, zero_add, mul_one] at h1
          calc ‖B‖ + ‖D‖ = ‖D‖ := by simp [hB0]
          _ ≤ ‖A + C‖ := by simpa using h1
          _ ≤ ‖A‖ + ‖C‖ := norm_add_le _ _
        · obtain ⟨y1, hy1norm, hDy1⟩ := exists_unit_aligning_vendored hD0 hB0
          have hBD1 : ‖B + D * y1‖ = ‖B‖ + ‖D‖ := by
            rw [hDy1]
            rw [show B + ((‖D‖ / ‖B‖ : ℝ) : ℂ) * B
                = ((1 + ‖D‖ / ‖B‖ : ℝ) : ℂ) * B by push_cast; ring]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity)]
            have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
            field_simp
          have h1 := hy_closed y1 (le_of_eq hy1norm)
          rw [hBD1] at h1
          calc ‖B‖ + ‖D‖ ≤ ‖A + C * y1‖ := h1
          _ ≤ ‖A‖ + ‖C * y1‖ := norm_add_le _ _
          _ = ‖A‖ + ‖C‖ := by rw [norm_mul, hy1norm, mul_one]
      have hI2 : ‖D‖ - ‖B‖ ≤ ‖A‖ - ‖C‖ := by
        rcases eq_or_ne C 0 with hC0 | hC0
        · have h1 := hy_closed 1 (by norm_num)
          simp only [hC0, add_zero, mul_one] at h1
          have h2 : ‖D‖ - ‖B‖ ≤ ‖B + D‖ := by
            have hh := norm_sub_norm_le D (-B)
            simp only [norm_neg, sub_neg_eq_add] at hh
            rwa [add_comm] at hh
          calc ‖D‖ - ‖B‖ ≤ ‖B + D‖ := h2
          _ ≤ ‖A‖ := h1
          _ = ‖A‖ - ‖C‖ := by simp [hC0]
        · obtain ⟨y2', hy2'norm, hCy2'⟩ := exists_unit_aligning_vendored hC0 hA0
          set y2 : ℂ := -y2' with hy2def
          have hy2norm : ‖y2‖ = 1 := by rw [hy2def, norm_neg]; exact hy2'norm
          have hACy2 : ‖A + C * y2‖ = |‖A‖ - ‖C‖| := by
            have hCy2eq : C * y2 = -(((‖C‖ / ‖A‖ : ℝ)) : ℂ) * A := by
              rw [hy2def, mul_neg, hCy2']; ring
            rw [hCy2eq]
            rw [show A + (-(((‖C‖ / ‖A‖ : ℝ)) : ℂ) * A) = ((1 - ‖C‖ / ‖A‖ : ℝ) : ℂ) * A by
                push_cast; ring]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            rw [show (1 : ℝ) - ‖C‖ / ‖A‖ = (‖A‖ - ‖C‖) / ‖A‖ by field_simp]
            rw [abs_div, abs_of_pos hAnorm]
            exact div_mul_cancel₀ _ hAnorm.ne'
          have h1 := hy_closed y2 (le_of_eq hy2norm)
          rw [hACy2] at h1
          have h2 : ‖D‖ - ‖B‖ ≤ ‖B + D * y2‖ := by
            have hh := norm_sub_norm_le (D * y2) (-B)
            simp only [norm_neg, sub_neg_eq_add] at hh
            rw [norm_mul, hy2norm, mul_one] at hh
            rwa [add_comm] at hh
          have h3 : |‖A‖ - ‖C‖| = ‖A‖ - ‖C‖ := abs_of_nonneg (by linarith [hCleA])
          linarith [h1, h2, h3]
      linarith [hI1, hI2]
  refine ⟨hDleA, fun z hz => ?_⟩
  apply ne_zero_of_norm_lt
  calc ‖D * z‖ = ‖D‖ * ‖z‖ := norm_mul _ _
  _ ≤ ‖A‖ * ‖z‖ := mul_le_mul_of_nonneg_right hDleA (norm_nonneg _)
  _ < ‖A‖ * 1 := mul_lt_mul_of_pos_left hz hAnorm
  _ = ‖A‖ := mul_one _

/-! ## Step B (generic part): the multi-affine bi-affine split -/

/-- **The bi-affine split.** For ANY complex-valued weight `w` on
    `Finset (Fin n)` (not depending on `z`), the multi-affine sum
    `Σ_S w(S) · ∏_{k∈S} z(k)` splits, for two fixed distinct indices `i ≠ j`,
    into the bi-affine form `A + z(i)·B + z(j)·C + z(i)·z(j)·D`, where
    `A, B, C, D` are the four filtered sub-sums (over `i∉S∧j∉S`, `i∈S∧j∉S`,
    `i∉S∧j∈S`, `i∈S∧j∈S` respectively, with the `z(i)` and/or `z(j)` factor
    pulled out of the product via `Finset.erase`). This is the generic
    combinatorial engine behind `isingZ`'s bi-affine structure in any two
    spin coordinates: `isingZ`'s weight `exp(-2β·cut(S))` does not depend on
    `z` at all, so `isingZ n J β z` is exactly an instance of this shape —
    but `isingZ` itself lives in `NSpinFull.lean`, imported *after* this
    file, so this lemma is proved here for a fully general weight `w`. -/
theorem biaffine_split_vendored {n : ℕ} (w : Finset (Fin n) → ℂ) (z : Fin n → ℂ)
    (i j : Fin n) (hij : i ≠ j) :
    (Finset.univ : Finset (Finset (Fin n))).sum (fun S => w S * S.prod (fun k => z k)) =
      (Finset.univ.filter (fun S => i ∉ S ∧ j ∉ S)).sum
          (fun S => w S * S.prod (fun k => z k))
      + z i * (Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S)).sum
          (fun S => w S * (S.erase i).prod (fun k => z k))
      + z j * (Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S)).sum
          (fun S => w S * (S.erase j).prod (fun k => z k))
      + z i * z j * (Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S)).sum
          (fun S => w S * ((S.erase i).erase j).prod (fun k => z k)) := by
  classical
  set f : Finset (Fin n) → ℂ := fun S => w S * S.prod (fun k => z k) with hf
  have hsplit1 : (Finset.univ : Finset (Finset (Fin n))).sum f
      = (Finset.univ.filter (fun S => i ∈ S)).sum f
      + (Finset.univ.filter (fun S => i ∉ S)).sum f :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => i ∈ S) f).symm
  have hfeq1 : (Finset.univ.filter (fun S => i ∈ S)).filter (fun S => j ∈ S)
      = Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S) :=
    Finset.ext (fun (S : Finset (Fin n)) => by simp)
  have hfeq2 : (Finset.univ.filter (fun S => i ∈ S)).filter (fun S => j ∉ S)
      = Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S) :=
    Finset.ext (fun (S : Finset (Fin n)) => by simp)
  have hfeq3 : (Finset.univ.filter (fun S => i ∉ S)).filter (fun S => j ∈ S)
      = Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S) :=
    Finset.ext (fun (S : Finset (Fin n)) => by simp)
  have hfeq4 : (Finset.univ.filter (fun S => i ∉ S)).filter (fun S => j ∉ S)
      = Finset.univ.filter (fun S => i ∉ S ∧ j ∉ S) :=
    Finset.ext (fun (S : Finset (Fin n)) => by simp)
  have hsplit_in : (Finset.univ.filter (fun S => i ∈ S)).sum f
      = (Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S)).sum f
      + (Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S)).sum f := by
    rw [← hfeq1, ← hfeq2]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun S => i ∈ S))
      (fun S => j ∈ S) f).symm
  have hsplit_out : (Finset.univ.filter (fun S => i ∉ S)).sum f
      = (Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S)).sum f
      + (Finset.univ.filter (fun S => i ∉ S ∧ j ∉ S)).sum f := by
    rw [← hfeq3, ← hfeq4]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun S => i ∉ S))
      (fun S => j ∈ S) f).symm
  have hpull_i : (Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S)).sum f
      = z i * (Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S)).sum
          (fun S => w S * (S.erase i).prod (fun k => z k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2.1
    simp only [hf]
    rw [← Finset.mul_prod_erase S z hiS]
    ring
  have hpull_j : (Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S)).sum f
      = z j * (Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S)).sum
          (fun S => w S * (S.erase j).prod (fun k => z k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hjS : j ∈ S := (Finset.mem_filter.mp hS).2.2
    simp only [hf]
    rw [← Finset.mul_prod_erase S z hjS]
    ring
  have hpull_ij : (Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S)).sum f
      = z i * z j * (Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S)).sum
          (fun S => w S * ((S.erase i).erase j).prod (fun k => z k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2.1
    have hjS : j ∈ S := (Finset.mem_filter.mp hS).2.2
    have hjS' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hjS⟩
    simp only [hf]
    rw [← Finset.mul_prod_erase S z hiS, ← Finset.mul_prod_erase (S.erase i) z hjS']
    ring
  rw [hsplit1, hsplit_in, hsplit_out, hpull_i, hpull_j, hpull_ij]
  ring

end

end RH.Ruelle.AsanoLemma
