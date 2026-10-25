import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Rat.Defs
import ClassicalRH.BrandtData

/-!
# `ClipLaw` — the photon fraction is the per-class mass (receipt 128's law)

Receipt 128 (2026-07-02): the D⁻¹-metric photon fraction of a class basis
vector equals **12/((p−1)·wᵢ)** — exactly, at all 25 scanned primes, every
excess class. Receipt 126's "raw pattern" at 167 (2/83, 3/83, 5/83)
explained by one formula: Z_A over the per-class Eichler mass. This module
proves the law's algebraic core and its 167 instance — OUR theorem, not a
package import.

* `photon_fraction_eq_inv_weight_div_mass` — the general lemma: in the
  weighted inner product ⟨u, v⟩ = Σ uⱼvⱼ/wⱼ (w > 0), the squared-norm
  fraction of eᵢ's projection onto the all-ones line is
  (1/wᵢ)/(Σⱼ 1/wⱼ) — pure inner-product algebra; the spectral content
  (all-ones IS the photon eigenvector) is the Ward row-sum identity,
  kernel-checked at 167 in `PhotonLine.ward_row_sums`.
* `clip_fractions_167` — the 167 instance: with the Eichler weights
  (2 at class 0, 3 at class 11, 1 elsewhere; mass = 83/12), the photon
  fractions of e₀ and e₁₁ are 3/83 and 2/83 — receipt 126's exact
  rationals as kernel facts.
Statements fixed by the ledger; fillers may not alter them.
-/

namespace ClassicalRH.Confluence.ClipLaw

/-- The weighted pairing `⟨u, v⟩_w = Σ uⱼ·vⱼ/wⱼ` over `Fin n`, as a plain
sum (the Eichler D⁻¹ metric in coordinates). -/
def wip {n : ℕ} (w u v : Fin n → ℚ) : ℚ := ∑ j, u j * v j / w j

/-- **The clip law, algebraic core**: for positive weights `w`, the
squared-norm fraction of the projection of `eᵢ` onto the all-ones line in
the `⟨·,·⟩_w` pairing is `(1/wᵢ)/(Σⱼ 1/wⱼ)` — the per-class mass ratio.
(Projection coefficient c = ⟨eᵢ, 1⟩/⟨1, 1⟩; fraction =
c²·⟨1,1⟩/⟨eᵢ,eᵢ⟩ = ⟨eᵢ,1⟩²/(⟨1,1⟩·⟨eᵢ,eᵢ⟩).) -/
theorem photon_fraction_eq_inv_weight_div_mass {n : ℕ} (w : Fin n → ℚ)
    (hw : ∀ j, 0 < w j) (i : Fin n) :
    (wip w (fun j => if j = i then 1 else 0) (fun _ => 1)) ^ 2 /
        (wip w (fun _ => 1) (fun _ => 1) *
          wip w (fun j => if j = i then 1 else 0) (fun j => if j = i then 1 else 0)) =
      (1 / w i) / (∑ j, 1 / w j) := by
  have h1 : wip w (fun j => if j = i then 1 else 0) (fun _ => 1) = 1 / w i := by
    unfold wip
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [if_neg hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h2 : wip w (fun j => if j = i then 1 else 0) (fun j => if j = i then 1 else 0) = 1 / w i := by
    unfold wip
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [if_neg hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h3 : wip w (fun _ : Fin n => (1 : ℚ)) (fun _ => 1) = ∑ j, 1 / w j := by
    unfold wip; simp
  have hwi : w i ≠ 0 := (hw i).ne'
  have hsum_pos : (0 : ℚ) < ∑ j, 1 / w j := by
    apply Finset.sum_pos
    · intro j _
      exact div_pos one_pos (hw j)
    · exact ⟨i, Finset.mem_univ i⟩
  rw [h1, h2, h3]
  field_simp

/-- **The 167 instance**: with the Eichler weights of receipt 124/126
(w₀ = 2, w₁₁ = 3, wⱼ = 1 otherwise; mass Σ1/wⱼ = (p−1)/12 = 166/12 =
83/6), the photon fractions are e₀ ↦ 3/83 and e₁₁ ↦ 2/83 — receipt
126's exact rationals, = 12/((p−1)·wᵢ) per the law. (STATEMENT
CORRECTED 2026-07-02: the original wrote the mass as 166/24 — an
operator transcription error caught by the fill agent and reported,
not patched; the identification of the all-ones line as the photon
eigenvector is `PhotonLine.ward_row_sums`: B167 row sums = 3.) -/
theorem clip_fractions_167 :
    ((1 : ℚ) / 2) / ((166 : ℚ) / 12) = 3 / 83 ∧
      ((1 : ℚ) / 3) / ((166 : ℚ) / 12) = 2 / 83 ∧
      (∑ j : Fin 15, 1 / (fun k : Fin 15 =>
        if k = 0 then (2 : ℚ) else if k = 11 then 3 else 1) j) = 83 / 6 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp [Fin.sum_univ_succ]
  norm_num

end ClassicalRH.Confluence.ClipLaw
