import RHClose.BandEnclRows

/-!
# Brick 4: every pencil entry lies in the certificate's integer window

`BandEnclRows.mrow`: the literal `M`, `R` are `fl(E0·2^100)` and `fl(Er·2^100) + 2` of the entry's upper-triangle
position; `BandPencil.entry_encl` with `Band299Certificate.pencil_symm` and one rounding step give
**`|pencil k l − M_kl/2^100| ≤ R_kl/2^100`** for all `k, l` (`hencl`).
-/

namespace RHClose.BandEncl

open RiemannHypothesis.BandKernel RHClose.IntMatrixCheck RHClose.BandCertData RHClose.BandPencil RHClose.BandPencilCore
open RHClose.Band299Certificate

noncomputable section

theorem round_encl {x : ℝ} {e0 er : ℚ} (h : |x - (e0 : ℝ)| ≤ (er : ℝ)) :
    |x - ((fl (e0 * 2 ^ 100) : ℤ) : ℝ) / 2 ^ 100| ≤ (((fl (er * 2 ^ 100) + 2 : ℤ) : ℤ) : ℝ) / 2 ^ 100 := by
  have hS : (0 : ℝ) < 2 ^ 100 := by positivity
  have a1 := fl_le (e0 * 2 ^ 100)
  have a2 := lt_fl_add_one (e0 * 2 ^ 100)
  have b2 := lt_fl_add_one (er * 2 ^ 100)
  push_cast at a1 a2 b2 ⊢
  have c1 : |(e0 : ℝ) - ((fl (e0 * 2 ^ 100) : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 100 := by
    have h1 : ((fl (e0 * 2 ^ 100) : ℤ) : ℝ) / 2 ^ 100 ≤ (e0 : ℝ) := by rw [div_le_iff₀ hS]; linarith
    have h2 : (e0 : ℝ) ≤ (((fl (e0 * 2 ^ 100) : ℤ) : ℝ) + 1) / 2 ^ 100 := by rw [le_div_iff₀ hS]; linarith
    rw [add_div] at h2
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ 1 / 2 ^ 100 := by positivity
      linarith
    · linarith
  have c2 : (er : ℝ) + 1 / 2 ^ 100 ≤ (((fl (er * 2 ^ 100) : ℤ) : ℝ) + 2) / 2 ^ 100 := by
    rw [le_div_iff₀ hS]; rw [add_mul, div_mul_cancel₀ _ hS.ne']; linarith
  have key : x - ((fl (e0 * 2 ^ 100) : ℤ) : ℝ) / 2 ^ 100 =
      (x - (e0 : ℝ)) + ((e0 : ℝ) - ((fl (e0 * 2 ^ 100) : ℤ) : ℝ) / 2 ^ 100) := by ring
  rw [key]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Every entry of the band pencil lies in the certificate window.** -/
theorem hencl : ∀ k l : Fin 45, |pencil k l - (ent M k l : ℝ) / 2 ^ 100| ≤ (ent R k l : ℝ) / 2 ^ 100 := by
  intro k l
  obtain ⟨hMk, hRk⟩ := RHClose.BandEnclRows.mrow k k.isLt l l.isLt
  rw [hMk, hRk]
  set i := min (k : ℕ) (l : ℕ)
  set d := max (k : ℕ) (l : ℕ) - min (k : ℕ) (l : ℕ)
  have hi : i < 45 := lt_of_le_of_lt (min_le_left _ _) k.isLt
  have hd : d < 45 - i := by
    have := k.isLt; have := l.isLt; simp only [i, d]; omega
  have he := entry_encl i d hi hd
  have hp : pencil k l = pencil ⟨i, by unfold J₀; omega⟩ ⟨i + d, by unfold J₀; omega⟩ := by
    rcases le_total (k : ℕ) (l : ℕ) with h | h
    · have e1 : (⟨i, by unfold J₀; omega⟩ : Fin J₀) = k := Fin.ext (by simp only [i]; omega)
      have e2 : (⟨i + d, by unfold J₀; omega⟩ : Fin J₀) = l := Fin.ext (by simp only [i, d]; omega)
      rw [e1, e2]
    · have e1 : (⟨i, by unfold J₀; omega⟩ : Fin J₀) = l := Fin.ext (by simp only [i]; omega)
      have e2 : (⟨i + d, by unfold J₀; omega⟩ : Fin J₀) = k := Fin.ext (by simp only [i, d]; omega)
      rw [e1, e2, pencil_symm]
  rw [hp]
  exact round_encl he

end
end RHClose.BandEncl

#print axioms RHClose.BandEncl.round_encl
#print axioms RHClose.BandEncl.hencl
