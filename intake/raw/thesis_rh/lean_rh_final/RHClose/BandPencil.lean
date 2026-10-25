import Mathlib.Analysis.Real.Pi.Bounds
import RHClose.BandPencilCore
import RHClose.BandTotals
import RHClose.BandHData

/-!
# Brick 4d: every entry of the band pencil enclosed by rationals

For `i ≤ l = i + d`: the integral is `Tc/2^100 ± (Tr/2^100 + 3·10⁻¹⁴)` (`BandTotals.quadSum_encl_tot`,
`QuadEntry.quad_entry`); `1/π ∈ [10²⁰/π₊, 10²⁰/π₋]`; `hᵢ ∈ [hLoᵢ − 1, hHiᵢ + 1]/2^200` (`HValue.h_bounds`, `BandHData`);
`(μ − λ)·2a/(4i+1)` between its values at the window ends (`CertifiedMu.mu_bounds`, `NodeData.aw_bounds`).
**`|pencil i l − E0 i d| ≤ Er i d`** (`entry_encl`), with `E0`, `Er` rationals computed from the literals.
-/

namespace RHClose.BandPencil

open RiemannHypothesis RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate RiemannHypothesis.BandKernel
open RHClose.LegendreBlock RHClose.IntegrandBounds RHClose.NodeData RHClose.Band299Certificate RHClose.BandPencilCore
open RHClose.BandTotals RHClose.BandHData
open scoped RealInnerProductSpace Nat

def hm (i : ℕ) : ℚ := ((hLoL.getD i 0 + hHiL.getD i 0 : ℤ) : ℚ) / 2 ^ 201
def hr (i : ℕ) : ℚ := ((hHiL.getD i 0 - hLoL.getD i 0 + 2 : ℤ) : ℚ) / 2 ^ 201
def rlo : ℚ := 10 ^ 20 / 314159265358979323847
def rhi : ℚ := 10 ^ 20 / 314159265358979323846
def rm : ℚ := (rlo + rhi) / 2
def rr : ℚ := (rhi - rlo) / 2
def Im (i d : ℕ) : ℚ := (((totRows.getD i []).getD d (0, 0)).1 : ℚ) / 2 ^ 100
def Ir (i d : ℕ) : ℚ := (((totRows.getD i []).getD d (0, 0)).2 : ℚ) / 2 ^ 100 + 3 / 10 ^ 14
def Dlo (i : ℕ) : ℚ := (988506701981765 / 10 ^ 15 - 2437 / 10 ^ 11) * 2 * (RHClose.HValue.ALO / 10 ^ 24) / (4 * i + 1)
def Dhi (i : ℕ) : ℚ := (988506701982093 / 10 ^ 15 - 2437 / 10 ^ 11) * 2 * (RHClose.HValue.AHI / 10 ^ 24) / (4 * i + 1)

def E0 (i d : ℕ) : ℚ :=
  2 * hm i * hm (i + d) + (if d = 0 then (Dlo i + Dhi i) / 2 else 0) + rm * Im i d

def Er (i d : ℕ) : ℚ :=
  2 * (|hm i| * hr (i + d) + |hm (i + d)| * hr i + hr i * hr (i + d)) + (if d = 0 then (Dhi i - Dlo i) / 2 else 0) +
    (|rm| * Ir i d + |Im i d| * rr + rr * Ir i d)

noncomputable section

theorem h_encl (i : ℕ) (hi : i < 45) : |hfun aw i - (hm i : ℝ)| ≤ (hr i : ℝ) := by
  obtain ⟨a1, a2⟩ := aw_bounds
  have ha : 0 < aw := lt_of_lt_of_le (by unfold RHClose.HValue.ALO; positivity) a1
  have ha' : aw ≤ 11 / 20 := (RHClose.BandHypotheses299.halfWidth_299_lt).le
  have hJ : (aw / 2) ^ 2 ≤ ((2 * ((20 : ℕ) : ℝ) + 1) * (2 * ((20 : ℕ) : ℝ) + 2)) / 2 := by
    have h0 : 0 ≤ aw / 2 := by positivity
    have h1 : aw / 2 ≤ 1 := by linarith
    have h2 : (aw / 2) ^ 2 ≤ 1 := by nlinarith
    calc (aw / 2) ^ 2 ≤ 1 := h2
      _ ≤ _ := by norm_num
  obtain ⟨b1, b2⟩ := RHClose.HValue.h_bounds 192 i 20 a1 a2 hJ
  have htr : Real.sqrt (2 * aw / (4 * (i : ℝ) + 1)) * tailCosh aw 20 ≤ 1 / 2 ^ 200 := hLo_tr i hi
  rw [hLo_eq i hi] at b1
  rw [hHi_eq i hi] at b2
  unfold hfun hm hr
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem rho_encl : |1 / Real.pi - (rm : ℝ)| ≤ (rr : ℝ) := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hp : 0 < Real.pi := Real.pi_pos
  have h1 : ((rlo : ℚ) : ℝ) ≤ 1 / Real.pi := by
    unfold rlo; push_cast
    rw [div_le_div_iff₀ (by norm_num) hp]; norm_num at p2 ⊢; linarith
  have h2 : 1 / Real.pi ≤ ((rhi : ℚ) : ℝ) := by
    unfold rhi; push_cast
    rw [div_le_div_iff₀ hp (by norm_num)]; norm_num at p1 ⊢; linarith
  have := abs_sub_mid_le h1 h2
  unfold rm rr; push_cast; exact this

theorem diag_encl (i : ℕ) :
    |(StabilityBand.farFloor (299 / 100) 45 - lam) * (2 * aw / (4 * (i : ℝ) + 1)) - (((Dlo i + Dhi i) / 2 : ℚ) : ℝ)| ≤
      (((Dhi i - Dlo i) / 2 : ℚ) : ℝ) := by
  obtain ⟨m1, m2⟩ := RHClose.CertifiedMu.mu_bounds
  obtain ⟨a1, a2⟩ := aw_bounds
  have hi : (0 : ℝ) < 4 * (i : ℝ) + 1 := by positivity
  have hl : lam = 2437 / 10 ^ 11 := rfl
  have hμ0 : (0 : ℝ) ≤ 988506701981765 / 10 ^ 15 - 2437 / 10 ^ 11 := by norm_num
  have ha0 : (0 : ℝ) ≤ (RHClose.HValue.ALO : ℝ) / 10 ^ 24 := by unfold RHClose.HValue.ALO; positivity
  have w1 : 2 * ((RHClose.HValue.ALO : ℝ) / 10 ^ 24) / (4 * (i : ℝ) + 1) ≤ 2 * aw / (4 * (i : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) hi.le
  have w2 : 2 * aw / (4 * (i : ℝ) + 1) ≤ 2 * ((RHClose.HValue.AHI : ℝ) / 10 ^ 24) / (4 * (i : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) hi.le
  have hw0 : 0 ≤ 2 * ((RHClose.HValue.ALO : ℝ) / 10 ^ 24) / (4 * (i : ℝ) + 1) := by positivity
  have lo : ((Dlo i : ℚ) : ℝ) ≤ (StabilityBand.farFloor (299 / 100) 45 - lam) * (2 * aw / (4 * (i : ℝ) + 1)) := by
    have e : ((Dlo i : ℚ) : ℝ) = (988506701981765 / 10 ^ 15 - 2437 / 10 ^ 11) *
        (2 * ((RHClose.HValue.ALO : ℝ) / 10 ^ 24) / (4 * (i : ℝ) + 1)) := by unfold Dlo; push_cast; ring
    rw [e, hl]
    exact mul_le_mul (by linarith) w1 hw0 (by linarith)
  have hi2 : ((Dhi i : ℚ) : ℝ) ≥ (StabilityBand.farFloor (299 / 100) 45 - lam) * (2 * aw / (4 * (i : ℝ) + 1)) := by
    have e : ((Dhi i : ℚ) : ℝ) = (988506701982093 / 10 ^ 15 - 2437 / 10 ^ 11) *
        (2 * ((RHClose.HValue.AHI : ℝ) / 10 ^ 24) / (4 * (i : ℝ) + 1)) := by unfold Dhi; push_cast; ring
    rw [e, hl]
    exact mul_le_mul (by linarith) w2 (hw0.trans w1) (by norm_num)
  have := abs_sub_mid_le lo hi2
  push_cast; exact this

/-- **Every entry of the band pencil (upper triangle), enclosed by rationals.** -/
theorem entry_encl (i d : ℕ) (hi : i < 45) (hd : d < 45 - i) :
    |pencil ⟨i, by unfold J₀; omega⟩ ⟨i + d, by unfold J₀; omega⟩ - (E0 i d : ℝ)| ≤ (Er i d : ℝ) := by
  have ha : 0 < aw := lt_of_lt_of_le (by unfold RHClose.HValue.ALO; positivity) aw_bounds.1
  have ha' : aw ≤ 11 / 20 := (RHClose.BandHypotheses299.halfWidth_299_lt).le
  have hI1 := RHClose.QuadEntry.quad_entry ha ha' i (i + d)
  have hI2 := quadSum_encl_tot i d hi hd
  have hI : |(∫ τ in (0 : ℝ)..45, (gfun aw i * gfun aw (i + d) * RHClose.MNode.mmu) τ) - (Im i d : ℝ)| ≤
      (Ir i d : ℝ) := by
    unfold Im Ir
    push_cast
    rw [abs_le] at hI1 hI2 ⊢
    obtain ⟨u1, u2⟩ := hI1
    obtain ⟨v1, v2⟩ := hI2
    constructor <;> linarith
  have hρI := abs_mul_sub_le rho_encl hI
  have hhh := abs_mul_sub_le (h_encl i hi) (h_encl (i + d) (by omega))
  rw [abs_le] at hρI hhh
  obtain ⟨r1, r2⟩ := hρI
  obtain ⟨s1, s2⟩ := hhh
  rw [pencil_eq]
  unfold E0 Er
  by_cases h0 : d = 0
  · have hc : (⟨i, by unfold J₀; omega⟩ : Fin J₀) = ⟨i + d, by unfold J₀; omega⟩ := Fin.ext (by simp only; omega)
    have hdg := diag_encl i
    push_cast at hdg
    rw [abs_le] at hdg
    obtain ⟨t1, t2⟩ := hdg
    rw [if_pos hc, if_pos h0, if_pos h0]
    simp only [Fin.val_mk]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · have hc : ¬ ((⟨i, by unfold J₀; omega⟩ : Fin J₀) = ⟨i + d, by unfold J₀; omega⟩) := fun e => by
      have := Fin.mk.inj_iff.mp e
      omega
    rw [if_neg hc, if_neg h0, if_neg h0]
    simp only [Fin.val_mk]
    push_cast
    rw [abs_le]
    constructor <;> linarith

end
end RHClose.BandPencil

#print axioms RHClose.BandPencil.h_encl
#print axioms RHClose.BandPencil.entry_encl
