import Vendor.Nov01.ConnectWeil

/-!
# Ghost chase: what `ghost_approx` is, exactly (2026-11-01)

Intake scratch, not built, `sorry` allowed. Imports the sealed `Vendor.Nov01.ConnectWeil` only.

The definitions `Bq`, `Aq`, `NoNegPlane`, `GhostApprox` and the three algebra lemmas `weilForm_eq_Aq_add`, `isWindow_lin2`,
`Aq_lin2` are Door 1's, copied verbatim (Door1.lean is not a module). Everything after `end Algebra` is new.

Main result (`ghost_iff`, no sorry):

    GhostApprox x y  <->  ¬ NoNegPlane x y  ∨  (NegExists x y ∧ PFq x y)

where `NegExists x y` is "some level-`y` window has `Aq x g < 0`" and `PFq x y` is photon-free positivity
`∀ pole-free level-`y` window w, 0 ≤ Aq x w` (at `(x, y) = (n, n+1)` this is `WidenCore n`, `widenCore_iff_pfq`).
So a ghost is never an independent ingredient: next to the index half `NoNegPlane` it is *equivalent* to photon-free
positivity (plus the harmless existence of one negative vector). The only escape is index `≥ 2`.
-/

set_option linter.unusedSectionVars false

open Matrix
open RH.Thesis RH.ConnectWeil

namespace RH.Ghost

/-- Door 1: the Gram entry. -/
noncomputable def Bq (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * archBilin g h - 2 * primeBilin x g h

noncomputable def Aq (x : ℝ) (g : ℝ → ℝ) : ℝ := Bq x g g

def NoNegPlane (x y : ℝ) : Prop :=
  ∀ g h : ℝ → ℝ, IsWindow y g → IsWindow y h →
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ Aq x (fun w => a * g w + b * h w)

def GhostApprox (x y : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ → ℝ, IsWindow y w → poleMoment w = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ e : ℝ → ℝ, IsWindow y e ∧ Aq x e ≤ -δ ∧ |Bq x e w| < ε

/-- A negative vector: some level-`y` window has `Aq x g < 0`. -/
def NegExists (x y : ℝ) : Prop := ∃ g : ℝ → ℝ, IsWindow y g ∧ Aq x g < 0

/-- Photon-free positivity of the pole-free form on level-`y` windows at cut `x`. -/
def PFq (x y : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ Aq x g

section Algebra

theorem weilForm_eq_Aq_add (x : ℝ) (g : ℝ → ℝ) :
    weilForm x g = Aq x g + 2 * poleMoment g ^ 2 := by
  rw [weilForm_eq_weilBilin_vendored]
  unfold weilBilin Aq Bq
  ring

theorem isWindow_lin2 {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (a b : ℝ) :
    IsWindow y (fun w => a * g w + b * h w) := by
  have key : ∀ i : Fin 2, IsWindow y ((![g, h] : Fin 2 → ℝ → ℝ) i) := by
    intro i; fin_cases i <;> simpa
  have := isWindow_combo key ![a, b]
  convert this using 1
  ext w; simp [combo, Fin.sum_univ_two]

theorem Aq_lin2 {y : ℝ} (x : ℝ) {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (a b : ℝ) :
    Aq x (fun w => a * g w + b * h w) =
      a ^ 2 * Aq x g + 2 * a * b * Bq x g h + b ^ 2 * Aq x h := by
  have key : ∀ i : Fin 2, IsWindow y ((![g, h] : Fin 2 → ℝ → ℝ) i) := by
    intro i; fin_cases i <;> simpa
  have hcomb : (fun w => a * g w + b * h w) = combo ![g, h] ![a, b] := by
    ext w; simp [combo, Fin.sum_univ_two]
  have h1 := weilForm_combo_all_vendored key x ![a, b]
  have h2 := poleMoment_combo' key ![a, b]
  have hT := congrFun (congrFun (gram_transpose (x := x) key) 0) 1
  have h3 := weilForm_eq_Aq_add x (combo ![g, h] ![a, b])
  rw [hcomb]
  rw [h1, h2] at h3
  have e01 : gram x ![g, h] 0 1 = Bq x g h := rfl
  have e10 : gram x ![g, h] 1 0 = Bq x h g := rfl
  have e00 : gram x ![g, h] 0 0 = Aq x g := rfl
  have e11 : gram x ![g, h] 1 1 = Aq x h := rfl
  simp only [Matrix.transpose_apply, e01, e10] at hT
  have : Aq x (combo ![g, h] ![a, b]) =
      ![a, b] ⬝ᵥ (gram x ![g, h] *ᵥ ![a, b]) := by linarith
  rw [this]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, e01, e10, e00, e11, ← hT]
  ring

end Algebra

/-! ## New: bilinearity of `Bq` on windows -/

section Bilinear

/-- Three-window expansion of `Aq`. -/
theorem Aq_lin3 {y : ℝ} (x : ℝ) {g h w : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (hw : IsWindow y w)
    (a b c : ℝ) :
    Aq x (fun t => a * g t + b * h t + c * w t) =
      a ^ 2 * Aq x g + b ^ 2 * Aq x h + c ^ 2 * Aq x w
        + 2 * a * b * Bq x g h + 2 * a * c * Bq x g w + 2 * b * c * Bq x h w := by
  have key : ∀ i : Fin 3, IsWindow y ((![g, h, w] : Fin 3 → ℝ → ℝ) i) := by
    intro i; fin_cases i <;> simpa
  have hcomb : (fun t => a * g t + b * h t + c * w t) = combo ![g, h, w] ![a, b, c] := by
    ext t; simp [combo, Fin.sum_univ_three]
  have h1 := weilForm_combo_all_vendored key x ![a, b, c]
  have h2 := poleMoment_combo' key ![a, b, c]
  have h3 := weilForm_eq_Aq_add x (combo ![g, h, w] ![a, b, c])
  rw [hcomb]
  rw [h1, h2] at h3
  have hT := gram_transpose (x := x) key
  have t01 := congrFun (congrFun hT 0) 1
  have t02 := congrFun (congrFun hT 0) 2
  have t12 := congrFun (congrFun hT 1) 2
  have e00 : gram x ![g, h, w] 0 0 = Aq x g := rfl
  have e11 : gram x ![g, h, w] 1 1 = Aq x h := rfl
  have e22 : gram x ![g, h, w] 2 2 = Aq x w := rfl
  have e01 : gram x ![g, h, w] 0 1 = Bq x g h := rfl
  have e02 : gram x ![g, h, w] 0 2 = Bq x g w := rfl
  have e12 : gram x ![g, h, w] 1 2 = Bq x h w := rfl
  have e10 : gram x ![g, h, w] 1 0 = Bq x h g := rfl
  have e20 : gram x ![g, h, w] 2 0 = Bq x w g := rfl
  have e21 : gram x ![g, h, w] 2 1 = Bq x w h := rfl
  simp only [Matrix.transpose_apply, e01, e02, e12, e10, e20, e21] at t01 t02 t12
  have : Aq x (combo ![g, h, w] ![a, b, c]) =
      ![a, b, c] ⬝ᵥ (gram x ![g, h, w] *ᵥ ![a, b, c]) := by linarith
  rw [this]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, e00, e11, e22, e01, e02, e12, e10, e20, e21, t01, t02, t12]
  ring

/-- `Bq` is linear in its first argument on windows. -/
theorem Bq_lin2_left {y : ℝ} (x : ℝ) {g h w : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h)
    (hw : IsWindow y w) (a b : ℝ) :
    Bq x (fun t => a * g t + b * h t) w = a * Bq x g w + b * Bq x h w := by
  have he := isWindow_lin2 hg hh a b
  have hp := Aq_lin2 x he hw 1 1
  have hm := Aq_lin2 x he hw 1 (-1)
  have e1 : (fun t => 1 * (fun t => a * g t + b * h t) t + 1 * w t) =
      fun t => a * g t + b * h t + 1 * w t := by ext t; ring
  have e2 : (fun t => 1 * (fun t => a * g t + b * h t) t + -1 * w t) =
      fun t => a * g t + b * h t + (-1) * w t := by ext t; ring
  rw [e1, Aq_lin3 x hg hh hw] at hp
  rw [e2, Aq_lin3 x hg hh hw] at hm
  linarith

/-- `Bq` is symmetric on windows. -/
theorem Bq_comm {y : ℝ} (x : ℝ) {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) :
    Bq x g h = Bq x h g := by
  have key : ∀ i : Fin 2, IsWindow y ((![g, h] : Fin 2 → ℝ → ℝ) i) := by
    intro i; fin_cases i <;> simpa
  have hT := congrFun (congrFun (gram_transpose (x := x) key) 0) 1
  have e01 : gram x ![g, h] 0 1 = Bq x g h := rfl
  have e10 : gram x ![g, h] 1 0 = Bq x h g := rfl
  simp only [Matrix.transpose_apply, e01, e10] at hT
  exact hT.symm

end Bilinear

/-! ## Reduction: the constant `δ` plays no role -/

section Scaling

/-- Scaling a negative vector with a small ratio `Bq² / (-Aq)` gives the ghost's two requirements (`δ = 1`). -/
theorem ghost_of_ratio {x y : ℝ} {w : ℝ → ℝ} (hw : IsWindow y w) {ε : ℝ} (hε : 0 < ε)
    {e : ℝ → ℝ} (he : IsWindow y e) (hA : Aq x e < 0) (hB : Bq x e w ^ 2 < ε ^ 2 * (-Aq x e)) :
    ∃ e' : ℝ → ℝ, IsWindow y e' ∧ Aq x e' ≤ -1 ∧ |Bq x e' w| < ε := by
  set d := -Aq x e with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  set s := (Real.sqrt d)⁻¹ with hs
  have hsq : s ^ 2 = d⁻¹ := by
    rw [hs, inv_pow, Real.sq_sqrt hdpos.le]
  have hspos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hdpos)
  refine ⟨fun t => s * e t + 0 * e t, isWindow_lin2 he he s 0, ?_, ?_⟩
  · rw [Aq_lin2 x he he s 0]
    have hAe : Aq x e = -d := by rw [hd]; ring
    have : s ^ 2 * Aq x e = -1 := by
      rw [hsq, hAe]; field_simp
    nlinarith [this]
  · rw [Bq_lin2_left x he he hw s 0]
    have hlt : (s * Bq x e w + 0 * Bq x e w) ^ 2 < ε ^ 2 := by
      have : (s * Bq x e w + 0 * Bq x e w) ^ 2 = d⁻¹ * Bq x e w ^ 2 := by
        rw [zero_mul, add_zero, mul_pow, hsq]
      rw [this]
      have : d⁻¹ * Bq x e w ^ 2 < d⁻¹ * (ε ^ 2 * d) := by
        exact mul_lt_mul_of_pos_left hB (inv_pos.mpr hdpos)
      calc d⁻¹ * Bq x e w ^ 2 < d⁻¹ * (ε ^ 2 * d) := this
        _ = ε ^ 2 := by field_simp
    exact abs_lt_of_sq_lt_sq hlt hε.le

end Scaling

/-! ## The three implications -/

section Implications

/-- A negative vector is needed. -/
theorem negExists_of_ghost {x y : ℝ} (hG : GhostApprox x y) : NegExists x y := by
  obtain ⟨δ, hδ, h⟩ := hG
  have h0 : IsWindow y (fun _ : ℝ => (0 : ℝ)) :=
    ⟨contDiff_const, fun _ => rfl, fun _ _ => rfl⟩
  have hm : poleMoment (fun _ : ℝ => (0 : ℝ)) = 0 := by simp [poleMoment]
  obtain ⟨e, he, hAe, _⟩ := h _ h0 hm 1 one_pos
  exact ⟨e, he, by linarith⟩

/-- **Index ≥ 2 gives a ghost** (no pole-free hypothesis, no arithmetic input). A negative-definite plane meets the
hyperplane `Bq · w = 0` in a line. -/
theorem ghost_of_not_noNegPlane {x y : ℝ} (hN : ¬ NoNegPlane x y) : GhostApprox x y := by
  unfold NoNegPlane at hN
  push Not at hN
  obtain ⟨g, h, hg, hh, hneg⟩ := hN
  refine ⟨1, one_pos, fun w hw _ ε hε => ?_⟩
  -- the line in span(g, h) that is Bq-orthogonal to w
  have key : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * Bq x g w + b * Bq x h w = 0 := by
    by_cases h0 : Bq x g w = 0 ∧ Bq x h w = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0.1]⟩
    · refine ⟨Bq x h w, -Bq x g w, ?_, by ring⟩
      by_contra hc
      push Not at hc
      exact h0 ⟨by simpa using hc.2, hc.1⟩
  obtain ⟨a, b, hab, horth⟩ := key
  have he := isWindow_lin2 hg hh a b
  have hA : Aq x (fun t => a * g t + b * h t) < 0 := hneg a b hab
  have hB : Bq x (fun t => a * g t + b * h t) w = 0 := by
    rw [Bq_lin2_left x hg hh hw]; exact horth
  exact ghost_of_ratio hw hε he hA (by rw [hB, zero_pow two_ne_zero]; exact mul_pos (pow_pos hε 2) (neg_pos.mpr hA))

/-- **Photon-free positivity plus one negative vector gives a ghost.** For a pole-free `w`: if `Aq w > 0`, the vector
`e₀ − (Bq e₀ w / Aq w) w` is `Bq`-orthogonal to `w` and still negative; if `Aq w = 0`, the vector `e₀ − (β/ε²) β w`
keeps `Bq · w = β` fixed while `Aq` runs off to `−∞`. -/
theorem ghost_of_pf_neg {x y : ℝ} (hneg : NegExists x y) (hpf : PFq x y) : GhostApprox x y := by
  obtain ⟨e0, he0, hA0⟩ := hneg
  refine ⟨1, one_pos, fun w hw hwM ε hε => ?_⟩
  have hα : 0 ≤ Aq x w := hpf w hw hwM
  set β := Bq x e0 w with hβ
  have hww : Bq x w w = Aq x w := rfl
  rcases hα.lt_or_eq with hαpos | hα0
  · -- α > 0
    set t := -β / Aq x w with ht
    have he := isWindow_lin2 he0 hw 1 t
    have hA : Aq x (fun u => 1 * e0 u + t * w u) = Aq x e0 - β ^ 2 / Aq x w := by
      rw [Aq_lin2 x he0 hw 1 t, ht]; field_simp; ring
    have hB : Bq x (fun u => 1 * e0 u + t * w u) w = 0 := by
      rw [Bq_lin2_left x he0 hw hw 1 t, hww, ht]; field_simp; ring
    have hAneg : Aq x (fun u => 1 * e0 u + t * w u) < 0 := by
      rw [hA]; have : 0 ≤ β ^ 2 / Aq x w := by positivity
      linarith
    exact ghost_of_ratio hw hε he hAneg (by rw [hB, zero_pow two_ne_zero]; exact mul_pos (pow_pos hε 2) (neg_pos.mpr hAneg))
  · -- α = 0
    have hα0' : Aq x w = 0 := hα0.symm
    set t := -β / ε ^ 2 with ht
    have he := isWindow_lin2 he0 hw 1 t
    have hA : Aq x (fun u => 1 * e0 u + t * w u) = Aq x e0 - 2 * β ^ 2 / ε ^ 2 := by
      rw [Aq_lin2 x he0 hw 1 t, hα0', ht]; field_simp; ring
    have hB : Bq x (fun u => 1 * e0 u + t * w u) w = β := by
      rw [Bq_lin2_left x he0 hw hw 1 t, hww, hα0']; ring
    have hAneg : Aq x (fun u => 1 * e0 u + t * w u) < 0 := by
      rw [hA]; have : 0 ≤ 2 * β ^ 2 / ε ^ 2 := by positivity
      linarith
    refine ghost_of_ratio hw hε he hAneg ?_
    rw [hB, hA]
    have hε2 : 0 < ε ^ 2 := by positivity
    have : ε ^ 2 * -(Aq x e0 - 2 * β ^ 2 / ε ^ 2) = -ε ^ 2 * Aq x e0 + 2 * β ^ 2 := by
      field_simp; ring
    rw [this]
    nlinarith [sq_nonneg β, mul_pos hε2 (neg_pos.mpr hA0)]

/-- **Door 1's 2x2 argument, run backwards.** A ghost next to the index half forces photon-free positivity. -/
theorem pf_of_ghost_noNegPlane {x y : ℝ} (hG : GhostApprox x y) (hN : NoNegPlane x y) : PFq x y := by
  intro g hg hM
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ, hgh⟩ := hG
  set d := -Aq x g with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have hεpos : 0 < min 1 (δ * d / 2) := lt_min one_pos (by positivity)
  obtain ⟨e, he, hAe, hBe⟩ := hgh g hg hM _ hεpos
  set B := Bq x e g with hB
  have hB1 : |B| < 1 := lt_of_lt_of_le hBe (min_le_left _ _)
  have hB2 : |B| < δ * d / 2 := lt_of_lt_of_le hBe (min_le_right _ _)
  have hδd : 0 < δ * d := mul_pos hδ hdpos
  have hBsq : B ^ 2 < δ * d := by
    have : B ^ 2 ≤ |B| := by
      rw [← sq_abs]; nlinarith [abs_nonneg B]
    linarith
  obtain ⟨a, b, hab, hnn⟩ := hN e g he hg
  rw [Aq_lin2 _ he hg] at hnn
  have hpos : 0 < δ * a ^ 2 - 2 * a * b * B + d * b ^ 2 := by
    have hδ' : 0 < δ := hδ
    have : δ * (δ * a ^ 2 - 2 * a * b * B + d * b ^ 2) =
        (δ * a - B * b) ^ 2 + (δ * d - B ^ 2) * b ^ 2 := by ring
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by rcases hab with h | h; exact h; exact absurd rfl h
      have : 0 < δ * a ^ 2 := by positivity
      simpa using this
    · have h1 : 0 < (δ * d - B ^ 2) * b ^ 2 := mul_pos (by linarith) (by positivity)
      have h2 : 0 < δ * (δ * a ^ 2 - 2 * a * b * B + d * b ^ 2) := by
        rw [this]; nlinarith [sq_nonneg (δ * a - B * b)]
      exact pos_of_mul_pos_right h2 hδ'.le
  have hAg : Aq x g = -d := by rw [hd]; ring
  rw [hAg] at hnn
  nlinarith [sq_nonneg a, hAe]

/-- `weilForm`-flavoured copy of Door 1's `noNegPlane_of_pf`. -/
theorem noNegPlane_of_pf_weil {x y : ℝ}
    (hc : ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm x g) : NoNegPlane x y := by
  intro g h hg hh
  by_cases h0 : poleMoment g = 0 ∧ poleMoment h = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have hw : IsWindow y (fun w => 1 * g w + 0 * h w) := isWindow_lin2 hg hh 1 0
    have hm : poleMoment (fun w => 1 * g w + 0 * h w) = 0 := by simpa using h0.1
    have := hc _ hw hm
    rw [weilForm_eq_Aq_add, hm] at this
    simpa using this
  · refine ⟨poleMoment h, -poleMoment g, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      exact h0 ⟨by simpa using hcon.2, hcon.1⟩
    · have hw := isWindow_lin2 hg hh (poleMoment h) (-poleMoment g)
      have key : ∀ i : Fin 2, IsWindow y ((![g, h] : Fin 2 → ℝ → ℝ) i) := by
        intro i; fin_cases i <;> simpa
      have hm : poleMoment (fun w => poleMoment h * g w + -poleMoment g * h w) = 0 := by
        have hcomb : (fun w => poleMoment h * g w + -poleMoment g * h w) =
            combo ![g, h] ![poleMoment h, -poleMoment g] := by
          ext w; simp [combo, Fin.sum_univ_two]
        rw [hcomb, poleMoment_combo' key]
        simp [poleVec, dotProduct, Fin.sum_univ_two]
        ring
      have := hc _ hw hm
      rw [weilForm_eq_Aq_add, hm] at this
      simpa using this

theorem pfq_iff_weil (x y : ℝ) :
    PFq x y ↔ ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  constructor
  · intro h g hg hM
    rw [weilForm_eq_Aq_add, hM]; simpa using h g hg hM
  · intro h g hg hM
    have := h g hg hM
    rw [weilForm_eq_Aq_add, hM] at this; simpa using this

theorem noNegPlane_of_pfq {x y : ℝ} (h : PFq x y) : NoNegPlane x y :=
  noNegPlane_of_pf_weil ((pfq_iff_weil x y).1 h)

theorem widenCore_iff_pfq (n : ℕ) : WidenCore n ↔ PFq (n : ℝ) ((n : ℝ) + 1) :=
  (pfq_iff_weil _ _).symm

end Implications

/-! ## The exact characterisation -/

/-- **`GhostApprox` decoded.** A weak ghost exists iff the index is `≥ 2`, or there is a negative vector and the pole-free
form is non-negative. -/
theorem ghost_iff (x y : ℝ) :
    GhostApprox x y ↔ ¬ NoNegPlane x y ∨ (NegExists x y ∧ PFq x y) := by
  constructor
  · intro hG
    by_cases hN : NoNegPlane x y
    · exact Or.inr ⟨negExists_of_ghost hG, pf_of_ghost_noNegPlane hG hN⟩
    · exact Or.inl hN
  · rintro (h | ⟨hn, hp⟩)
    · exact ghost_of_not_noNegPlane h
    · exact ghost_of_pf_neg hn hp

/-- Given the index half, the ghost *is* photon-free positivity (given one negative vector). -/
theorem ghost_iff_of_noNegPlane {x y : ℝ} (hN : NoNegPlane x y) :
    GhostApprox x y ↔ NegExists x y ∧ PFq x y := by
  rw [ghost_iff]
  constructor
  · rintro (h | h)
    · exact absurd hN h
    · exact h
  · exact Or.inr

/-- Given photon-free positivity, the ghost is exactly the existence of a negative vector. -/
theorem ghost_iff_of_pfq {x y : ℝ} (hP : PFq x y) : GhostApprox x y ↔ NegExists x y := by
  rw [ghost_iff]
  constructor
  · rintro (h | h)
    · exact absurd (noNegPlane_of_pfq hP) h
    · exact h.1
  · exact fun h => Or.inr ⟨h, hP⟩

/-- At the Door 1 parameters. -/
theorem ghost_iff_widenCore (n : ℕ) (hN : NoNegPlane (n : ℝ) ((n : ℝ) + 1)) :
    GhostApprox (n : ℝ) ((n : ℝ) + 1) ↔ NegExists (n : ℝ) ((n : ℝ) + 1) ∧ WidenCore n := by
  rw [ghost_iff_of_noNegPlane hN, widenCore_iff_pfq]

/-- **Circularity, in one line.** A proof of `ghost_approx n` is a proof of `WidenCore n ∨ ¬ NoNegPlane n (n+1)`. -/
theorem ghost_imp_widenCore_or_index {n : ℕ} (hG : GhostApprox (n : ℝ) ((n : ℝ) + 1)) :
    WidenCore n ∨ ¬ NoNegPlane (n : ℝ) ((n : ℝ) + 1) := by
  rcases (ghost_iff _ _).1 hG with h | ⟨_, hp⟩
  · exact Or.inr h
  · exact Or.inl ((widenCore_iff_pfq n).2 hp)

/-! ## Idea (1) of the brief: what `W ≥ 0` and `inf W = 0` give -/

section Idea1

/-- The brief's hypothesis pair, with *less*: `W ≥ 0` on the pole-free windows only (not on the span), and one window with
`W(e) < 2 M₀(e)²` (e.g. `M₀(e) = 1`, `W(e) < 2`; `inf_{M₀=1} W = 0` is far more than needed; no Cauchy-Schwarz appears). -/
theorem ghost_of_weil_small {x y : ℝ}
    (hpf : ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm x g)
    (e : ℝ → ℝ) (he : IsWindow y e) (hsmall : weilForm x e < 2 * poleMoment e ^ 2) : GhostApprox x y := by
  refine ghost_of_pf_neg ⟨e, he, ?_⟩ ((pfq_iff_weil x y).2 hpf)
  have := weilForm_eq_Aq_add x e
  linarith

/-- The brief's version: `W ≥ 0` on all level-`y` windows and `W(e) < 2` at a window with `M₀(e) = 1`. -/
theorem ghost_of_weil_nonneg_pole_normalised {x y : ℝ}
    (hW : ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm x g)
    (e : ℝ → ℝ) (he : IsWindow y e) (hM : poleMoment e = 1) (hsmall : weilForm x e < 2) : GhostApprox x y :=
  ghost_of_weil_small (fun g hg _ => hW g hg) e he (by rw [hM]; linarith)

end Idea1

/-! ## Door 1 restated: the two halves are exactly `WidenCore` -/

section Restated

/-- Given one negative vector, `WidenCore n` is *exactly* "index half plus ghost half". Neither half is weaker than
the whole in the direction that matters: `noNegPlane_of_pfq` and `ghost_of_pf_neg` show each follows from `WidenCore`. -/
theorem widenCore_iff_noNegPlane_ghost (n : ℕ) (hneg : NegExists (n : ℝ) ((n : ℝ) + 1)) :
    WidenCore n ↔ NoNegPlane (n : ℝ) ((n : ℝ) + 1) ∧ GhostApprox (n : ℝ) ((n : ℝ) + 1) := by
  rw [widenCore_iff_pfq]
  constructor
  · intro hp
    exact ⟨noNegPlane_of_pfq hp, ghost_of_pf_neg hneg hp⟩
  · rintro ⟨hN, hG⟩
    exact pf_of_ghost_noNegPlane hG hN

/-- The brief's `inf_{M₀ = 1} W = 0`, stated once so it can be named. -/
def InfWZero (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : ℝ → ℝ, IsWindow y e ∧ poleMoment e = 1 ∧ weilForm x e < ε

/-- `inf W = 0` on `{M₀ = 1}` gives a negative vector (`W < ε ≤ 2 = 2 M₀²`), so with `PFq` it gives the ghost. It is not
needed: one window with `W(e) < 2 M₀(e)²` is enough (`ghost_of_weil_small`). -/
theorem negExists_of_infWZero {x y : ℝ} (h : InfWZero x y) : NegExists x y := by
  obtain ⟨e, he, hM, hW⟩ := h 1 one_pos
  refine ⟨e, he, ?_⟩
  have := weilForm_eq_Aq_add x e
  rw [hM] at this
  linarith

end Restated

/-! ## The one non-circular input -/

section NegExists

/-- **(sorry; the only analytic input, and it is not RH-strength).** A negative vector at every Door 1 level.
Numerically `Aq 2 g = -0.1199` for `g(w) = exp(-1/(1-(w/L)²))`, `L = (log 3)/2` (`negcheck.py`; `W(g) = 5.1e-4`).
Sufficient for `g ≥ 0`: `∫₀^∞ ĝ² k < 0`, because the comb term `2 Σ Λ(m) m^{-1/2} A_g(log m)` is `≥ 0`. -/
theorem negExists_level {n : ℕ} (hn : 2 ≤ n) : NegExists (n : ℝ) ((n : ℝ) + 1) := by
  sorry

/-- **`ghost_approx` from photon-free positivity** (unconditional modulo `negExists_level`). This is the direction the
brief hoped to avoid: it uses `WidenCore n`. -/
theorem ghost_approx_of_widenCore {n : ℕ} (hn : 2 ≤ n) (h : WidenCore n) :
    GhostApprox (n : ℝ) ((n : ℝ) + 1) :=
  ghost_of_pf_neg (negExists_level hn) ((widenCore_iff_pfq n).1 h)

end NegExists

end RH.Ghost
