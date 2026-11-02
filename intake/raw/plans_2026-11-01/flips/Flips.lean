import Mathlib
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Theorems.Thm_RH_ConnectWeil_pfSpan_iff_pfMat
import Theorems.Thm_RH_ConnectWeil_pfSpan_iff_index_le_one
import Theorems.Thm_RH_ConnectWeil_gram_succ
import Theorems.Thm_RH_ConnectWeil_widenCore_iff_allSpans_all
import Vendor.Nov01.ConnectWeil

/-!
# Flips (2026-11-01): the Adiprasito–Huh–Katz deformation principle for the photon-free Weil form

Tom: "yes do it" (attack the open core with the AHK flip induction / Brändén–Huh Lorentzian technique).

AHK (Annals 2018) prove the Hodge–Riemann relations for a matroid's Chow ring without a variety. One step: along a path of
ample classes, if hard Lefschetz (non-degeneracy) holds all along and Hodge–Riemann holds at one point, then it holds at
the end, because a non-degenerate symmetric form varying continuously cannot change signature. This file proves that
principle for the photon-free form (`A` restricted to `c^⊥`, `c` moving), transfers it to the sealed Weil Gram matrices
along the dilation path from level 2 to level `n + 1`, and proves the matching limits.

**§ Abstract (Mathlib only; fully proved).**
* `exists_threshold`: definite at the start, not semidefinite at the end ⟹ some `t*` where the form is semidefinite AND
  degenerate on `c^⊥` (definiteness is lost only through a zero eigenvalue). Proof: compress to the whole space,
  `comp A c v = (Pv)·A(Pv) + (c·v)²/(c·c)`, take `m(t) = min` over the unit sphere (`IsCompact.continuous_sInf`), apply
  the intermediate value theorem, and put the minimiser in the radical (`radical_of_psdOn`).
* `pdOn_of_path`: the flip principle. `pdOn_path_iff`: along one path, "definite all along" ⟺ "semidefinite at the start
  and non-degenerate all along".
* `psdOn_of_anisotropic`: non-degenerate on every line of `c^⊥` (no isotropic vector) plus one positive vector ⟹
  semidefinite. So non-degeneracy on EVERY span is just definiteness; the hypothesis has to be about fixed spaces.
* `nondegOn_of_det_ne_zero`: `det A ≠ 0` and `R = c·A⁻¹c ≠ 0` ⟹ non-degenerate on `c^⊥` ("Poincaré duality plus
  `ℓ² ≠ 0` gives hard Lefschetz in degree 1").
* `realRooted_of_no_collision`: the degree-2 shadow of de Bruijn–Newman (a monic quadratic family with no double root
  stays real-rooted).

**§ Windows (sealed imports; fully proved).** `dilate s g = g(·/s)` and `σ t = log t / log 2` move a level-2 window to
level `t`.
* `pdOn_of_dilation`, `pfSpan_of_dilation`, `index_le_one_of_dilation`: for a level-2 family, `DilationContinuous` plus
  `NondegAlong` give photon-free definiteness all along `[2, b]`, and at the end `PFSpan` and index one (the sealed
  `pfSpan_iff_index_le_one`). The base is the sealed `photonFree_le_two`.
* `pfMat_of_nondeg_dilation`: `PFMat n φ` for any family `φ` of level-`(n+1)` windows, from its own path (`undilate`,
  then the sealed `pfMat_succ_iff` / `gram_succ`).
* `widenCore_of_dilation_galerkin`: `WidenCore n` from non-degeneracy along the paths of one canonical Galerkin sequence,
  plus density (the sealed `widenCore_of_galerkin_all`).
* `exists_degenerate_of_not_pfMat`: the first failure is a degeneracy. A null ground state appears in the radical before
  positivity breaks.
* `nondegAlong_of_det`: the hard-Lefschetz candidate, `det A₀(t) ≠ 0` and `R(t) ≠ 0` along the path.

**What remains (stated as hypotheses, not asserted):** `DilationContinuous` (analytic, not RH-strength; not proved here)
and `NondegAlong` (the non-degeneracy). See `FLIPS_NOTES.md`. Taken over all families, the non-degeneracy is equivalent to
RH (`pdOn_path_iff`, `psdOn_of_anisotropic`, plus the classical strict positivity under RH). It is not weaker.
-/

namespace RH.Flips

open Matrix

section Abstract

variable {ι : Type*} [Fintype ι]

/-- `A` is positive semidefinite on `c^⊥` (the shape of the sealed `PFMat`). -/
def PSDOn (A : Matrix ι ι ℝ) (c : ι → ℝ) : Prop := ∀ w, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A *ᵥ w)

/-- `A` is positive definite on `c^⊥`. -/
def PDOn (A : Matrix ι ι ℝ) (c : ι → ℝ) : Prop := ∀ w, c ⬝ᵥ w = 0 → w ≠ 0 → 0 < w ⬝ᵥ (A *ᵥ w)

/-- `A` is non-degenerate on `c^⊥`: the radical of the form restricted to `c^⊥` is zero. -/
def NondegOn (A : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  ∀ w, c ⬝ᵥ w = 0 → (∀ u, c ⬝ᵥ u = 0 → u ⬝ᵥ (A *ᵥ w) = 0) → w = 0

theorem bilin_symm (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (u w : ι → ℝ) :
    w ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ w) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]

theorem quad_expand (A : Matrix ι ι ℝ) (w u : ι → ℝ) (s : ℝ) :
    (w + s • u) ⬝ᵥ (A *ᵥ (w + s • u)) =
      w ⬝ᵥ (A *ᵥ w) + s * (w ⬝ᵥ (A *ᵥ u)) + s * (u ⬝ᵥ (A *ᵥ w)) + s ^ 2 * (u ⬝ᵥ (A *ᵥ u)) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- A positive semidefinite form vanishing on `w` has `w` in its radical. -/
theorem radical_of_psdOn (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (c : ι → ℝ) (hpsd : PSDOn A c)
    (w : ι → ℝ) (hw : c ⬝ᵥ w = 0) (h0 : w ⬝ᵥ (A *ᵥ w) = 0) :
    ∀ u, c ⬝ᵥ u = 0 → u ⬝ᵥ (A *ᵥ w) = 0 := by
  intro u hu
  have key : ∀ s : ℝ, 0 ≤ 2 * s * (u ⬝ᵥ (A *ᵥ w)) + s ^ 2 * (u ⬝ᵥ (A *ᵥ u)) := by
    intro s
    have h := hpsd (w + s • u) (by simp [dotProduct_add, dotProduct_smul, hw, hu])
    rw [quad_expand, bilin_symm A hsym u w, h0] at h
    linarith
  set b := u ⬝ᵥ (A *ᵥ w)
  set a := u ⬝ᵥ (A *ᵥ u)
  have ha : 0 ≤ a := hpsd u hu
  by_contra hb
  have hpos : 0 < a + 1 := by linarith
  have h1 := key (-b / (a + 1))
  have e : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    field_simp; ring
  rw [e] at h1
  have : 0 < b ^ 2 * (a + 2) / (a + 1) ^ 2 := by
    have : 0 < b ^ 2 := by positivity
    positivity
  rw [neg_div] at h1
  linarith

/-- Semidefinite plus non-degenerate is definite. -/
theorem pdOn_of_psdOn_nondegOn (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (c : ι → ℝ) (hpsd : PSDOn A c)
    (hnd : NondegOn A c) : PDOn A c := by
  intro w hw hne
  rcases (hpsd w hw).lt_or_eq with h | h
  · exact h
  · exact absurd (hnd w hw (radical_of_psdOn A hsym c hpsd w hw h.symm)) hne

/-- Definite is non-degenerate. -/
theorem nondegOn_of_pdOn (A : Matrix ι ι ℝ) (c : ι → ℝ) (hpd : PDOn A c) : NondegOn A c := by
  intro w hw hrad
  by_contra hne
  have := hpd w hw hne
  rw [hrad w hw] at this
  exact lt_irrefl _ this

theorem psdOn_of_pdOn (A : Matrix ι ι ℝ) (c : ι → ℝ) (hpd : PDOn A c) : PSDOn A c := by
  intro w hw
  by_cases h : w = 0
  · simp [h]
  · exact (hpd w hw h).le

/-! ### The photon-free compression -/

/-- Orthogonal projection onto `c^⊥`. -/
noncomputable def proj (c v : ι → ℝ) : ι → ℝ := v - ((c ⬝ᵥ v) / (c ⬝ᵥ c)) • c

/-- The compressed form `q(v) = (Pv)·A(Pv) + (c·v)²/(c·c)`: positive definite exactly when `A` is on `c^⊥`. -/
noncomputable def comp (A : Matrix ι ι ℝ) (c v : ι → ℝ) : ℝ :=
  proj c v ⬝ᵥ (A *ᵥ proj c v) + (c ⬝ᵥ v) ^ 2 / (c ⬝ᵥ c)

theorem dot_self_pos {c : ι → ℝ} (hc : c ≠ 0) : 0 < c ⬝ᵥ c := by
  rcases (show 0 ≤ c ⬝ᵥ c from Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.1 h.symm) hc

theorem c_dot_proj {c : ι → ℝ} (hc : c ≠ 0) (v : ι → ℝ) : c ⬝ᵥ proj c v = 0 := by
  have h := (dot_self_pos hc).ne'
  simp only [proj, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem proj_of_perp {c v : ι → ℝ} (h : c ⬝ᵥ v = 0) : proj c v = v := by simp [proj, h]

theorem comp_of_perp (A : Matrix ι ι ℝ) {c v : ι → ℝ} (h : c ⬝ᵥ v = 0) :
    comp A c v = v ⬝ᵥ (A *ᵥ v) := by
  simp [comp, proj_of_perp h, h]

theorem proj_smul (c v : ι → ℝ) (r : ℝ) : proj c (r • v) = r • proj c v := by
  simp only [proj, dotProduct_smul, smul_eq_mul, smul_sub, smul_smul]
  congr 2
  ring

theorem comp_smul (A : Matrix ι ι ℝ) (c v : ι → ℝ) (r : ℝ) : comp A c (r • v) = r ^ 2 * comp A c v := by
  simp only [comp, proj_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem comp_nonneg {A : Matrix ι ι ℝ} {c : ι → ℝ} (hc : c ≠ 0) (hpsd : PSDOn A c) (v : ι → ℝ) :
    0 ≤ comp A c v := by
  have h1 := hpsd (proj c v) (c_dot_proj hc v)
  have h2 : 0 ≤ (c ⬝ᵥ v) ^ 2 / (c ⬝ᵥ c) := div_nonneg (sq_nonneg _) (dot_self_pos hc).le
  unfold comp; linarith

theorem comp_pos {A : Matrix ι ι ℝ} {c : ι → ℝ} (hc : c ≠ 0) (hpd : PDOn A c) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < comp A c v := by
  by_cases h : c ⬝ᵥ v = 0
  · rw [comp_of_perp A h]; exact hpd v h hv
  · have h1 := psdOn_of_pdOn A c hpd (proj c v) (c_dot_proj hc v)
    have h2 : 0 < (c ⬝ᵥ v) ^ 2 / (c ⬝ᵥ c) := div_pos (by positivity) (dot_self_pos hc)
    unfold comp; linarith

theorem comp_eq_zero {A : Matrix ι ι ℝ} {c : ι → ℝ} (hc : c ≠ 0) (hpsd : PSDOn A c) {v : ι → ℝ}
    (h : comp A c v = 0) : c ⬝ᵥ v = 0 ∧ v ⬝ᵥ (A *ᵥ v) = 0 := by
  have h1 := hpsd (proj c v) (c_dot_proj hc v)
  have hcc := dot_self_pos hc
  have h2 : 0 ≤ (c ⬝ᵥ v) ^ 2 / (c ⬝ᵥ c) := div_nonneg (sq_nonneg _) hcc.le
  unfold comp at h
  have h3 : (c ⬝ᵥ v) ^ 2 / (c ⬝ᵥ c) = 0 := by linarith
  rw [div_eq_zero_iff] at h3
  have hcv : c ⬝ᵥ v = 0 := by
    rcases h3 with h3 | h3
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    · exact absurd h3 hcc.ne'
  refine ⟨hcv, ?_⟩
  rw [proj_of_perp hcv, hcv] at h
  simpa using h

/-! ### The flip principle: along a continuous path, definiteness can only be lost through degeneracy -/

theorem sInf_image_eq_of_isMinOn {β : Type*} {f : β → ℝ} {S : Set β} {x : β} (hx : x ∈ S)
    (hmin : IsMinOn f S x) : sInf (f '' S) = f x := by
  apply le_antisymm
  · exact csInf_le ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ ⟨x, hx, rfl⟩
  · exact le_csInf ⟨_, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)

theorem comp_continuous {X : Type*} [TopologicalSpace X] {A : X → Matrix ι ι ℝ} {c : X → ι → ℝ}
    (hA : Continuous A) (hc : Continuous c) (hc0 : ∀ t, c t ≠ 0) :
    Continuous (fun p : X × (ι → ℝ) => comp (A p.1) (c p.1) p.2) := by
  have hc1 : Continuous (fun p : X × (ι → ℝ) => c p.1) := hc.comp continuous_fst
  have hA1 : Continuous (fun p : X × (ι → ℝ) => A p.1) := hA.comp continuous_fst
  have hv : Continuous (fun p : X × (ι → ℝ) => p.2) := continuous_snd
  have hcc : Continuous (fun p : X × (ι → ℝ) => c p.1 ⬝ᵥ c p.1) := hc1.dotProduct hc1
  have hne : ∀ p : X × (ι → ℝ), c p.1 ⬝ᵥ c p.1 ≠ 0 := fun p => (dot_self_pos (hc0 p.1)).ne'
  have hcv : Continuous (fun p : X × (ι → ℝ) => c p.1 ⬝ᵥ p.2) := hc1.dotProduct hv
  have hP : Continuous (fun p : X × (ι → ℝ) => proj (c p.1) p.2) := by
    unfold proj
    exact hv.sub ((hcv.div hcc hne).smul hc1)
  unfold comp
  exact (hP.dotProduct (hA1.matrix_mulVec hP)).add ((hcv.pow 2).div hcc hne)

/-- **The threshold (first failure) for a path.** Along a continuous path of symmetric matrices `A t` and nonzero
photon vectors `c t`, `t ∈ [a, b]`, if `A a` is positive definite on `c a ^⊥` and `A b` is not positive semidefinite on
`c b ^⊥`, then at some `t*` the form is positive semidefinite on `c t* ^⊥` AND degenerate there: definiteness is lost only
through a zero eigenvalue. -/
theorem exists_threshold {a b : ℝ} (hab : a ≤ b) (A : ℝ → Matrix ι ι ℝ) (c : ℝ → ι → ℝ)
    (hA : ContinuousOn A (Set.Icc a b)) (hc : ContinuousOn c (Set.Icc a b))
    (hsym : ∀ t ∈ Set.Icc a b, (A t)ᵀ = A t) (hc0 : ∀ t ∈ Set.Icc a b, c t ≠ 0)
    (h0 : PDOn (A a) (c a)) (hb : ¬ PSDOn (A b) (c b)) :
    ∃ t ∈ Set.Icc a b, PSDOn (A t) (c t) ∧ ¬ NondegOn (A t) (c t) := by
  classical
  -- the bad vector at `b`
  have hb' := hb
  unfold PSDOn at hb'
  push Not at hb'
  obtain ⟨w, hwc, hwneg⟩ := hb'
  have hw0 : w ≠ 0 := by rintro rfl; simp at hwneg
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set S : Set (ι → ℝ) := Metric.sphere 0 1 with hSdef
  have hS : IsCompact S := isCompact_sphere 0 1
  have unit_mem : ∀ v : ι → ℝ, v ≠ 0 → ‖v‖⁻¹ • v ∈ S := by
    intro v hv
    have : 0 < ‖v‖ := norm_pos_iff.2 hv
    simp [hSdef, norm_smul, inv_mul_cancel₀ this.ne']
  have mem_ne : ∀ v ∈ S, v ≠ 0 := by
    intro v hv h; rw [h] at hv; simp [hSdef] at hv
  have hSne : S.Nonempty := ⟨_, unit_mem w hw0⟩
  -- the restricted path on the subtype `[a, b]`
  let I := Set.Icc a b
  let A' : I → Matrix ι ι ℝ := fun t => A t
  let c' : I → ι → ℝ := fun t => c t
  have hA' : Continuous A' := hA.domRestrict
  have hc' : Continuous c' := hc.domRestrict
  have hc0' : ∀ t : I, c' t ≠ 0 := fun t => hc0 t t.2
  let f : I → (ι → ℝ) → ℝ := fun t v => comp (A' t) (c' t) v
  have hf : Continuous ↿f := comp_continuous hA' hc' hc0'
  have hft : ∀ t : I, Continuous (f t) := fun t => hf.comp (Continuous.prodMk_right t)
  let m : I → ℝ := fun t => sInf (f t '' S)
  have hm : Continuous m := hS.continuous_sInf hf
  have hmin : ∀ t : I, ∃ v ∈ S, IsMinOn (f t) S v := fun t =>
    hS.exists_isMinOn hSne (hft t).continuousOn
  have hm_le : ∀ t : I, ∀ v ∈ S, m t ≤ f t v := by
    intro t v hv
    obtain ⟨v₀, hv₀, hmin₀⟩ := hmin t
    rw [show m t = f t v₀ from sInf_image_eq_of_isMinOn hv₀ hmin₀]
    exact hmin₀ hv
  let ta : I := ⟨a, Set.left_mem_Icc.2 hab⟩
  let tb : I := ⟨b, Set.right_mem_Icc.2 hab⟩
  -- `m a > 0`
  have hma : 0 < m ta := by
    obtain ⟨v₀, hv₀, hmin₀⟩ := hmin ta
    rw [show m ta = f ta v₀ from sInf_image_eq_of_isMinOn hv₀ hmin₀]
    exact comp_pos (hc0' ta) h0 (mem_ne v₀ hv₀)
  -- `m b < 0`
  have hmb : m tb < 0 := by
    have h1 := hm_le tb _ (unit_mem w hw0)
    have h2 : f tb (‖w‖⁻¹ • w) = (‖w‖⁻¹) ^ 2 * (w ⬝ᵥ (A b *ᵥ w)) := by
      show comp (A b) (c b) (‖w‖⁻¹ • w) = _
      rw [comp_smul, comp_of_perp _ hwc]
    have h3 : (‖w‖⁻¹) ^ 2 * (w ⬝ᵥ (A b *ᵥ w)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hwneg
    linarith
  -- intermediate value
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨ts, hts⟩ := intermediate_value_univ tb ta hm ⟨hmb.le, hma.le⟩
  obtain ⟨vs, hvs, hmins⟩ := hmin ts
  have hval : f ts vs = 0 := by
    rw [← sInf_image_eq_of_isMinOn hvs hmins]; exact hts
  -- PSD at the threshold
  have hpsd : PSDOn (A ts) (c ts) := by
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    · have h1 := hm_le ts _ (unit_mem u hu0)
      rw [hts] at h1
      have h2 : f ts (‖u‖⁻¹ • u) = (‖u‖⁻¹) ^ 2 * (u ⬝ᵥ (A ts *ᵥ u)) := by
        show comp (A ts) (c ts) (‖u‖⁻¹ • u) = _
        rw [comp_smul, comp_of_perp _ hu]
      rw [h2] at h1
      have hpos : 0 < (‖u‖⁻¹) ^ 2 := by
        have : 0 < ‖u‖ := norm_pos_iff.2 hu0
        positivity
      exact nonneg_of_mul_nonneg_right (by linarith) hpos
  refine ⟨ts, ts.2, hpsd, ?_⟩
  obtain ⟨hcv, hvv⟩ := comp_eq_zero (hc0' ts) hpsd hval
  intro hnd
  exact mem_ne vs hvs (hnd vs hcv (radical_of_psdOn _ (hsym ts ts.2) _ hpsd vs hcv hvv))

/-- **The flip principle (AHK's deformation step, photon-free form).** A continuous path of symmetric matrices with
nonzero photon vectors, positive semidefinite on `c^⊥` at the start and non-degenerate on `c^⊥` all along, is positive
definite on `c^⊥` all along. -/
theorem pdOn_of_path {a b : ℝ} (A : ℝ → Matrix ι ι ℝ) (c : ℝ → ι → ℝ)
    (hA : ContinuousOn A (Set.Icc a b)) (hc : ContinuousOn c (Set.Icc a b))
    (hsym : ∀ t ∈ Set.Icc a b, (A t)ᵀ = A t) (hc0 : ∀ t ∈ Set.Icc a b, c t ≠ 0)
    (h0 : PSDOn (A a) (c a)) (hnd : ∀ t ∈ Set.Icc a b, NondegOn (A t) (c t)) :
    ∀ t ∈ Set.Icc a b, PDOn (A t) (c t) := by
  intro t ht
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.2 (ht.1.trans ht.2)
  have hpda : PDOn (A a) (c a) := pdOn_of_psdOn_nondegOn _ (hsym a ha) _ h0 (hnd a ha)
  have hpsdt : PSDOn (A t) (c t) := by
    by_contra hbad
    obtain ⟨s, hs, -, hdeg⟩ := exists_threshold ht.1 A c (hA.mono hsub) (hc.mono hsub)
      (fun s hs => hsym s (hsub hs)) (fun s hs => hc0 s (hsub hs)) hpda hbad
    exact hdeg (hnd s (hsub hs))
  exact pdOn_of_psdOn_nondegOn _ (hsym t ht) _ hpsdt (hnd t ht)

/-- Along a path, "definite all along" is exactly "semidefinite at the start and non-degenerate all along": the
non-degeneracy hypothesis is no weaker than definiteness ALONG THE SAME PATH. -/
theorem pdOn_path_iff {a b : ℝ} (hab : a ≤ b) (A : ℝ → Matrix ι ι ℝ) (c : ℝ → ι → ℝ)
    (hA : ContinuousOn A (Set.Icc a b)) (hc : ContinuousOn c (Set.Icc a b))
    (hsym : ∀ t ∈ Set.Icc a b, (A t)ᵀ = A t) (hc0 : ∀ t ∈ Set.Icc a b, c t ≠ 0) :
    (∀ t ∈ Set.Icc a b, PDOn (A t) (c t)) ↔
      PSDOn (A a) (c a) ∧ ∀ t ∈ Set.Icc a b, NondegOn (A t) (c t) := by
  constructor
  · intro h
    exact ⟨psdOn_of_pdOn _ _ (h a (Set.left_mem_Icc.2 hab)), fun t ht => nondegOn_of_pdOn _ _ (h t ht)⟩
  · rintro ⟨h0, hnd⟩
    exact pdOn_of_path A c hA hc hsym hc0 h0 hnd

/-! ### Non-degeneracy on every line is definiteness (why the hypothesis must be on ONE space) -/

/-- **Anisotropy forces a sign.** If the form has no nonzero isotropic vector in `c^⊥` and is positive somewhere on
`c^⊥`, it is positive semidefinite on `c^⊥`. Non-degeneracy of every one-dimensional restriction is anisotropy, so
"non-degenerate on every finite span" already IS definiteness: the AHK gain needs non-degeneracy of one fixed space. -/
theorem psdOn_of_anisotropic (A : Matrix ι ι ℝ) (c : ι → ℝ)
    (haniso : ∀ w, c ⬝ᵥ w = 0 → w ≠ 0 → w ⬝ᵥ (A *ᵥ w) ≠ 0)
    (w₀ : ι → ℝ) (hw₀ : c ⬝ᵥ w₀ = 0) (hpos : 0 < w₀ ⬝ᵥ (A *ᵥ w₀)) : PSDOn A c := by
  intro w hw
  by_contra hneg
  push Not at hneg
  set α := w₀ ⬝ᵥ (A *ᵥ w₀)
  set β := w₀ ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ (A *ᵥ w₀)
  set γ := w ⬝ᵥ (A *ᵥ w)
  have hdisc : 0 ≤ discrim γ β α := by
    unfold discrim; nlinarith [sq_nonneg β]
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (K := ℝ) hneg.ne
    ⟨Real.sqrt (discrim γ β α), (Real.mul_self_sqrt hdisc).symm⟩
  have hperp : c ⬝ᵥ (w₀ + x • w) = 0 := by simp [dotProduct_add, dotProduct_smul, hw₀, hw]
  have hval : (w₀ + x • w) ⬝ᵥ (A *ᵥ (w₀ + x • w)) = 0 := by
    rw [quad_expand]; linear_combination hx
  have hne : w₀ + x • w ≠ 0 := by
    intro h0
    have e : w₀ = (-x) • w := by
      rw [neg_smul, eq_neg_iff_add_eq_zero]; exact h0
    have : α = x ^ 2 * γ := by
      simp only [α, γ, e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    nlinarith [sq_nonneg x]
  exact haniso _ hperp hne hval

/-! ### A "hard Lefschetz" sufficient condition: Poincaré duality plus a non-isotropic photon -/

/-- If `A` is invertible and the photon `x₀ = A⁻¹c` is non-isotropic (`R = c·x₀ ≠ 0`), then `A` is non-degenerate on
`c^⊥` (the `A`-orthogonal complement of `x₀`). The analogue of "hard Lefschetz in degree 1 from Poincaré duality plus
`ℓ² ≠ 0`". -/
theorem nondegOn_of_det_ne_zero [DecidableEq ι] (A : Matrix ι ι ℝ) (c x₀ : ι → ℝ) (hdet : A.det ≠ 0)
    (hx : A *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ ≠ 0) : NondegOn A c := by
  intro w hw hrad
  have hc : c ≠ 0 := by rintro rfl; simp at hR
  have hcc := (dot_self_pos hc).ne'
  set y := A *ᵥ w
  set μ := (c ⬝ᵥ y) / (c ⬝ᵥ c)
  set z := y - μ • c
  have hcz : c ⬝ᵥ z = 0 := by
    simp only [z, μ, dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
  have hzy : z ⬝ᵥ y = 0 := hrad z hcz
  have hzz : z ⬝ᵥ z = 0 := by
    have : z ⬝ᵥ z = z ⬝ᵥ y - μ * (z ⬝ᵥ c) := by
      simp only [z, dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [this, hzy, dotProduct_comm, hcz]; ring
  have hz0 : z = 0 := dotProduct_self_eq_zero.1 hzz
  have hy : A *ᵥ w = A *ᵥ (μ • x₀) := by
    rw [mulVec_smul, hx]; exact sub_eq_zero.1 hz0
  have hwx : w = μ • x₀ := by
    have : A *ᵥ (w - μ • x₀) = 0 := by rw [mulVec_sub, hy, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hdet this)
  have hμ : μ = 0 := by
    rw [hwx, dotProduct_smul, smul_eq_mul] at hw
    rcases mul_eq_zero.1 hw with h | h
    · exact h
    · exact absurd h hR
  rw [hwx, hμ, zero_smul]

/-! ### The degree-two shadow of de Bruijn–Newman: real-rootedness is lost only through a collision -/

/-- A continuous real function that never vanishes on `[a, b]` keeps its sign. -/
theorem pos_of_ne_zero_path {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, f t ≠ 0) (ha : 0 < f a) : ∀ t ∈ Set.Icc a b, 0 < f t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub) ⟨hle, ha.le⟩
  exact hne s (hsub hs) hfs

/-- **No collision ⟹ real-rootedness persists (degree 2).** For a continuous family of monic quadratics
`X² + p t X + q t` with no double root on `[a, b]` (`disc ≠ 0`) and real roots at `a`, the roots stay real on `[a, b]`. -/
theorem realRooted_of_no_collision {a b : ℝ} (hab : a ≤ b) {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc a b)) (hq : ContinuousOn q (Set.Icc a b))
    (hcoll : ∀ t ∈ Set.Icc a b, p t ^ 2 - 4 * q t ≠ 0) (ha : 0 ≤ p a ^ 2 - 4 * q a) :
    ∀ t ∈ Set.Icc a b, ∃ r : ℝ, r ^ 2 + p t * r + q t = 0 := by
  have hpos := pos_of_ne_zero_path (f := fun t => p t ^ 2 - 4 * q t)
    ((hp.pow 2).sub (continuousOn_const.mul hq)) hcoll
    (lt_of_le_of_ne ha (hcoll a (Set.left_mem_Icc.2 hab)).symm)
  intro t ht
  have hd := (hpos t ht).le
  obtain ⟨r, hr⟩ := exists_quadratic_eq_zero (K := ℝ) (a := 1) (b := p t) (c := q t) one_ne_zero
    ⟨Real.sqrt (p t ^ 2 - 4 * q t), by
      rw [Real.mul_self_sqrt (by simpa using hd)]; unfold discrim; ring⟩
  exact ⟨r, by linear_combination hr⟩

end Abstract

/-! ## Windows: the dilation path from level 2 to level `n + 1` -/

section Windows

set_option linter.unusedSectionVars false

open RH.Thesis RH.ConnectWeil

variable {ι : Type*} [Fintype ι]

/-- Dilation `g ↦ g(·/s)`. -/
noncomputable def dilate (s : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (w / s)

/-- The dilation factor taking level 2 to level `t`: `log t = σ t · log 2`. -/
noncomputable def σ (t : ℝ) : ℝ := Real.log t / Real.log 2

theorem dilate_one (g : ℝ → ℝ) : dilate 1 g = g := by funext w; simp [dilate]

theorem dilate_dilate_inv {s : ℝ} (hs : s ≠ 0) (g : ℝ → ℝ) : dilate s (dilate s⁻¹ g) = g := by
  funext w; simp [dilate, hs]

theorem σ_two : σ 2 = 1 := div_self (Real.log_pos one_lt_two).ne'

theorem σ_pos {t : ℝ} (ht : 1 < t) : 0 < σ t := div_pos (Real.log_pos ht) (Real.log_pos one_lt_two)

theorem log_eq_σ_mul (t : ℝ) : Real.log t = σ t * Real.log 2 := by
  unfold σ; field_simp [(Real.log_pos one_lt_two).ne']

/-- A dilation of a level-`y` window by `s > 0` is a level-`y'` window when `log y' = s log y`. -/
theorem isWindow_dilate {s y y' : ℝ} (hs : 0 < s) {g : ℝ → ℝ} (hg : IsWindow y g)
    (hy : Real.log y' = s * Real.log y) : IsWindow y' (dilate s g) where
  smooth := hg.smooth.comp (contDiff_id.div_const s)
  even := fun w => by simp only [dilate, neg_div]; exact hg.even _
  support := fun w hw => by
    apply hg.support
    rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]
    rw [hy] at hw; linarith

/-- The dilated family at support `t`. -/
noncomputable def dilFam (ψ : ι → ℝ → ℝ) (t : ℝ) : ι → ℝ → ℝ := fun i => dilate (σ t) (ψ i)

/-- The Gram matrix `A₀(t)` along the dilation path. -/
noncomputable def pathGram (ψ : ι → ℝ → ℝ) (t : ℝ) : Matrix ι ι ℝ := gram t (dilFam ψ t)

/-- The photon (pole) vector `c(t)` along the dilation path. -/
noncomputable def pathPole (ψ : ι → ℝ → ℝ) (t : ℝ) : ι → ℝ := poleVec (dilFam ψ t)

theorem isWindow_dilFam {ψ : ι → ℝ → ℝ} (hψ : ∀ i, IsWindow 2 (ψ i)) {t : ℝ} (ht : 1 < t) (i : ι) :
    IsWindow t (dilFam ψ t i) :=
  isWindow_dilate (σ_pos ht) (hψ i) (log_eq_σ_mul t)

theorem dilFam_two (ψ : ι → ℝ → ℝ) : dilFam ψ 2 = ψ := by
  funext i; simp [dilFam, σ_two, dilate_one]

/-- `PFMat` is `PSDOn` of the Gram matrix on the photon-orthogonal space. -/
theorem pfMat_iff_psdOn (x : ℝ) (φ : ι → ℝ → ℝ) : PFMat x φ ↔ PSDOn (gram x φ) (poleVec φ) := Iff.rfl

/-- The base of the path: every level-2 family is photon-free positive (sealed `photonFree_le_two`). -/
theorem pfMat_two {ψ : ι → ℝ → ℝ} (hψ : ∀ i, IsWindow 2 (ψ i)) : PFMat 2 ψ :=
  (pfSpan_iff_pfMat hψ (archInt_all hψ) 2).1 fun v hv =>
    RH.Stitch.B2.photonFree_le_two 2 one_lt_two le_rfl _ (isWindow_combo hψ v) hv

/-- **Analytic input (not proved here).** The dilated Gram matrix and photon vector are continuous in the support on
`[2, b]`. Expected true: the arch and pole terms by dominated convergence, and the prime sum is continuous across each prime
power `m` because the new term enters at the endpoint `log m` where the cross-autocorrelation vanishes
(`crossAutocorr_endpoint_zero`). It is NOT RH-strength. -/
def DilationContinuous (ψ : ι → ℝ → ℝ) (b : ℝ) : Prop :=
  ContinuousOn (pathGram ψ) (Set.Icc 2 b) ∧ ContinuousOn (pathPole ψ) (Set.Icc 2 b)

/-- **The remaining hypothesis: non-degeneracy along the path.** The photon never vanishes and the photon-free Gram
form has zero radical at every support `t ∈ [2, b]`. -/
def NondegAlong (ψ : ι → ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 2 b, pathPole ψ t ≠ 0 ∧ NondegOn (pathGram ψ t) (pathPole ψ t)

/-- **The windowed flip principle.** For a level-2 family, continuity plus non-degeneracy along the dilation path gives
photon-free positive definiteness at every support `t ∈ [2, b]`, starting from the sealed base case. -/
theorem pdOn_of_dilation {ψ : ι → ℝ → ℝ} (hψ : ∀ i, IsWindow 2 (ψ i)) {b : ℝ}
    (hcont : DilationContinuous ψ b) (hnd : NondegAlong ψ b) :
    ∀ t ∈ Set.Icc 2 b, PDOn (pathGram ψ t) (pathPole ψ t) := by
  refine pdOn_of_path (pathGram ψ) (pathPole ψ) hcont.1 hcont.2 ?_ (fun t ht => (hnd t ht).1) ?_
    (fun t ht => (hnd t ht).2)
  · intro t ht
    exact gram_transpose (isWindow_dilFam hψ (by linarith [ht.1]) ) t
  · rw [show pathGram ψ 2 = gram 2 ψ by simp [pathGram, dilFam_two],
      show pathPole ψ 2 = poleVec ψ by simp [pathPole, dilFam_two]]
    exact pfMat_two hψ

/-- The same, in the sealed vocabulary at the end of the path: `PFSpan`. -/
theorem pfSpan_of_dilation {ψ : ι → ℝ → ℝ} (hψ : ∀ i, IsWindow 2 (ψ i)) {b : ℝ} (hb : 2 ≤ b)
    (hcont : DilationContinuous ψ b) (hnd : NondegAlong ψ b) : PFSpan b (dilFam ψ b) := by
  have hφ := isWindow_dilFam hψ (by linarith : 1 < b)
  rw [pfSpan_iff_pfMat hφ (archInt_all hφ)]
  exact psdOn_of_pdOn _ _ (pdOn_of_dilation hψ hcont hnd b ⟨hb, le_rfl⟩)

/-- **Index one at the end** (the Lorentzian form of the conclusion): with the photon `x₀ = A₀⁻¹c` at `b` and `R < 0`,
every plane contains a nonzero vector of nonnegative `A₀`-square (sealed `pfSpan_iff_index_le_one`). -/
theorem index_le_one_of_dilation {ψ : ι → ℝ → ℝ} (hψ : ∀ i, IsWindow 2 (ψ i)) {b : ℝ} (hb : 2 ≤ b)
    (hcont : DilationContinuous ψ b) (hnd : NondegAlong ψ b) (x₀ : ι → ℝ)
    (hx : gram b (dilFam ψ b) *ᵥ x₀ = poleVec (dilFam ψ b)) (hR : poleVec (dilFam ψ b) ⬝ᵥ x₀ < 0) :
    ∀ u w : ι → ℝ, ∃ a c : ℝ, (a ≠ 0 ∨ c ≠ 0) ∧
      0 ≤ (a • u + c • w) ⬝ᵥ (gram b (dilFam ψ b) *ᵥ (a • u + c • w)) :=
  (pfSpan_iff_index_le_one (isWindow_dilFam hψ (by linarith : 1 < b)) b x₀ hx hR).1
    (pfSpan_of_dilation hψ hb hcont hnd)

/-- The level-2 family whose dilation path ends at a given family `φ` at support `b`. -/
noncomputable def undilate (b : ℝ) (φ : ι → ℝ → ℝ) : ι → ℝ → ℝ := fun i => dilate (σ b)⁻¹ (φ i)

theorem dilFam_undilate {b : ℝ} (hb : 1 < b) (φ : ι → ℝ → ℝ) : dilFam (undilate b φ) b = φ := by
  funext i
  exact dilate_dilate_inv (σ_pos hb).ne' (φ i)

theorem isWindow_undilate {b : ℝ} (hb : 1 < b) {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow b (φ i)) (i : ι) :
    IsWindow 2 (undilate b φ i) := by
  refine isWindow_dilate (inv_pos.2 (σ_pos hb)) (hφ i) ?_
  rw [log_eq_σ_mul b, ← mul_assoc, inv_mul_cancel₀ (σ_pos hb).ne', one_mul]

/-- **widen_core for one family, from non-degeneracy along its dilation path.** For any family `φ` of level-`(n+1)`
windows: if the dilation path from level 2 to `φ` is continuous and non-degenerate, then `A₀` (at level `n`) is
non-negative on `c^⊥` for `φ` (the sealed `gram_succ` moves level `n + 1` to level `n`). -/
theorem pfMat_of_nondeg_dilation {n : ℕ} (hn : 1 ≤ n) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow ((n : ℝ) + 1) (φ i))
    (hcont : DilationContinuous (undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1))
    (hnd : NondegAlong (undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1)) : PFMat (n : ℝ) φ := by
  have hb : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpd := pdOn_of_dilation (isWindow_undilate hb hφ) hcont hnd _ ⟨hb2, le_rfl⟩
  have hpsd := psdOn_of_pdOn _ _ hpd
  simp only [pathGram, pathPole, dilFam_undilate hb] at hpsd
  exact (pfMat_succ_iff hn hφ).1 hpsd

/-- **widen_core from non-degeneracy on one canonical Galerkin sequence.** Fix level-2 windows `ψ k`. If every
truncation `ψ 0, …, ψ (N-1)` has a continuous, non-degenerate dilation path to support `n + 1`, and the dilated windows
are dense in the sense of the sealed Galerkin closure, then `widen_core` holds at `n`. -/
theorem widenCore_of_dilation_galerkin {n : ℕ} (hn : 1 ≤ n) (ψ : ℕ → ℝ → ℝ) (hψ : ∀ k, IsWindow 2 (ψ k))
    (hcont : ∀ N : ℕ, DilationContinuous (fun i : Fin N => ψ i) ((n : ℝ) + 1))
    (hnd : ∀ N : ℕ, NondegAlong (fun i : Fin N => ψ i) ((n : ℝ) + 1))
    (hdense : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => dilate (σ ((n : ℝ) + 1)) (ψ i)) (v k)) = 0) ∧
        Filter.Tendsto
          (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => dilate (σ ((n : ℝ) + 1)) (ψ i)) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    WidenCore n := by
  have hb : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hφ : ∀ k, IsWindow ((n : ℝ) + 1) (dilate (σ ((n : ℝ) + 1)) (ψ k)) := fun k =>
    isWindow_dilate (σ_pos hb) (hψ k) (log_eq_σ_mul _)
  refine widenCore_of_galerkin_all (fun k => dilate (σ ((n : ℝ) + 1)) (ψ k)) hφ (fun N => ?_) hdense
  have hpd := pdOn_of_dilation (fun i : Fin N => hψ i) (hcont N) (hnd N) _ ⟨hb2, le_rfl⟩
  exact (pfMat_succ_iff hn (fun i : Fin N => hφ i)).1 (psdOn_of_pdOn _ _ hpd)

/-- **The first failure is a degeneracy.** If the dilation path to a family `φ` is continuous with nonzero photon, but
photon-free positivity fails for `φ` at level `n`, then somewhere on `[2, n + 1]` the Gram form is positive SEMIdefinite on
`c^⊥` and degenerate: a null ground state in the radical (the matrix form of `paths/FirstFailure.lean`). -/
theorem exists_degenerate_of_not_pfMat {n : ℕ} (hn : 1 ≤ n) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow ((n : ℝ) + 1) (φ i))
    (hcont : DilationContinuous (undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1))
    (hc0 : ∀ t ∈ Set.Icc 2 ((n : ℝ) + 1), pathPole (undilate ((n : ℝ) + 1) φ) t ≠ 0)
    (hfail : ¬ PFMat (n : ℝ) φ) :
    ∃ t ∈ Set.Icc 2 ((n : ℝ) + 1),
      PSDOn (pathGram (undilate ((n : ℝ) + 1) φ) t) (pathPole (undilate ((n : ℝ) + 1) φ) t) ∧
      ¬ NondegOn (pathGram (undilate ((n : ℝ) + 1) φ) t) (pathPole (undilate ((n : ℝ) + 1) φ) t) := by
  have hb : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set ψ := undilate ((n : ℝ) + 1) φ
  have hψ := isWindow_undilate hb hφ
  have hsym : ∀ t ∈ Set.Icc 2 ((n : ℝ) + 1), (pathGram ψ t)ᵀ = pathGram ψ t := fun t ht =>
    gram_transpose (isWindow_dilFam hψ (by linarith [ht.1])) t
  have h2 : PSDOn (pathGram ψ 2) (pathPole ψ 2) := by
    rw [show pathGram ψ 2 = gram 2 ψ by simp [pathGram, dilFam_two],
      show pathPole ψ 2 = poleVec ψ by simp [pathPole, dilFam_two]]
    exact pfMat_two hψ
  have hend : ¬ PSDOn (pathGram ψ ((n : ℝ) + 1)) (pathPole ψ ((n : ℝ) + 1)) := by
    intro h
    simp only [pathGram, pathPole, ψ, dilFam_undilate hb] at h
    exact hfail ((pfMat_succ_iff hn hφ).1 h)
  by_cases hnd2 : NondegOn (pathGram ψ 2) (pathPole ψ 2)
  · exact exists_threshold hb2 _ _ hcont.1 hcont.2 hsym hc0
      (pdOn_of_psdOn_nondegOn _ (hsym 2 ⟨le_rfl, hb2⟩) _ h2 hnd2) hend
  · exact ⟨2, ⟨le_rfl, hb2⟩, h2, hnd2⟩

/-- **The hard-Lefschetz candidate for windows.** Non-degeneracy along the path follows from: the full Gram matrix
`A₀(t)` is invertible (a determinant that never vanishes: Poincaré duality for windows) and the photon `x₀(t) = A₀(t)⁻¹c(t)`
is non-isotropic (`R(t) ≠ 0`; the receipts show `R = −1/2` to 7 digits). -/
theorem nondegAlong_of_det {ψ : ι → ℝ → ℝ} [DecidableEq ι] {b : ℝ}
    (hdet : ∀ t ∈ Set.Icc 2 b, (pathGram ψ t).det ≠ 0)
    (hR : ∀ t ∈ Set.Icc 2 b, ∃ x₀ : ι → ℝ, pathGram ψ t *ᵥ x₀ = pathPole ψ t ∧ pathPole ψ t ⬝ᵥ x₀ ≠ 0) :
    NondegAlong ψ b := by
  intro t ht
  obtain ⟨x₀, hx, hRt⟩ := hR t ht
  refine ⟨?_, nondegOn_of_det_ne_zero _ _ x₀ (hdet t ht) hx hRt⟩
  rintro h; rw [h] at hRt; simp at hRt

end Windows

end RH.Flips
