import Mathlib
import Definitions.Def_RH_Triangle_FoldOrbits
import Theorems.Thm_RH_FoldOrbits_rungDefinite_iff
import Theorems.Thm_RH_FoldOrbits_rungDefinite_four
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_mem_Ioc_four_five
import Theorems.Thm_RH_FoldOrbits_StripZero_one_sub
import Theorems.Thm_RH_FoldOrbits_zeta_ne_zero_of_re_nonpos
import Theorems.Thm_RH_FoldOrbits_foldStep_iff_rh

/-!
# FoldStep: the downward step, rung by rung

Tom: "Yes, attack FoldStep".

The sealed `RH.FoldOrbits.FoldStep` asks, at every rung `2 < D ≤ 4` whose rungs above (up to `5`) are definite, for an interval
`(D − ε, D]` of definite rungs; `foldStep_iff_rh` makes it RH. This file takes it apart one rung at a time (`FoldStepAt D`).

* **The step is a widening of a zero-free half-plane.** For `½ ≤ θ`, every rung in `(4θ, 4]` is definite iff `ζ` has no zero on
  `Re s > θ` (`rungs_definite_iff_zeroFree`). So `FoldStepAt D` says: if `ζ` is zero-free on `Re s > D/4`, it is zero-free on a
  strictly larger half-plane `Re s > θ`, `θ < D/4` (`foldStepAt_iff_abscissa`), and `FoldStep` says the zero-free abscissa never
  stops above `½` (`foldStep_iff_abscissa`).
* **The first step down from the photon rung is the quasi-Riemann hypothesis.** `FoldStepAt 4` iff `ζ` is zero-free on some
  `Re s > θ` with `θ < 1` (`foldStepAt_four_iff_quasiRH`). The hypothesis `ζ s ≠ 0` for `7/8 < Re s` used by sealed nodes
  (`hzf`) gives the rungs `(7/2, 4]` and this first step (`rungs_definite_of_sevenEighths`, `foldStepAt_four_of_sevenEighths`).
* **At every finite height the step is free.** Mathlib: a compact set holds finitely many zeros of `ζ`. So up to height `T` only
  finitely many rungs in `(2, 4]` fail (`badRungsUpTo_finite`), each is isolated (`isolated_upTo`), and the step down from a rung `D`
  to an interval `(D − ε, D]` holds up to height `T` exactly when rung `D` itself holds there, whatever the rungs above do
  (`foldStep_upTo_iff`). From the photon rung: for every `T` there is `ε` (`foldStepAt_four_upTo`). `FoldStepAt 4` is the same
  with `ε` chosen before `T` (`foldStepAt_four_iff_uniform`): the open content is the order of the quantifiers.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/fold_step/FoldStep.lean`.
-/

open Complex

namespace RH.FoldStepChase

open RH.FoldOrbits

/-- `ζ` has no zero on the half-plane `Re s > θ`. -/
def ZeroFreeAbove (θ : ℝ) : Prop := ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

/-- The fold step at the one rung `D`: if every rung in `(D, 5]` is definite, some interval `(D − ε, D]` of rungs above `2` is
definite. -/
def FoldStepAt (D : ℝ) : Prop :=
  (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → RungDefinite D') →
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D - ε < D'' → D'' ≤ D → RungDefinite D''

/-- `FoldStep` is `FoldStepAt D` at every rung `2 < D ≤ 4`. -/
theorem foldStep_iff_forall_at : FoldStep ↔ ∀ D : ℝ, 2 < D → D ≤ 4 → FoldStepAt D := Iff.rfl

/-! ## The dictionary: definite rungs and zero-free half-planes -/

/-- If `ζ` is zero-free on `Re s > θ`, `½ ≤ θ`, and `4θ < D ≤ 4`, then `ζ(1 − D/4 + it) ≠ 0`: the mirror factor of rung `D` on its
corner line. -/
theorem zeta_mirror_ne {θ D : ℝ} (hθ : ZeroFreeAbove θ) (h1 : 1 / 2 ≤ θ) (hD : 4 * θ < D) (h4 : D ≤ 4) (t : ℝ) :
    riemannZeta (1 - (D : ℂ) / 4 + t * I) ≠ 0 := by
  set s : ℂ := 1 - (D : ℂ) / 4 + t * I with hs
  have hre : s.re = 1 - D / 4 := by simp [hs]
  rcases (show (0 : ℝ) ≤ s.re by rw [hre]; linarith).lt_or_eq with h0 | h0
  · intro hz
    have hstrip : StripZero s := ⟨hz, h0, by rw [hre]; linarith⟩
    refine hθ (1 - s) ?_ hstrip.one_sub.1
    simp [hs]; linarith
  · refine zeta_ne_zero_of_re_nonpos h0.symm.le ?_
    rintro ⟨n, hn⟩
    have h := congrArg Complex.re hn
    simp at h
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith

/-- **Definite rungs are zero-free half-planes.** For `½ ≤ θ`: every rung `D` in `(4θ, 4]` is definite iff `ζ` has no zero on
`Re s > θ`. Rung `D`'s corner line is `Re s = D/4`, so the rungs `(4θ, 4]` sweep the half-plane down to `θ`. -/
theorem rungs_definite_iff_zeroFree {θ : ℝ} (h1 : 1 / 2 ≤ θ) :
    (∀ D : ℝ, 4 * θ < D → D ≤ 4 → RungDefinite D) ↔ ZeroFreeAbove θ := by
  constructor
  · intro h s hs
    rcases le_or_gt 1 s.re with h1' | h1'
    · exact riemannZeta_ne_zero_of_one_le_re h1'
    · have hz := ((rungDefinite_iff _).1 (h (4 * s.re) (by linarith) (by linarith)) s.im).1
      have e : ((4 * s.re : ℝ) : ℂ) / 4 = s.re := by push_cast; ring
      rwa [e, Complex.re_add_im] at hz
  · intro h D hD h4
    rw [rungDefinite_iff]
    intro t
    refine ⟨h _ ?_, zeta_mirror_ne h h1 hD h4 t⟩
    simp; linarith

/-- The hypothesis of `FoldStepAt D`, `2 < D`: every rung in `(D, 5]` is definite iff `ζ` is zero-free on `Re s > D/4`. -/
theorem above_iff_zeroFree {D : ℝ} (h2 : 2 < D) :
    (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → RungDefinite D') ↔ ZeroFreeAbove (D / 4) := by
  rw [← rungs_definite_iff_zeroFree (by linarith)]
  constructor
  · intro h D' hD' h4'
    exact h D' (by linarith) (by linarith)
  · intro h D' hD' h5
    rcases le_or_gt D' 4 with h4' | h4'
    · exact h D' (by linarith) h4'
    · exact rungDefinite_of_mem_Ioc_four_five h4' h5

/-- **The fold step at rung `D` widens a zero-free half-plane.** For `2 < D ≤ 4`: `FoldStepAt D` iff, whenever `ζ` is zero-free on
`Re s > D/4`, it is zero-free on `Re s > θ` for some `θ < D/4`. -/
theorem foldStepAt_iff_abscissa {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) :
    FoldStepAt D ↔ (ZeroFreeAbove (D / 4) → ∃ θ : ℝ, θ < D / 4 ∧ ZeroFreeAbove θ) := by
  unfold FoldStepAt
  rw [above_iff_zeroFree h2]
  constructor
  · intro hF hZ
    obtain ⟨ε, hε, hstep⟩ := hF hZ
    have hm1 := le_max_left (1 / 2 : ℝ) ((D - ε) / 4)
    have hm2 := le_max_right (1 / 2 : ℝ) ((D - ε) / 4)
    refine ⟨max (1 / 2) ((D - ε) / 4), max_lt (by linarith) (by linarith), ?_⟩
    rw [← rungs_definite_iff_zeroFree hm1]
    intro D'' hD'' h4''
    rcases le_or_gt D'' D with hle | hlt
    · exact hstep D'' (by linarith) (by linarith) hle
    · exact (rungs_definite_iff_zeroFree (by linarith)).2 hZ D'' (by linarith) h4''
  · intro h hZ
    obtain ⟨θ, hθ, hZθ⟩ := h hZ
    have hZθ' : ZeroFreeAbove (max θ (1 / 2)) := fun s hs => hZθ s (lt_of_le_of_lt (le_max_left _ _) hs)
    have hlt : max θ (1 / 2) < D / 4 := max_lt hθ (by linarith)
    refine ⟨D - 4 * max θ (1 / 2), by linarith, fun D'' _ hlo hhi => ?_⟩
    exact (rungs_definite_iff_zeroFree (le_max_right _ _)).2 hZθ' D'' (by linarith) (by linarith)

/-- **`FoldStep` says the zero-free abscissa never stops above `½`**: for every `½ < c ≤ 1`, if `ζ` is zero-free on `Re s > c`, it
is zero-free on some `Re s > θ` with `θ < c`. With the sealed `foldStep_iff_rh`, this is RH. -/
theorem foldStep_iff_abscissa :
    FoldStep ↔ ∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ZeroFreeAbove c → ∃ θ : ℝ, θ < c ∧ ZeroFreeAbove θ := by
  rw [foldStep_iff_forall_at]
  constructor
  · intro h c hc1 hc2
    have := (foldStepAt_iff_abscissa (D := 4 * c) (by linarith) (by linarith)).1 (h (4 * c) (by linarith) (by linarith))
    rwa [show 4 * c / 4 = c by ring] at this
  · intro h D h2 h4
    rw [foldStepAt_iff_abscissa h2 h4]
    exact h (D / 4) (by linarith) (by linarith)

/-- RH iff the zero-free abscissa never stops above `½`. -/
theorem rh_iff_abscissa :
    RiemannHypothesis ↔ ∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ZeroFreeAbove c → ∃ θ : ℝ, θ < c ∧ ZeroFreeAbove θ :=
  foldStep_iff_rh.symm.trans foldStep_iff_abscissa

/-! ## The first step down from the photon rung -/

/-- **The first fold step is the quasi-Riemann hypothesis**: `FoldStepAt 4` iff `ζ` is zero-free on `Re s > θ` for some `θ < 1`.
Rung `4` is the photon rung; its step down is the first step of `FoldStep`. -/
theorem foldStepAt_four_iff_quasiRH : FoldStepAt 4 ↔ ∃ θ : ℝ, θ < 1 ∧ ZeroFreeAbove θ := by
  rw [foldStepAt_iff_abscissa (by norm_num) le_rfl]
  have h1 : ZeroFreeAbove (4 / 4) := fun s hs => riemannZeta_ne_zero_of_one_le_re (by norm_num at hs; linarith)
  constructor
  · intro h
    obtain ⟨θ, hθ, hZ⟩ := h h1
    exact ⟨θ, by norm_num at hθ; linarith, hZ⟩
  · rintro ⟨θ, hθ, hZ⟩ _
    exact ⟨θ, by norm_num; linarith, hZ⟩

/-- If `ζ s ≠ 0` for `7/8 < Re s` (the hypothesis `hzf` of the sealed `sevenEighths` nodes), every rung in `(7/2, 4]` is
definite. -/
theorem rungs_definite_of_sevenEighths (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    ∀ D : ℝ, 7 / 2 < D → D ≤ 4 → RungDefinite D := fun D hD h4 =>
  (rungs_definite_iff_zeroFree (θ := 7 / 8) (by norm_num)).2 hzf D (by linarith) h4

/-- If `ζ s ≠ 0` for `7/8 < Re s`, the first fold step `FoldStepAt 4` holds. -/
theorem foldStepAt_four_of_sevenEighths (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) : FoldStepAt 4 :=
  foldStepAt_four_iff_quasiRH.2 ⟨7 / 8, by norm_num, hzf⟩

/-! ## Bounded height: the step is free -/

/-- Rung `D` is definite up to height `T`: no zero of `M_D` on its corner line `Re w = D/4` with `|Im w| ≤ T`. -/
def RungDefiniteUpTo (D T : ℝ) : Prop := ∀ t : ℝ, |t| ≤ T → rungM D ((D : ℂ) / 4 + t * I) ≠ 0

/-- A rung is definite iff it is definite up to every height. -/
theorem rungDefinite_iff_forall_upTo (D : ℝ) : RungDefinite D ↔ ∀ T : ℝ, RungDefiniteUpTo D T :=
  ⟨fun h _ t _ => h t, fun h t => h |t| t le_rfl⟩

/-- The zeros of `ζ` in the box `0 ≤ Re ≤ 1`, `|Im| ≤ T`. -/
def zeroBox (T : ℝ) : Set ℂ := (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-T) T) ∩ riemannZetaZeros

/-- The box holds finitely many zeros (Mathlib's `IsCompact.inter_riemannZetaZeros_finite`). -/
theorem zeroBox_finite (T : ℝ) : (zeroBox T).Finite :=
  (isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite

/-- The rungs a box zero `ρ` can reach: `4 Re ρ` and `4(1 − Re ρ)`. -/
def badUpTo (T : ℝ) : Set ℝ :=
  (fun ρ : ℂ => 4 * ρ.re) '' zeroBox T ∪ (fun ρ : ℂ => 4 * (1 - ρ.re)) '' zeroBox T

/-- Finitely many rungs are reachable from the box. -/
theorem badUpTo_finite (T : ℝ) : (badUpTo T).Finite :=
  ((zeroBox_finite T).image _).union ((zeroBox_finite T).image _)

/-- A rung `2 < D ≤ 4` that no box zero reaches is definite up to height `T`. -/
theorem rungDefiniteUpTo_of_not_mem {D T : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) (hD : D ∉ badUpTo T) :
    RungDefiniteUpTo D T := by
  intro t ht hz
  obtain ⟨htl, htr⟩ := abs_le.1 ht
  unfold rungM at hz
  rcases mul_eq_zero.1 hz with h | h
  · refine hD (Or.inl ⟨(D : ℂ) / 4 + t * I, ⟨⟨⟨?_, ?_⟩, ?_⟩, h⟩, ?_⟩)
    · simp; linarith
    · simp; linarith
    · simp; constructor <;> linarith
    · simp; ring
  · refine hD (Or.inr ⟨(D : ℂ) / 4 + t * I - (D : ℂ) / 2 + 1, ⟨⟨⟨?_, ?_⟩, ?_⟩, h⟩, ?_⟩)
    · simp; linarith
    · simp; linarith
    · simp; constructor <;> linarith
    · simp; ring

/-- **Up to any height, only finitely many rungs in `(2, 4]` fail.** -/
theorem badRungsUpTo_finite (T : ℝ) : {D : ℝ | 2 < D ∧ D ≤ 4 ∧ ¬ RungDefiniteUpTo D T}.Finite :=
  (badUpTo_finite T).subset fun _ ⟨h2, h4, hn⟩ => by_contra fun h => hn (rungDefiniteUpTo_of_not_mem h2 h4 h)

/-- **Up to any height, every rung is isolated**: for each `D` and `T` there is `ε > 0` with every other rung `D''` in `(2, 4]`
within `ε` of `D` definite up to height `T`. -/
theorem isolated_upTo (D T : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D'' ≤ 4 → |D'' - D| < ε → D'' ≠ D → RungDefiniteUpTo D'' T := by
  have hopen : IsOpen (badUpTo T \ {D})ᶜ := ((badUpTo_finite T).sdiff.isClosed).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen D (fun h => h.2 rfl)
  refine ⟨ε, hε, fun D'' h2 h4 hd hne => rungDefiniteUpTo_of_not_mem h2 h4 fun hmem => ?_⟩
  exact hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hd) ⟨hmem, hne⟩

/-- **The step down is free up to any height**: for `2 < D ≤ 4` and any `T`, some interval `(D − ε, D]` of rungs above `2` is
definite up to height `T` iff rung `D` is. No hypothesis on the rungs above `D` enters. -/
theorem foldStep_upTo_iff {D T : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D - ε < D'' → D'' ≤ D → RungDefiniteUpTo D'' T) ↔
      RungDefiniteUpTo D T := by
  constructor
  · rintro ⟨ε, hε, h⟩
    exact h D h2 (by linarith) le_rfl
  · intro hD
    obtain ⟨ε, hε, hiso⟩ := isolated_upTo D T
    refine ⟨ε, hε, fun D'' h2'' hlo hhi => ?_⟩
    rcases eq_or_ne D'' D with rfl | hne
    · exact hD
    · exact hiso D'' h2'' (hhi.trans h4) (by rw [abs_sub_lt_iff]; constructor <;> linarith) hne

/-- **From the photon rung, the first step holds up to every height**: for every `T` there is `ε > 0` with every rung in
`(4 − ε, 4]` above `2` definite up to height `T`. -/
theorem foldStepAt_four_upTo (T : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → 4 - ε < D'' → D'' ≤ 4 → RungDefiniteUpTo D'' T :=
  (foldStep_upTo_iff (by norm_num) le_rfl).2 ((rungDefinite_iff_forall_upTo 4).1 rungDefinite_four T)

/-- **`FoldStepAt 4` is the same step with `ε` chosen before the height**: `FoldStepAt 4` iff there is one `ε > 0` with every rung
in `(4 − ε, 4]` above `2` definite up to every height `T`. Compare `foldStepAt_four_upTo`, where `ε` depends on `T`. -/
theorem foldStepAt_four_iff_uniform : FoldStepAt 4 ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ, ∀ D'' : ℝ, 2 < D'' → 4 - ε < D'' → D'' ≤ 4 → RungDefiniteUpTo D'' T := by
  have hyp : ∀ D' : ℝ, 4 < D' → D' ≤ 4 + 1 → RungDefinite D' := fun _ h1 h2 => rungDefinite_of_mem_Ioc_four_five h1 h2
  unfold FoldStepAt
  constructor
  · intro h
    obtain ⟨ε, hε, hs⟩ := h hyp
    exact ⟨ε, hε, fun _ D'' a b c t _ => hs D'' a b c t⟩
  · rintro ⟨ε, hε, hs⟩ _
    exact ⟨ε, hε, fun D'' a b c t => hs |t| D'' a b c t le_rfl⟩

end RH.FoldStepChase
