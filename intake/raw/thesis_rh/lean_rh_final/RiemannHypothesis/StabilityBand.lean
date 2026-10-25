/-
# StabilityBand — Stability on a band `(1, x₁]` from ONE certified level `x₁ < 3`

2026-09-01 (`proof.md` entries 2026-09-01a–h; write-up
`stability_band_1_to_299.md`; receipts `sage/_out/255–258*`). The analytic
half of the band theorem, pure trio: every step below is in-tree analysis
composed, with the finite certificate carried as ONE named `Prop`
(`HeadCertificate x₁ T`), never as an axiom. The certificate itself is a
rigorous ball-arithmetic computation (`sage/258_ball_certificate.sage`,
arb, 200 bits) at `x₁ ∈ {2.4, 2.9, 2.99}`, `T = 45` — Computation-grade,
outside the kernel; this file says exactly what it buys.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build,
derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL
names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims
require an exhaustive SHOWN search (terms listed).

**The search run (terms shown).** In-house: `Collapse.lean`
(`weilForm_eq_diagonal_plus_pole`, `dirichletKernel`, `collapsedMultiplier`
— the collapse and its bound `|D_x| ≤ Σ Λ(n)n^{−½}` re-proved here as a
named lemma since Collapse keeps it inside a proof), `TheSwing.lean`
(`window_plancherel`, `cosTransform_sq_integrableOn`), `ArchIntegrability.lean`
(`TheProof.arch_integrable`), `ArchKernel.lean` (`archKernel_strictMonoOn`),
`CombFloor.lean` (`primeComb_eq_zero_of_lt_two`), `NarrowWindowGate.lean`
(`autocorr_eq_zero_of_shift_ge`), `TowerLimitClosed.lean` (`isWindow_mono`,
re-proved in three lines to keep the import light), `Payment.lean`
(`integral_Ioi_split`, the split re-done inline for the same reason).
Corpus: `lean_rh_final/SpherePacking/` and Mathlib searched for
`Legendre`, `Clenshaw`, `Gershgorin`, `Bernstein ellipse` — no

**CORRECTION 2026-09-04.** Any claim above that Mathlib lacks Gershgorin's theorem is FALSE:
`Mathlib/LinearAlgebra/Matrix/Gershgorin.lean` exists (`eigenvalue_mem_ball`,
`det_ne_zero_of_sum_row_lt_diag`). The genuine absence is a Schur-complement/Legendre-basis
certificate, not Gershgorin itself. See `RHClose/PROOF-PATH.md`.
formalization of the certificate's numerics exists there (confirmed
absence); the certificate stays a Sage computation, named here.

## What is proved (pure trio)

* `abs_dirichletKernel_le` — `|D_x(τ)| ≤ combMass x := Σ_{n≤x} Λ(n)n^{−½}`.
* `collapsedMultiplier_ge_farFloor` — for `0 ≤ T ≤ τ`,
  `m_x(τ) ≥ farFloor x T := k(T) − 2·combMass x` (monotone kernel).
* `weilForm_ge_headForm` — **the far-band floor**: for every window at
  level `x` and every `T > 0`,
  `W_x(g) ≥ 2M₀² + μ‖g‖² + (1/π)∫₀^T ĝ²(m_x − μ)`, `μ = farFloor x T`.
  Route: the collapse, the split at `T`, `m_x ≥ μ` on `[T,∞)`, Plancherel.
* `weilForm_eq_level` — **one level covers the band**: for
  `1 < x ≤ x₁`, `2 ≤ x₁ < 3`, and `g` a window at level `x`,
  `W_x(g) = W_{x₁}(g)` (`⌊x⌋ = ⌊x₁⌋ = 2` above 2; below 2 both combs vanish,
  the level-`x₁` one because the support diameter is `< log 2`).
* `stability_band_of_certificate` — `HeadCertificate x₁ T` ⟹
  `∀ x ∈ (1, x₁], ∀ g, IsWindow x g → 0 ≤ weilForm x g`.

## What is NOT proved here

`HeadCertificate x₁ T` itself (the 24×24 / 32×32 Legendre block plus the
super-exponential tail, certified in arb) is not kernel-checked. And the
band is a band: `StabilityHypothesis` is the same statement for all
`x > 1`, which by `TheSwing.stability_iff_rh` is RH. Additive; no existing
file touched.
-/
import RiemannHypothesis.Collapse
import RiemannHypothesis.TheSwing
import RiemannHypothesis.NarrowWindowGate

namespace RiemannHypothesis.StabilityBand

open MeasureTheory
open scoped ArithmeticFunction

/-! ## The comb mass, the far floor, the head form -/

/-- `Σ_{2 ≤ n ≤ x} Λ(n) n^{−½}` — indexed exactly as `Collapse.dirichletKernel`. -/
noncomputable def combMass (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) else 0)

/-- `μ_T = k(T) − 2·combMass x`: a lower bound for the collapsed multiplier on `[T, ∞)`. -/
noncomputable def farFloor (x T : ℝ) : ℝ := archKernel T - 2 * combMass x

/-- **The head form** `R(g) = 2M₀² + μ‖g‖² + (1/π)∫₀^T ĝ²(m_x − μ)`. -/
noncomputable def headForm (x T : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + farFloor x T * (∫ w, g w ^ 2)
    + (1 / Real.pi) * (∫ τ in Set.Ioc (0 : ℝ) T,
        cosTransform g τ ^ 2 * (Collapse.collapsedMultiplier x τ - farFloor x T))

/-- **The certificate, as a named Prop**: the head form is nonnegative on every
window at level `x₁`. Discharged outside the kernel by `sage/258_ball_certificate.sage`
at `(x₁, T) ∈ {(2.4, 45), (2.9, 45), (2.99, 45)}`. -/
def HeadCertificate (x₁ T : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x₁ g → 0 ≤ headForm x₁ T g

/-! ## The Dirichlet kernel is bounded by the comb mass -/

theorem abs_dirichletKernel_le (x τ : ℝ) :
    |Collapse.dirichletKernel x τ| ≤ combMass x := by
  unfold Collapse.dirichletKernel combMass
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  by_cases h2 : 2 ≤ n
  · simp only [if_pos h2]
    have hc : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (Real.abs_cos_le_one _)
  · simp [if_neg h2]

/-- On `[T, ∞)` the collapsed multiplier sits above the far floor. -/
theorem collapsedMultiplier_ge_farFloor {x T τ : ℝ} (hT : 0 ≤ T) (hτ : T ≤ τ) :
    farFloor x T ≤ Collapse.collapsedMultiplier x τ := by
  unfold farFloor Collapse.collapsedMultiplier
  have hk : archKernel T ≤ archKernel τ :=
    ArchKernel.archKernel_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hT)
      (Set.mem_Ici.mpr (le_trans hT hτ)) hτ
  have hD := (abs_le.mp (abs_dirichletKernel_le x τ)).2
  linarith

/-- `ĝ²·m_x` is integrable on the half-line (the two standing integrabilities). -/
theorem integrableOn_sq_mul_collapsed {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * Collapse.collapsedMultiplier x τ)
      (Set.Ioi 0) := by
  have hk := TheProof.arch_integrable x hx g hg
  have hg2 := TheSwing.cosTransform_sq_integrableOn x hx g hg
  have hD : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Collapse.dirichletKernel x τ)
      (Set.Ioi 0) := by
    have hmul : IntegrableOn
        (fun τ => Collapse.dirichletKernel x τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := combMass x) hg2 ?_ ?_
      · refine (Continuous.aestronglyMeasurable ?_).restrict
        unfold Collapse.dirichletKernel
        refine continuous_finset_sum _ fun n _ => ?_
        split_ifs
        · exact continuous_const.mul (Real.continuous_cos.comp
            (continuous_id.mul continuous_const))
        · exact continuous_const
      · filter_upwards with τ
        rw [Real.norm_eq_abs]
        exact abs_dirichletKernel_le x τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  refine (hk.sub (hD.const_mul 2)).congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only [Pi.sub_apply, Collapse.collapsedMultiplier]
  ring

/-! ## The far-band floor -/

/-- **`W_x(g) ≥ R(g)`**: the far band `[T, ∞)` pays at least `μ` per unit of its
spectral mass, and that mass is `‖g‖²` minus the head mass (Plancherel). -/
theorem weilForm_ge_headForm {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {T : ℝ} (hT : 0 < T) : headForm x T g ≤ weilForm x g := by
  rw [Collapse.weilForm_eq_diagonal_plus_pole hx hg]
  unfold headForm
  set μ : ℝ := farFloor x T with hμ
  set m : ℝ → ℝ := Collapse.collapsedMultiplier x with hm
  have hInt : IntegrableOn (fun τ => cosTransform g τ ^ 2 * m τ) (Set.Ioi 0) :=
    integrableOn_sq_mul_collapsed hx hg
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    TheSwing.cosTransform_sq_integrableOn x hx g hg
  have hpl : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) = Real.pi * ∫ w, g w ^ 2 :=
    TheSwing.window_plancherel x hx g hg
  -- the two splits at `T`
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * m τ)
      = (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * m τ)
        + ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * m τ := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hInt.mono_set Set.Ioc_subset_Ioi_self)
        (hInt.mono_set (Set.Ioi_subset_Ioi hT.le)),
      Set.Ioc_union_Ioi_eq_Ioi hT.le]
  have hsplit_g : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2)
      = (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2)
        + ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg2.mono_set Set.Ioc_subset_Ioi_self)
        (hg2.mono_set (Set.Ioi_subset_Ioi hT.le)),
      Set.Ioc_union_Ioi_eq_Ioi hT.le]
  -- far band: `m ≥ μ`
  have hfar : μ * (∫ τ in Set.Ioi T, cosTransform g τ ^ 2)
      ≤ ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * m τ := by
    have hmono := setIntegral_mono_on
      ((hg2.mono_set (Set.Ioi_subset_Ioi hT.le)).const_mul μ)
      (hInt.mono_set (Set.Ioi_subset_Ioi hT.le)) measurableSet_Ioi
      (fun τ hτ => by
        have h1 : μ ≤ m τ := by
          rw [hμ, hm]
          exact collapsedMultiplier_ge_farFloor hT.le (le_of_lt hτ)
        have h2 : 0 ≤ cosTransform g τ ^ 2 := sq_nonneg _
        show μ * cosTransform g τ ^ 2 ≤ cosTransform g τ ^ 2 * m τ
        nlinarith)
    rwa [integral_const_mul] at hmono
  -- head: `∫ ĝ²(m − μ) = ∫ ĝ² m − μ ∫ ĝ²`
  have hhead : (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * (m τ - μ))
      = (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * m τ)
        - μ * ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 := by
    have h1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * m τ) (Set.Ioc 0 T) :=
      hInt.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioc 0 T) :=
      hg2.mono_set Set.Ioc_subset_Ioi_self
    have := integral_sub h1 (h2.const_mul μ)
    rw [integral_const_mul] at this
    rw [← this]
    exact setIntegral_congr_fun measurableSet_Ioc (fun τ _ => by ring)
  -- assemble
  set X : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * m τ with hX
  set Y : ℝ := ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * m τ with hY
  set Z : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 with hZ
  set N : ℝ := ∫ w, g w ^ 2 with hN
  have hfar2 : μ * (Real.pi * N - Z) ≤ Y := by
    have hIoi : (∫ τ in Set.Ioi T, cosTransform g τ ^ 2) = Real.pi * N - Z := by
      linarith [hsplit_g, hpl]
    rw [← hIoi]
    exact hfar
  have hπ : (0 : ℝ) < 1 / Real.pi := by positivity
  have hπne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul := mul_le_mul_of_nonneg_left hfar2 hπ.le
  have hid : (1 / Real.pi) * (μ * (Real.pi * N - Z)) = μ * N - (1 / Real.pi) * (μ * Z) := by
    have hp : (1 / Real.pi) * Real.pi = 1 := by field_simp
    linear_combination (μ * N) * hp
  rw [hhead, hsplit]
  have e1 : (1 / Real.pi) * (X - μ * Z) = (1 / Real.pi) * X - (1 / Real.pi) * (μ * Z) := by ring
  have e2 : (1 / Real.pi) * (X + Y) = (1 / Real.pi) * X + (1 / Real.pi) * Y := by ring
  rw [e1, e2]
  linarith [hmul, hid]

/-! ## One level covers the band -/

theorem isWindow_mono' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {g : ℝ → ℝ}
    (hg : IsWindow x g) : IsWindow y g := by
  refine ⟨hg.smooth, hg.even, fun w hw => hg.support w ?_⟩
  have := Real.log_le_log hx hxy
  linarith

theorem floor_eq_two {x : ℝ} (h2 : 2 ≤ x) (h3 : x < 3) : ⌊x⌋₊ = 2 := by
  rw [Nat.floor_eq_iff (by linarith)]
  exact ⟨by exact_mod_cast h2, by push_cast; linarith⟩

/-- Below the first tooth a window is prime-blind at every level `x₁ < 3`. -/
theorem primeComb_level_eq_zero_of_lt_two {x x₁ : ℝ} (hx : 1 < x) (hx2 : x < 2)
    (h2 : 2 ≤ x₁) (h3 : x₁ < 3) {g : ℝ → ℝ} (hg : IsWindow x g) :
    primeComb x₁ g = 0 := by
  unfold primeComb
  rw [floor_eq_two h2 h3]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Icc] at hn
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · simp [ArithmeticFunction.vonMangoldt_apply_one]
  · have h0 : autocorr g (Real.log ((2 : ℕ) : ℝ)) = 0 :=
      NarrowWindowGate.autocorr_eq_zero_of_shift_ge hx hg
        (by push_cast; exact Real.log_le_log (by linarith) hx2.le)
    rw [h0, mul_zero]

/-- **`W_x(g) = W_{x₁}(g)`** for a level-`x` window, `1 < x ≤ x₁`, `2 ≤ x₁ < 3`. -/
theorem weilForm_eq_level {x x₁ : ℝ} (hx : 1 < x) (hxx₁ : x ≤ x₁) (h2 : 2 ≤ x₁) (h3 : x₁ < 3)
    {g : ℝ → ℝ} (hg : IsWindow x g) : weilForm x g = weilForm x₁ g := by
  unfold weilForm
  rcases lt_or_ge x 2 with hlt | hge
  · rw [CombFloor.primeComb_eq_zero_of_lt_two x hlt g,
      primeComb_level_eq_zero_of_lt_two hx hlt h2 h3 hg]
  · have hfl : ⌊x⌋₊ = ⌊x₁⌋₊ := by
      rw [floor_eq_two hge (by linarith), floor_eq_two h2 h3]
    unfold primeComb
    rw [hfl]

/-! ## The band theorem -/

/-- **Stability on `(1, x₁]` from one certified level.** -/
theorem stability_band_of_certificate {x₁ T : ℝ} (h2 : 2 ≤ x₁) (h3 : x₁ < 3) (hT : 0 < T)
    (hcert : HeadCertificate x₁ T) :
    ∀ x : ℝ, 1 < x → x ≤ x₁ → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g := by
  intro x hx hxx₁ g hg
  rw [weilForm_eq_level hx hxx₁ h2 h3 hg]
  have hg₁ : IsWindow x₁ g := isWindow_mono' (by linarith) hxx₁ hg
  exact le_trans (hcert g hg₁) (weilForm_ge_headForm (by linarith) hg₁ hT)

/-- The same, in the shape of `StabilityHypothesis` restricted to the band. -/
theorem stability_band_Ioc_of_certificate {x₁ T : ℝ} (h2 : 2 ≤ x₁) (h3 : x₁ < 3) (hT : 0 < T)
    (hcert : HeadCertificate x₁ T) :
    ∀ x ∈ Set.Ioc (1 : ℝ) x₁, ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g :=
  fun x hx => stability_band_of_certificate h2 h3 hT hcert x hx.1 hx.2

/-! ## The general band: any level `x₁ > 1` (TowerLimitClosed's "the comb does not grow") -/

/-- **Stability on `(1, x₁]` from one certified level, for ANY `x₁ > 1`.** A level-`x`
window's comb is the same at every level `y ≥ x` (`TowerLimitClosed.weilForm_eq_of_le`:
the extra teeth `log n > log x` kill its autocorrelation), so the certificate at `x₁`
covers every level below it — teeth `n = 2, 3, 4, …` included. -/
theorem stability_band_of_certificate' {x₁ T : ℝ} (hx₁ : 1 < x₁) (hT : 0 < T)
    (hcert : HeadCertificate x₁ T) :
    ∀ x : ℝ, 1 < x → x ≤ x₁ → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g := by
  intro x hx hxx₁ g hg
  rw [← TowerLimitClosed.weilForm_eq_of_le hx hxx₁ hg]
  have hg₁ : IsWindow x₁ g := isWindow_mono' (by linarith) hxx₁ hg
  exact le_trans (hcert g hg₁) (weilForm_ge_headForm hx₁ hg₁ hT)

end RiemannHypothesis.StabilityBand
