/-
# FiniteCertificate — `HeadCertificate x T` from ONE finite block: projection onto the even
# polynomials of degree `< 2J`, Taylor tails on the orthogonal complement, the Schur step

2026-09-02 (`proof.md` 2026-09-01t, brick (C) of the band reduction). With brick (B) the head
form is the quadratic form `Q` on `L²(I)`; this file splits a window `G = P + R` along
`K_J = span{w^{2k} : k < J}` (`P = K.starProjection G`, `R ∈ K_Jᗮ`) and proves

    Q(G) = Q(P) + 2B(P, R) + Q(R) ≥ λ‖P‖² − 2C‖P‖‖R‖ + (μ − δ)‖R‖² ≥ 0

from (i) the finite block `∀ p ∈ K_J, λ‖p‖² ≤ Q(p)` and (ii) three explicit numbers: the
tail constants `εc = √(2a)·2(Ta)^{2J}/(2J)!`, `εh = √(2a)·2(a/2)^{2J}/(2J)!` (TaylorTails —
the Taylor polynomials of `cos(τ·)` and `cosh(·/2)` lie in `K_J`, so `⟪R, cos τ·⟫ =
⟪R, cos τ· − cosPartial⟫` and likewise for `cosh`), the bound `|m_x − μ| ≤ M̄ :=
max(k(T) − k(0), 4·combMass x)` on `(0, T]` (monotone archimedean kernel, `|D_x| ≤ combMass`),
and the Schur inequality `C² ≤ λ(μ − δ)` with `C = 2·√(2a)cosh(a/2)·εh + T√(2a)·εc·M̄/π`,
`δ = T·εc²·M̄/π`. The theorem `headCertificate_of_finite` reduces the ∀-window statement
`HeadCertificate x T` to the finite-dimensional statement (i) plus (ii); (i) is what the arb
ball certificate (`sage/258`, `259`) computes, in the Legendre basis of the same space.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build,
derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL
names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims
require an exhaustive SHOWN search (terms listed).

**The search run (terms shown).** Mathlib (used): `Submodule.starProjection`,
`Submodule.starProjection_apply_mem`, `Submodule.sub_starProjection_mem_orthogonal`,
`Submodule.inner_right_of_mem_orthogonal`, `Submodule.HasOrthogonalProjection.ofCompleteSpace`,
`FiniteDimensional.span_of_finite`, `FiniteDimensional.complete`, `MemLp.toLp_sub`,
`MemLp.toLp_eq_toLp_iff`, `Lp.coeFn_add/smul/zero`, `Filter.eventually_all_finset`,
`abs_real_inner_le_norm`, `Real.le_sqrt_of_sq_le`, `Real.sq_sqrt`,
`Real.volume_real_Ioc_of_le`. Corpus (terms `Schur`, `starProjection`,
`orthogonalProjection`, `Gershgorin`, `Legendre`, `Taylor`): `SpherePacking/.../

**CORRECTION 2026-09-04.** Any claim above that Mathlib lacks Gershgorin's theorem is FALSE:
`Mathlib/LinearAlgebra/Matrix/Gershgorin.lean` exists. See `RHClose/PROOF-PATH.md`.
HarmonicProjection24Proj.lean`, `ZonalKernelPSD.lean` (harmonic projections on `S²³`);
no Schur-complement / tail-plus-block certificate anywhere in `SpherePacking/`,
`ClassicalRH/`, `PrimeNumberTheoremAnd/`, `RiemannHypothesis/` — confirmed absence.
In-house inputs: `WindowL2.lean` (everything), `TaylorTails.lean` (the two tails),
`StabilityBand.lean` (`HeadCertificate`, `farFloor`, `combMass`, `abs_dirichletKernel_le`),
`ArchKernel.lean` (`archKernel_strictMonoOn`).

## What is proved (pure trio)

* `polySpace a J` finite-dimensional, complete, with orthogonal projection.
* `taylorCosLp_mem`, `taylorCoshLp_mem` — the Taylor polynomials lie in `K_J`.
* `abs_inner_cosLp_le_of_mem_orthogonal`, `abs_inner_coshLp_le_of_mem_orthogonal` — on `K_Jᗮ`,
  `|⟪v, cos τ·⟫| ≤ ‖v‖·εc` (`0 ≤ τ ≤ T`), `|⟪v, cosh(·/2)⟫| ≤ ‖v‖·εh`.
* `abs_collapsed_sub_farFloor_le` — `|m_x(τ) − μ| ≤ M̄` on `(0, T]`.
* `crossForm_ge`, `quadForm_ge_of_mem_orthogonal` — the cross and tail bounds.
* `schur_nonneg` — the 2×2 Schur step.
* **`headCertificate_of_finite`** — the reduction; `stability_band_of_finite` composes it
  with `StabilityBand.stability_band_of_certificate'`.
-/
import RiemannHypothesis.WindowL2
import RiemannHypothesis.TaylorTails
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace RiemannHypothesis.FiniteCertificate

open MeasureTheory Finset
open scoped RealInnerProductSpace Nat
open RiemannHypothesis.WindowL2 RiemannHypothesis.TaylorTails

/-! ## Two elementary helpers -/

theorem le_of_sq_le_sq_of_nonneg {u c : ℝ} (hc : 0 ≤ c) (h : u ^ 2 ≤ c ^ 2) :
    u ≤ c := by
  by_contra hlt
  push_neg at hlt
  nlinarith

/-- **The Schur step**: `A ≥ 0`, `D ≥ 0`, `B² ≤ AD` ⟹ `A s² − 2B s t + D t² ≥ 0` (all real `s, t`). -/
theorem schur_nonneg {A B D s t : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hAD : B ^ 2 ≤ A * D) :
    0 ≤ A * s ^ 2 - 2 * (B * (s * t)) + D * t ^ 2 := by
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB2 : B ^ 2 ≤ 0 := by rw [← hA0, zero_mul] at hAD; exact hAD
    have hB : B = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm hB2 (sq_nonneg B))
    rw [← hA0, hB]
    nlinarith [sq_nonneg t]
  · have key : 0 ≤ A * (A * s ^ 2 - 2 * (B * (s * t)) + D * t ^ 2) := by
      nlinarith [sq_nonneg (A * s - B * t), mul_nonneg (sub_nonneg.mpr hAD) (sq_nonneg t)]
    exact (mul_nonneg_iff_of_pos_left hApos).mp key

theorem integral_Ioc_const {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    ∫ _ in Set.Ioc (0 : ℝ) T, c = T * c := by
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, smul_eq_mul, sub_zero]

/-! ## Membership in `L²(I)` from continuity alone -/

theorem memLp_of_continuous' {a : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (boxMeasure a) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := box a) hf.continuousOn
  exact memLp_of_continuous hf (C := C) fun w hw => by
    rw [← Real.norm_eq_abs]; exact hC w hw

/-! ## The even polynomials of degree `< 2J` as a subspace of `L²(I)` -/

/-- `w^{2k}` as an element of `L²(I)`. -/
noncomputable def monoLp (a : ℝ) (k : ℕ) : L2Box a :=
  (memLp_of_continuous' (continuous_pow (2 * k))).toLp (fun w => w ^ (2 * k))

/-- `K_J = span{w^{2k} : k < J}` — the even polynomials of degree `< 2J` on `I`. -/
noncomputable def polySpace (a : ℝ) (J : ℕ) : Submodule ℝ (L2Box a) :=
  Submodule.span ℝ (Set.range fun k : Fin J => monoLp a k)

instance polySpace_finiteDimensional (a : ℝ) (J : ℕ) :
    FiniteDimensional ℝ (polySpace a J) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance polySpace_completeSpace (a : ℝ) (J : ℕ) : CompleteSpace (polySpace a J) :=
  FiniteDimensional.complete ℝ _

theorem coeFn_finset_sum {a : ℝ} {ι : Type*} (s : Finset ι) (f : ι → L2Box a) :
    ⇑(∑ i ∈ s, f i) =ᵐ[boxMeasure a] fun w => ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (boxMeasure a)] with w hw
    simpa using hw
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with w h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert hi]

theorem memLp_evenPoly (a : ℝ) (J : ℕ) (c : ℕ → ℝ) :
    MemLp (fun w => ∑ k ∈ range J, c k * w ^ (2 * k)) 2 (boxMeasure a) :=
  memLp_of_continuous'
    (continuous_finset_sum _ fun _ _ => continuous_const.mul (continuous_pow _))

/-- `Σ_{k<J} c_k w^{2k}`, as an element of `L²(I)`, is `Σ c_k • monoLp k`. -/
theorem toLp_evenPoly_eq_sum (a : ℝ) (J : ℕ) (c : ℕ → ℝ) :
    (memLp_evenPoly a J c).toLp _ = ∑ k ∈ range J, c k • monoLp a k := by
  apply Lp.ext
  have hterm : ∀ k ∈ range J,
      ⇑(c k • monoLp a k) =ᵐ[boxMeasure a] fun w => c k * w ^ (2 * k) := by
    intro k _
    filter_upwards [Lp.coeFn_smul (c k) (monoLp a k),
      (memLp_of_continuous' (a := a) (continuous_pow (2 * k))).coeFn_toLp] with w h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    unfold monoLp
    rw [h2]
  filter_upwards [(memLp_evenPoly a J c).coeFn_toLp,
    coeFn_finset_sum (range J) (fun k => c k • monoLp a k),
    (Filter.eventually_all_finset (range J)).mpr hterm] with w h1 h2 h3
  rw [h1, h2]
  exact Finset.sum_congr rfl fun k hk => (h3 k hk).symm

/-! ## The Taylor polynomials lie in `K_J` -/

theorem cosPartial_continuous (J : ℕ) : Continuous (cosPartial J) := by
  unfold cosPartial
  exact continuous_finset_sum _ fun k _ => (continuous_const.mul (continuous_pow _)).div_const _

theorem coshPartial_continuous (J : ℕ) : Continuous (coshPartial J) := by
  unfold coshPartial
  exact continuous_finset_sum _ fun k _ => (continuous_pow _).div_const _

theorem taylorCos_continuous (J : ℕ) (τ : ℝ) : Continuous fun w => cosPartial J (τ * w) :=
  (cosPartial_continuous J).comp (continuous_const.mul continuous_id)

theorem taylorCosh_continuous (J : ℕ) : Continuous fun w => coshPartial J (w / 2) :=
  (coshPartial_continuous J).comp (continuous_id.div_const 2)

theorem cosPartial_eq_sum (J : ℕ) (τ w : ℝ) :
    cosPartial J (τ * w)
      = ∑ k ∈ range J, ((-1 : ℝ) ^ k * τ ^ (2 * k) / ((2 * k)! : ℝ)) * w ^ (2 * k) := by
  unfold cosPartial
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

theorem coshPartial_eq_sum (J : ℕ) (w : ℝ) :
    coshPartial J (w / 2)
      = ∑ k ∈ range J, ((1 / 2 : ℝ) ^ (2 * k) / ((2 * k)! : ℝ)) * w ^ (2 * k) := by
  unfold coshPartial
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow, one_div_pow]
  ring

/-- The Taylor polynomial of `cos(τ·)` of degree `2J − 2`, in `L²(I)`. -/
noncomputable def taylorCosLp (a : ℝ) (J : ℕ) (τ : ℝ) : L2Box a :=
  (memLp_of_continuous' (taylorCos_continuous J τ)).toLp _

/-- The Taylor polynomial of `cosh(·/2)` of degree `2J − 2`, in `L²(I)`. -/
noncomputable def taylorCoshLp (a : ℝ) (J : ℕ) : L2Box a :=
  (memLp_of_continuous' (taylorCosh_continuous J)).toLp _

theorem monoLp_mem (a : ℝ) {J k : ℕ} (hk : k < J) : monoLp a k ∈ polySpace a J :=
  Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

theorem taylorCosLp_mem (a : ℝ) (J : ℕ) (τ : ℝ) : taylorCosLp a J τ ∈ polySpace a J := by
  have heq : taylorCosLp a J τ
      = ∑ k ∈ range J, ((-1 : ℝ) ^ k * τ ^ (2 * k) / ((2 * k)! : ℝ)) • monoLp a k := by
    rw [← toLp_evenPoly_eq_sum]
    unfold taylorCosLp
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr
      (Filter.Eventually.of_forall fun w => cosPartial_eq_sum J τ w)
  rw [heq]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (monoLp_mem a (Finset.mem_range.mp hk))

theorem taylorCoshLp_mem (a : ℝ) (J : ℕ) : taylorCoshLp a J ∈ polySpace a J := by
  have heq : taylorCoshLp a J
      = ∑ k ∈ range J, ((1 / 2 : ℝ) ^ (2 * k) / ((2 * k)! : ℝ)) • monoLp a k := by
    rw [← toLp_evenPoly_eq_sum]
    unfold taylorCoshLp
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr
      (Filter.Eventually.of_forall fun w => coshPartial_eq_sum J w)
  rw [heq]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (monoLp_mem a (Finset.mem_range.mp hk))

/-! ## The tail constants -/

/-- `εc = √(2a)·2(Ta)^{2J}/(2J)!` — the `L²(I)`-norm bound for the cosine tail, `τ ≤ T`. -/
noncomputable def tailCos (a T : ℝ) (J : ℕ) : ℝ :=
  Real.sqrt (2 * a) * (2 * (T * a) ^ (2 * J) / ((2 * J)! : ℝ))

/-- `εh = √(2a)·2(a/2)^{2J}/(2J)!` — the `L²(I)`-norm bound for the `cosh` tail. -/
noncomputable def tailCosh (a : ℝ) (J : ℕ) : ℝ :=
  Real.sqrt (2 * a) * (2 * (a / 2) ^ (2 * J) / ((2 * J)! : ℝ))

/-- `√(2a)·cosh(a/2) ≥ ‖cosh(·/2)‖_{L²(I)}`. -/
noncomputable def coshBound (a : ℝ) : ℝ := Real.sqrt (2 * a) * Real.cosh (a / 2)

/-- `M̄ = max(k(T) − k(0), 4·combMass x) ≥ |m_x(τ) − μ|` on `(0, T]`. -/
noncomputable def mbar (x T : ℝ) : ℝ :=
  max (archKernel T - archKernel 0) (4 * StabilityBand.combMass x)

/-- `C = 2·√(2a)cosh(a/2)·εh + T·√(2a)·εc·M̄/π` — the cross-term constant. -/
noncomputable def crossConst (a x T : ℝ) (J : ℕ) : ℝ :=
  2 * coshBound a * tailCosh a J + T * Real.sqrt (2 * a) * tailCos a T J * mbar x T / Real.pi

/-- `δ = T·εc²·M̄/π` — the loss of the far floor on the complement. -/
noncomputable def tailLoss (a x T : ℝ) (J : ℕ) : ℝ :=
  T * tailCos a T J ^ 2 * mbar x T / Real.pi

theorem tailCos_nonneg {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (J : ℕ) : 0 ≤ tailCos a T J :=
  mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg hT ha) _)) (by positivity))

theorem tailCosh_nonneg {a : ℝ} (ha : 0 ≤ a) (J : ℕ) : 0 ≤ tailCosh a J :=
  mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) (by positivity))

theorem coshBound_nonneg (a : ℝ) : 0 ≤ coshBound a :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.cosh_pos _).le

theorem combMass_nonneg (x : ℝ) : 0 ≤ StabilityBand.combMass x := by
  unfold StabilityBand.combMass
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · exact le_rfl

theorem mbar_nonneg (x T : ℝ) : 0 ≤ mbar x T :=
  le_max_of_le_right (by linarith [combMass_nonneg x])

/-- **`|m_x(τ) − μ| ≤ M̄` on `(0, T]`**: `k(0) ≤ k(τ) ≤ k(T)` and `|D_x| ≤ combMass`. -/
theorem abs_collapsed_sub_farFloor_le {x T τ : ℝ} (hT : 0 < T) (hτ : τ ∈ Set.Ioc 0 T) :
    |Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T| ≤ mbar x T := by
  unfold Collapse.collapsedMultiplier StabilityBand.farFloor
  have hmono := ArchKernel.archKernel_strictMonoOn.monotoneOn
  have h0τ : archKernel 0 ≤ archKernel τ :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ.1.le) hτ.1.le
  have hτT : archKernel τ ≤ archKernel T :=
    hmono (Set.mem_Ici.mpr hτ.1.le) (Set.mem_Ici.mpr hT.le) hτ.2
  have hD := abs_le.mp (StabilityBand.abs_dirichletKernel_le x τ)
  rw [abs_le]
  constructor
  · have h : -(archKernel T - archKernel 0)
        ≤ archKernel τ - 2 * Collapse.dirichletKernel x τ
          - (archKernel T - 2 * StabilityBand.combMass x) := by linarith [hD.2]
    exact le_trans (neg_le_neg (le_max_left _ _)) h
  · have h : archKernel τ - 2 * Collapse.dirichletKernel x τ
        - (archKernel T - 2 * StabilityBand.combMass x) ≤ 4 * StabilityBand.combMass x := by
      linarith [hD.1]
    exact le_trans h (le_max_right _ _)

/-! ## Norm bounds for the kernels, with square roots -/

theorem norm_cosLp_le {a : ℝ} (ha : 0 ≤ a) (τ : ℝ) : ‖cosLp a τ‖ ≤ Real.sqrt (2 * a) :=
  Real.le_sqrt_of_sq_le (norm_cosLp_sq_le ha τ)

theorem norm_coshLp_le {a : ℝ} (ha : 0 ≤ a) : ‖coshLp a‖ ≤ coshBound a := by
  refine le_of_sq_le_sq_of_nonneg (coshBound_nonneg a) ?_
  unfold coshBound
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  exact norm_coshLp_sq_le ha

/-! ## The two tails on the box -/

theorem abs_cos_sub_taylor_le {a T : ℝ} (ha : 0 ≤ a) {J : ℕ}
    (hJ : (T * a) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτT : τ ≤ T) {w : ℝ} (hw : w ∈ box a) :
    |Real.cos (τ * w) - cosPartial J (τ * w)| ≤ 2 * (T * a) ^ (2 * J) / ((2 * J)! : ℝ) := by
  have hτa : 0 ≤ τ * a := mul_nonneg hτ0 ha
  have hle : τ * a ≤ T * a := mul_le_mul_of_nonneg_right hτT ha
  have hzb : |τ * w| ≤ τ * a := by
    rw [abs_mul, abs_of_nonneg hτ0]
    exact mul_le_mul_of_nonneg_left (abs_le_of_mem_box hw) hτ0
  have hbJ : (τ * a) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2 :=
    le_trans (pow_le_pow_left₀ hτa hle 2) hJ
  refine le_trans (abs_cos_sub_cosPartial_le_of_abs_le J hzb hbJ) ?_
  have hp : (τ * a) ^ (2 * J) ≤ (T * a) ^ (2 * J) := pow_le_pow_left₀ hτa hle _
  have hf : (0 : ℝ) < ((2 * J)! : ℝ) := by positivity
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hf.le) (by norm_num)

theorem abs_cosh_sub_taylor_le {a : ℝ} {J : ℕ}
    (hJh : (a / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) {w : ℝ} (hw : w ∈ box a) :
    |Real.cosh (w / 2) - coshPartial J (w / 2)| ≤ 2 * (a / 2) ^ (2 * J) / ((2 * J)! : ℝ) := by
  have hw2 : (w / 2) ^ 2 ≤ (a / 2) ^ 2 := by
    rw [div_pow, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [← sq_abs w]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_mem_box hw) 2
  have hz := le_trans hw2 hJh
  rw [abs_of_nonneg (sub_nonneg.mpr (coshPartial_le_cosh _ _))]
  refine le_trans (cosh_sub_coshPartial_le (w / 2) J hz) ?_
  have hp : (w / 2) ^ (2 * J) ≤ (a / 2) ^ (2 * J) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hw2 J
  have hf : (0 : ℝ) < ((2 * J)! : ℝ) := by positivity
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hf.le) (by norm_num)

/-- `‖cos(τ·) − cosPartial_J(τ·)‖_{L²(I)} ≤ εc` for `0 ≤ τ ≤ T`. -/
theorem norm_cosLp_sub_taylor_le {a T : ℝ} (ha : 0 ≤ a) {J : ℕ}
    (hJ : (T * a) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτT : τ ≤ T) : ‖cosLp a τ - taylorCosLp a J τ‖ ≤ tailCos a T J := by
  have hT0 : 0 ≤ T := le_trans hτ0 hτT
  have hq0 : 0 ≤ 2 * (T * a) ^ (2 * J) / ((2 * J)! : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg hT0 ha) _)) (by positivity)
  refine le_of_sq_le_sq_of_nonneg (tailCos_nonneg ha hT0 J) ?_
  unfold tailCos
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  unfold cosLp taylorCosLp
  rw [← MemLp.toLp_sub, norm_toLp_sq]
  calc _ ≤ ∫ _ in box a, (2 * (T * a) ^ (2 * J) / ((2 * J)! : ℝ)) ^ 2 := by
        refine setIntegral_mono_on ?_ continuous_const.integrableOn_Icc (measurableSet_box a)
          fun w hw => ?_
        · exact (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
            (taylorCos_continuous J τ)).pow 2).integrableOn_Icc
        · simp only [Pi.sub_apply]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_cos_sub_taylor_le ha hJ hτ0 hτT hw) 2
    _ = 2 * a * (2 * (T * a) ^ (2 * J) / ((2 * J)! : ℝ)) ^ 2 := integral_box_const ha _

/-- `‖cosh(·/2) − coshPartial_J(·/2)‖_{L²(I)} ≤ εh`. -/
theorem norm_coshLp_sub_taylor_le {a : ℝ} (ha : 0 ≤ a) {J : ℕ}
    (hJh : (a / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) :
    ‖coshLp a - taylorCoshLp a J‖ ≤ tailCosh a J := by
  refine le_of_sq_le_sq_of_nonneg (tailCosh_nonneg ha J) ?_
  unfold tailCosh
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  unfold coshLp taylorCoshLp
  rw [← MemLp.toLp_sub, norm_toLp_sq]
  calc _ ≤ ∫ _ in box a, (2 * (a / 2) ^ (2 * J) / ((2 * J)! : ℝ)) ^ 2 := by
        refine setIntegral_mono_on ?_ continuous_const.integrableOn_Icc (measurableSet_box a)
          fun w hw => ?_
        · exact (((Real.continuous_cosh.comp (continuous_id.div_const 2)).sub
            (taylorCosh_continuous J)).pow 2).integrableOn_Icc
        · simp only [Pi.sub_apply]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_cosh_sub_taylor_le hJh hw) 2
    _ = 2 * a * (2 * (a / 2) ^ (2 * J) / ((2 * J)! : ℝ)) ^ 2 := integral_box_const ha _

/-! ## On the orthogonal complement the kernels see only their tails -/

theorem abs_inner_cosLp_le_of_mem_orthogonal {a T : ℝ} (ha : 0 ≤ a) {J : ℕ}
    (hJ : (T * a) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) {v : L2Box a}
    (hv : v ∈ (polySpace a J)ᗮ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    |⟪v, cosLp a τ⟫| ≤ ‖v‖ * tailCos a T J := by
  have h0 : ⟪v, taylorCosLp a J τ⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (taylorCosLp_mem a J τ) hv
  have h : ⟪v, cosLp a τ⟫ = ⟪v, cosLp a τ - taylorCosLp a J τ⟫ := by
    rw [inner_sub_right, h0, sub_zero]
  rw [h]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_cosLp_sub_taylor_le ha hJ hτ0 hτT) (norm_nonneg _))

theorem abs_inner_coshLp_le_of_mem_orthogonal {a : ℝ} (ha : 0 ≤ a) {J : ℕ}
    (hJh : (a / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) {v : L2Box a}
    (hv : v ∈ (polySpace a J)ᗮ) : |⟪v, coshLp a⟫| ≤ ‖v‖ * tailCosh a J := by
  have h0 : ⟪v, taylorCoshLp a J⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (taylorCoshLp_mem a J) hv
  have h : ⟪v, coshLp a⟫ = ⟪v, coshLp a - taylorCoshLp a J⟫ := by
    rw [inner_sub_right, h0, sub_zero]
  rw [h]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_coshLp_sub_taylor_le ha hJh) (norm_nonneg _))

/-! ## The cross term and the complement term -/

/-- **`B(P, R) ≥ −C‖P‖‖R‖`** for `P ∈ K_J`, `R ∈ K_Jᗮ`. -/
theorem crossForm_ge {a x T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) {J : ℕ}
    (hJ : (T * a) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hJh : (a / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    {P R : L2Box a} (hP : P ∈ polySpace a J) (hR : R ∈ (polySpace a J)ᗮ) :
    -(crossConst a x T J * (‖P‖ * ‖R‖)) ≤ crossForm x T a P R := by
  unfold crossForm
  rw [Submodule.inner_right_of_mem_orthogonal hP hR, mul_zero, add_zero]
  -- the pole term
  have hPΦ : |⟪P, coshLp a⟫| ≤ ‖P‖ * coshBound a :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_coshLp_le ha) (norm_nonneg _))
  have hRΦ : |⟪R, coshLp a⟫| ≤ ‖R‖ * tailCosh a J :=
    abs_inner_coshLp_le_of_mem_orthogonal ha hJh hR
  have h1 : -(2 * ((‖P‖ * coshBound a) * (‖R‖ * tailCosh a J)))
      ≤ 2 * ⟪P, coshLp a⟫ * ⟪R, coshLp a⟫ := by
    have hb : |⟪P, coshLp a⟫ * ⟪R, coshLp a⟫|
        ≤ (‖P‖ * coshBound a) * (‖R‖ * tailCosh a J) := by
      rw [abs_mul]
      exact mul_le_mul hPΦ hRΦ (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (coshBound_nonneg a))
    have hn := neg_abs_le (⟪P, coshLp a⟫ * ⟪R, coshLp a⟫)
    have e : 2 * ⟪P, coshLp a⟫ * ⟪R, coshLp a⟫ = 2 * (⟪P, coshLp a⟫ * ⟪R, coshLp a⟫) := by
      ring
    rw [e]
    linarith
  -- the integral term
  have hint : -(T * ((‖P‖ * Real.sqrt (2 * a)) * (‖R‖ * tailCos a T J) * mbar x T))
      ≤ ∫ τ in Set.Ioc (0 : ℝ) T, ⟪P, cosLp a τ⟫ * ⟪R, cosLp a τ⟫
          * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T) := by
    have hconst : -(T * ((‖P‖ * Real.sqrt (2 * a)) * (‖R‖ * tailCos a T J) * mbar x T))
        = ∫ _ in Set.Ioc (0 : ℝ) T,
            (-((‖P‖ * Real.sqrt (2 * a)) * (‖R‖ * tailCos a T J) * mbar x T)) := by
      rw [integral_Ioc_const hT.le]; ring
    rw [hconst]
    refine setIntegral_mono_on
      (continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (integrableOn_crossIntegrand x T a P R) measurableSet_Ioc fun τ hτ => ?_
    have hpτ : |⟪P, cosLp a τ⟫| ≤ ‖P‖ * Real.sqrt (2 * a) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_cosLp_le ha τ) (norm_nonneg _))
    have hrτ : |⟪R, cosLp a τ⟫| ≤ ‖R‖ * tailCos a T J :=
      abs_inner_cosLp_le_of_mem_orthogonal ha hJ hR hτ.1.le hτ.2
    have hm := abs_collapsed_sub_farFloor_le (x := x) hT hτ
    have hprod : |⟪P, cosLp a τ⟫ * ⟪R, cosLp a τ⟫
          * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)|
        ≤ (‖P‖ * Real.sqrt (2 * a)) * (‖R‖ * tailCos a T J) * mbar x T := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul hpτ hrτ (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))) hm (abs_nonneg _) ?_
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (norm_nonneg _) (tailCos_nonneg ha hT.le J))
    have hn := neg_abs_le (⟪P, cosLp a τ⟫ * ⟪R, cosLp a τ⟫
      * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T))
    linarith
  have hπ : (0 : ℝ) < 1 / Real.pi := by positivity
  have h2 := mul_le_mul_of_nonneg_left hint hπ.le
  have hid : -(crossConst a x T J * (‖P‖ * ‖R‖))
      = -(2 * ((‖P‖ * coshBound a) * (‖R‖ * tailCosh a J)))
        + (1 / Real.pi) * (-(T * ((‖P‖ * Real.sqrt (2 * a)) * (‖R‖ * tailCos a T J)
          * mbar x T))) := by
    unfold crossConst
    ring
  rw [hid]
  exact add_le_add h1 h2

/-- **`Q(R) ≥ (μ − δ)‖R‖²`** for `R ∈ K_Jᗮ`. -/
theorem quadForm_ge_of_mem_orthogonal {a x T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) {J : ℕ}
    (hJ : (T * a) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    {R : L2Box a} (hR : R ∈ (polySpace a J)ᗮ) :
    (StabilityBand.farFloor x T - tailLoss a x T J) * ‖R‖ ^ 2 ≤ quadForm x T a R := by
  unfold quadForm
  have h0 : 0 ≤ 2 * ⟪R, coshLp a⟫ ^ 2 := by positivity
  have hint : -(T * ((‖R‖ * tailCos a T J) ^ 2 * mbar x T))
      ≤ ∫ τ in Set.Ioc (0 : ℝ) T, ⟪R, cosLp a τ⟫ ^ 2
          * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T) := by
    have hconst : -(T * ((‖R‖ * tailCos a T J) ^ 2 * mbar x T))
        = ∫ _ in Set.Ioc (0 : ℝ) T, (-((‖R‖ * tailCos a T J) ^ 2 * mbar x T)) := by
      rw [integral_Ioc_const hT.le]; ring
    rw [hconst]
    refine setIntegral_mono_on
      (continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (integrableOn_quadIntegrand x T a R) measurableSet_Ioc fun τ hτ => ?_
    have hrτ : |⟪R, cosLp a τ⟫| ≤ ‖R‖ * tailCos a T J :=
      abs_inner_cosLp_le_of_mem_orthogonal ha hJ hR hτ.1.le hτ.2
    have hsq : ⟪R, cosLp a τ⟫ ^ 2 ≤ (‖R‖ * tailCos a T J) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hrτ 2
    have hm := (abs_le.mp (abs_collapsed_sub_farFloor_le (x := x) hT hτ)).1
    nlinarith [sq_nonneg ⟪R, cosLp a τ⟫, mbar_nonneg x T]
  have hπ : (0 : ℝ) < 1 / Real.pi := by positivity
  have h2 := mul_le_mul_of_nonneg_left hint hπ.le
  have hid : (StabilityBand.farFloor x T - tailLoss a x T J) * ‖R‖ ^ 2
      = StabilityBand.farFloor x T * ‖R‖ ^ 2
        + (1 / Real.pi) * (-(T * ((‖R‖ * tailCos a T J) ^ 2 * mbar x T))) := by
    unfold tailLoss
    ring
  rw [hid]
  linarith

/-! ## The reduction -/

/-- **`HeadCertificate x T` from the finite block.** Hypotheses: the Taylor-domination
range `(T a)², (a/2)² ≤ (2J+1)(2J+2)/2`; the finite block
`∀ p ∈ K_J, λ‖p‖² ≤ Q(p)` with `λ ≥ 0`; and the two numeric inequalities `δ ≤ μ`,
`C² ≤ λ(μ − δ)`. Conclusion: the head form is nonnegative on EVERY window at level `x`. -/
theorem headCertificate_of_finite {x T : ℝ} (hx : 1 < x) (hT : 0 < T) (J : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hJ : (T * halfWidth x) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hJh : (halfWidth x / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hK : ∀ p ∈ polySpace (halfWidth x) J, lam * ‖p‖ ^ 2 ≤ quadForm x T (halfWidth x) p)
    (hδ : tailLoss (halfWidth x) x T J ≤ StabilityBand.farFloor x T)
    (hS : crossConst (halfWidth x) x T J ^ 2
      ≤ lam * (StabilityBand.farFloor x T - tailLoss (halfWidth x) x T J)) :
    StabilityBand.HeadCertificate x T := by
  intro g hg
  have ha : 0 ≤ halfWidth x := (div_pos (Real.log_pos hx) two_pos).le
  rw [headForm_eq_quadForm hg T]
  set K := polySpace (halfWidth x) J with hKdef
  set P : L2Box (halfWidth x) := K.starProjection (windowLp hg) with hPdef
  set R : L2Box (halfWidth x) := windowLp hg - P with hRdef
  have hP : P ∈ K := Submodule.starProjection_apply_mem K _
  have hR : R ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hG : windowLp hg = P + R := by rw [hRdef]; abel
  rw [hG, quadForm_add]
  have h1 := hK P hP
  have h2 := crossForm_ge (x := x) ha hT hJ hJh hP hR
  have h3 := quadForm_ge_of_mem_orthogonal (x := x) ha hT hJ hR
  have h4 := schur_nonneg (s := ‖P‖) (t := ‖R‖) hlam (sub_nonneg.mpr hδ) hS
  linarith

/-- **Stability on the band `(1, x]` from the finite block** (composes
`StabilityBand.stability_band_of_certificate'`). -/
theorem stability_band_of_finite {x T : ℝ} (hx : 1 < x) (hT : 0 < T) (J : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hJ : (T * halfWidth x) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hJh : (halfWidth x / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hK : ∀ p ∈ polySpace (halfWidth x) J, lam * ‖p‖ ^ 2 ≤ quadForm x T (halfWidth x) p)
    (hδ : tailLoss (halfWidth x) x T J ≤ StabilityBand.farFloor x T)
    (hS : crossConst (halfWidth x) x T J ^ 2
      ≤ lam * (StabilityBand.farFloor x T - tailLoss (halfWidth x) x T J)) :
    ∀ y : ℝ, 1 < y → y ≤ x → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g :=
  StabilityBand.stability_band_of_certificate' hx hT
    (headCertificate_of_finite hx hT J hlam hJ hJh hK hδ hS)

end RiemannHypothesis.FiniteCertificate
