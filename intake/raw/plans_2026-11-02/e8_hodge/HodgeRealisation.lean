import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_ConnectWeil_weilForm_combo_all
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The Hodge realisation: the type Tom's E8-Hodge hypothesis must inhabit (2026-11-02)
Tom: "yes deploy the hodge realisation one" (item 1 of `intake/raw/plans_2026-11-02/e8_hodge/MINE.md` section 5), after
"I think the e8 hodge to connect the two sides might be it".

**What is proved (Mathlib plus the sealed hub and `weilForm_combo_all`; nothing admitted, no native evaluation).**

* `HodgeRealisation` (a structure): for each support `x > 1`, a real vector space `N x` with a symmetric bilinear form `B x`,
  a class `H x` with `0 < B x (H x) (H x)` and `HodgeHyp (B x) (H x)` (no class orthogonal to `H` has positive square), and a
  linear map `U x : (R -> R) -> N x` such that on every photon-orthogonal window `g` of level `x` (`IsWindow x g`,
  `poleMoment g = 0`): `B x (U x g) (H x) = 0` and `weilForm x g = -(B x (U x g) (U x g))`.
  **Sign convention (checked, no adjustment needed):** `B` is the Lorentzian form with ONE positive direction (the photon `H`,
  the ample class); the Weil form is the NEGATIVE of `B` on `H` perp. This matches `Hodge.lean` (`B = negForm A0 = -A0`),
  `WeilHodge.lean` (`B = -weilForm`), and the definite case (`B = -inner` on the cohomology, `weilForm = ||U g||^2`).
* `rh_of_hodgeRealisation : HodgeRealisation -> RiemannHypothesis` (Mathlib's), through the sealed hub exactly as
  `rh_of_specZCohomology` does.
* `hodgeRealisation_of_specZCohomology`: the definite specification `SpecZCohomology` (copied from
  `paths/SpecZCohomology.lean`) is the special case `N = H x (+) R`, `B = (-inner) (+) (square)`, `H = (0, 1)`.
* `hodgeRealisation_of_rh` and `rh_iff_nonempty_hodgeRealisation`: the converse. Under RH a realisation exists,
  `N x = PF x (+) R` with `PF x` the vector space of photon-free windows at `x`, `B = -(polarised weilForm) (+) (square)`,
  `H = (0, 1)`, `U x` = a chosen linear projection of all functions onto `PF x` (identity on it) followed by the inclusion. The
  polarisation is genuinely bilinear on `PF x`: this is NOT assumed, it is derived from the sealed
  `RH.ConnectWeil.weilForm_combo_all` (the quadratic expansion of `weilForm` along any finite family of windows),
  through `weilForm_three`, `polar_add_left`, `polar_smul_left`, `polar_self`; `poleMoment` is shown linear on windows
  (`poleMoment_add`, `poleMoment_smul`), so `PF x` is a submodule.
* The rank obstruction: `rank_obstruction` (and `rank_obstruction_gram` for the polarised Weil Gram matrix, and
  `rank_obstruction_lattice` for the rank-10 lattice `U (+) E8(-1)`). If `N x` is finite-dimensional of dimension `n`, and
  `g_1, .., g_m` are photon-free windows at level `x` whose Weil Gram matrix is positive definite (equivalently
  `weilForm x (sum v_i g_i) > 0` for all nonzero `v`), then `m + 1 <= n`, i.e. `m <= n - 1`; for `N x` linearly isomorphic to
  `(Fin 2 (+) Fin 8) -> R` (the underlying space of the lattice of `E8Hodge.lean`, rank 10) this is `m <= 9`.

**What the rank bound is, exactly.** It bounds `m`, the size of a family of photon-free windows at ONE level `x` on which
the (polarised) Weil form is positive definite, by `dim N x - 1`. The proof uses only the fields `pos`, `orth`, `weil_eq` and
finite-dimensionality: the span of `U g_i` is `B`-negative definite of dimension `m` and orthogonal to `H`, and `B H H > 0`,
so `H` is a further independent direction. The bound depends on the DIMENSION of `N x` alone, never on the E8 Gram matrix.

**What it does NOT show.** It does not refute an infinite-dimensional `N x` (the converse construction above is one, and
it exists exactly when RH holds). It does not say E8 or `II_{1,9}` is or is not the right `N`: it says only that a
`N x` of rank 10 can see at most 9 independent positive directions of the Weil form at that level. It does not prove that
the Weil form HAS positive-definite Gram families of any given size (that is an analytic fact, not in the DAG).
Nothing here proves RH: `rh_of_hodgeRealisation` takes a realisation as its hypothesis.

**Straight note.** This is the type Tom's E8-Hodge hypothesis must inhabit: any realisation that covers all windows
(infinite-dimensional `N`, since windows at level `x` form an infinite-dimensional space on which `weilForm` is
presumably non-degenerate) is RH-strength, because `HodgeRealisation` is equivalent to RH
(`rh_iff_nonempty_hodgeRealisation`). E8 (rank 8, or rank 10 with the Lorentzian plane) can only realise finite
truncations: by the rank obstruction it cannot carry a positive-definite Weil Gram of rank above 9 at any one level. The
content of RH sits in a NATURAL construction of `N` and `U`; the abstract one below is a restatement, not an advance.
-/

namespace RH.Plans.HodgeRealisation

open RH.Thesis

section HodgeHyp

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Hodge hypothesis for `(B, H)` (copied from `hodge/Hodge.lean`): no class orthogonal to `H` has positive square. -/
def HodgeHyp (B : LinearMap.BilinForm ℝ V) (H : V) : Prop :=
  ∀ D : V, B D H = 0 → B D D ≤ 0

end HodgeHyp

set_option linter.dupNamespace false in
/-- **The Hodge realisation.** For each support `x`: a real vector space `N x`, a bilinear form `B x` (symmetric for `x > 1`),
a class `H x` (the photon, the ample class) with `B x (H x) (H x) > 0` and the Hodge hypothesis for `(B x, H x)`, and a linear
map `U x` from test functions such that on every photon-orthogonal window `g` of level `x`:
`B x (U x g) (H x) = 0` and `weilForm x g = -(B x (U x g) (U x g))`. The fields are required only for `x > 1`. -/
structure HodgeRealisation where
  N : ℝ → Type
  [acg : ∀ x, AddCommGroup (N x)]
  [mod : ∀ x, Module ℝ (N x)]
  B : ∀ x, LinearMap.BilinForm ℝ (N x)
  H : ∀ x, N x
  U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] N x
  symm : ∀ x : ℝ, 1 < x → ∀ a b : N x, B x a b = B x b a
  pos : ∀ x : ℝ, 1 < x → 0 < B x (H x) (H x)
  hodge : ∀ x : ℝ, 1 < x → HodgeHyp (B x) (H x)
  orth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → B x (U x g) (H x) = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = -(B x (U x g) (U x g))

attribute [instance] HodgeRealisation.acg HodgeRealisation.mod

/-- **A Hodge realisation gives Mathlib's `RiemannHypothesis`**: `U x g` is orthogonal to `H x`, so the Hodge hypothesis gives
`B (U g) (U g) <= 0`, so `weilForm x g = -B (U g) (U g) >= 0` on every photon-orthogonal window: the sealed photon-free positivity. -/
theorem rh_of_hodgeRealisation (R : HodgeRealisation) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  rw [R.weil_eq x hx g hg hM]
  have := R.hodge x hx (R.U x g) (R.orth x hx g hg hM)
  linarith

/-- The definite specification (copied verbatim from `paths/SpecZCohomology.lean`, which is not importable): a real inner
product space `H x` and a linear `U x` with `weilForm x g = ||U x g||^2` on photon-orthogonal windows. -/
structure SpecZCohomology where
  H : ℝ → Type
  [ng : ∀ x, NormedAddCommGroup (H x)]
  [ips : ∀ x, InnerProductSpace ℝ (H x)]
  U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] H x
  weil_eq_norm : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = ‖U x g‖ ^ 2

attribute [instance] SpecZCohomology.ng SpecZCohomology.ips

/-- **The definite case embeds.** A `SpecZCohomology` is a `HodgeRealisation` with `N x = H x x R`,
`B ((u, a), (v, b)) = -<u, v> + a b`, `H x = (0, 1)`, `U x g = (U g, 0)`: the cohomology is the negative definite part and the
photon is the single positive direction. (Hence `rh_of_specZCohomology` is `rh_of_hodgeRealisation` composed with this map.) -/
noncomputable def hodgeRealisation_of_specZCohomology (C : SpecZCohomology) : HodgeRealisation where
  N := fun x => C.H x × ℝ
  B := fun x => LinearMap.mk₂ ℝ (fun p q : C.H x × ℝ => -inner ℝ p.1 q.1 + p.2 * q.2)
    (by intro a b c; simp [inner_add_left]; ring)
    (by intro k a c; simp [real_inner_smul_left]; ring)
    (by intro a b c; simp [inner_add_right]; ring)
    (by intro k a c; simp [real_inner_smul_right]; ring)
  H := fun _ => (0, 1)
  U := fun x => (LinearMap.inl ℝ _ _).comp (C.U x)
  symm := by
    intro x _ a b
    simp [real_inner_comm, mul_comm]
  pos := by
    intro x _
    simp
  hodge := by
    intro x _ D hD
    simp at hD ⊢
    simp [hD]
  orth := by
    intro x _ g _ _
    simp
  weil_eq := by
    intro x hx g hg hM
    simp [C.weil_eq_norm x hx g hg hM]

/-! ## Windows are a vector space on which `poleMoment` is linear -/

section WindowLemmas

open MeasureTheory RH.ConnectWeil

/-- A finite real combination of windows of level `x` is a window of level `x`. -/
theorem isWindow_combo {ι : Type*} [Fintype ι] {x : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow x (φ i))
    (v : ι → ℝ) : IsWindow x (combo φ v) where
  smooth := by
    unfold combo
    exact ContDiff.sum fun i _ => contDiff_const.mul (hφ i).smooth
  even := by
    intro w
    unfold combo
    exact Finset.sum_congr rfl fun i _ => by rw [(hφ i).even]
  support := by
    intro w hw
    unfold combo
    exact Finset.sum_eq_zero fun i _ => by rw [(hφ i).support w hw, mul_zero]

/-- The pole integrand `g w * exp (-w/2)` of a window is integrable (continuous, compact support). -/
theorem integrable_poleIntegrand {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun w => g w * Real.exp (-w / 2)) := by
  have hc : Continuous (fun w => g w * Real.exp (-w / 2)) :=
    (hg.smooth.continuous).mul (Real.continuous_exp.comp (by fun_prop))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
  intro w hw
  have : Real.log x / 2 < |w| := by
    by_contra h
    exact hw (abs_le.mp (not_lt.mp h))
  simp [hg.support w this]

/-- `poleMoment` is linear on windows of one level. -/
theorem poleMoment_combo {ι : Type*} [Fintype ι] {x : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow x (φ i))
    (v : ι → ℝ) : poleMoment (combo φ v) = ∑ i, v i * poleMoment (φ i) := by
  unfold poleMoment combo
  have : (fun w => (∑ i, v i * φ i w) * Real.exp (-w / 2)) =
      fun w => ∑ i, v i * (φ i w * Real.exp (-w / 2)) := by
    funext w
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, integral_finsetSum _ (fun i _ => (integrable_poleIntegrand (hφ i)).const_mul (v i))]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]

end WindowLemmas

/-! ## The rank obstruction -/

section Rank

open RH.ConnectWeil Matrix

/-- **The rank obstruction.** Let `R` be a Hodge realisation with `N x` finite-dimensional, `x > 1`, and `g_1, .., g_m`
photon-orthogonal windows of level `x` such that `weilForm x (sum v_i g_i) > 0` for every nonzero `v` (the polarised Weil Gram
matrix is positive definite of rank `m`). Then `m + 1 <= dim N x`, i.e. `m <= dim N x - 1`. Proof: `v |-> U (sum v_i g_i)` is injective
with `B`-negative-definite range orthogonal to `H`, and `B H H > 0` puts `H` outside the range. It bounds the number of independent
positive directions of the Weil form at one level; it does not refute infinite-dimensional `N x`. -/
theorem rank_obstruction (R : HodgeRealisation) {x : ℝ} (hx : 1 < x) [FiniteDimensional ℝ (R.N x)]
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, IsWindow x (g i)) (hM : ∀ i, poleMoment (g i) = 0)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (combo g v)) :
    m + 1 ≤ Module.finrank ℝ (R.N x) := by
  -- the coordinate map `v ↦ U (Σ vᵢ gᵢ)`
  let T : (Fin m → ℝ) →ₗ[ℝ] R.N x :=
    { toFun := fun v => R.U x (combo g v)
      map_add' := by
        intro v w
        rw [← map_add]
        congr 1
        funext t
        simp [combo, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        funext t
        simp [combo, Finset.mul_sum, mul_assoc] }
  have hT : ∀ v, T v = R.U x (combo g v) := fun v => rfl
  have hpole : ∀ v, poleMoment (combo g v) = 0 := fun v => by
    rw [poleMoment_combo hg]
    exact Finset.sum_eq_zero fun i _ => by rw [hM i, mul_zero]
  -- on the range of `T`, `B` is negative definite
  have hneg : ∀ v : Fin m → ℝ, v ≠ 0 → R.B x (T v) (T v) < 0 := by
    intro v hv
    have := R.weil_eq x hx (combo g v) (isWindow_combo hg v) (hpole v)
    have h2 := hpd v hv
    rw [hT]
    linarith
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have := hneg v hne
    rw [hv] at this
    simp at this
  have hH : R.H x ∉ LinearMap.range T := by
    rintro ⟨v, hv⟩
    have hp := R.pos x hx
    by_cases h0 : v = 0
    · subst h0
      rw [map_zero] at hv
      rw [← hv] at hp
      simp at hp
    · have := hneg v h0
      rw [hv] at this
      linarith
  have hH0 : R.H x ≠ 0 := by
    intro h
    exact hH (h ▸ Submodule.zero_mem _)
  have hdisj : Disjoint (LinearMap.range T) (Submodule.span ℝ {R.H x}) := by
    rw [Submodule.disjoint_def]
    intro y hy hy'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy'
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      apply hH
      have := Submodule.smul_mem _ a⁻¹ hy
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) (Submodule.span ℝ {R.H x})
  rw [disjoint_iff.mp hdisj, finrank_bot, finrank_span_singleton hH0,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at h1
  have h2 := Submodule.finrank_le (LinearMap.range T ⊔ Submodule.span ℝ {R.H x})
  omega

/-- The polarised Weil Gram matrix of a finite family of windows: `Gᵢⱼ = (W(gᵢ+gⱼ) − W(gᵢ) − W(gⱼ))/2`. -/
noncomputable def weilGram {m : ℕ} (x : ℝ) (g : Fin m → ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (weilForm x (g i + g j) - weilForm x (g i) - weilForm x (g j)) / 2

/-- On a family of photon-orthogonal windows the Weil form is the quadratic form of the sealed `gram` matrix
(`weilForm_combo_all` with the pole term killed). -/
theorem weilForm_combo_pf {m : ℕ} {x : ℝ} {g : Fin m → ℝ → ℝ} (hg : ∀ i, IsWindow x (g i))
    (hM : ∀ i, poleMoment (g i) = 0) (y : ℝ) (v : Fin m → ℝ) :
    weilForm y (combo g v) = v ⬝ᵥ (gram y g *ᵥ v) := by
  rw [weilForm_combo_all hg y v]
  have : poleVec g ⬝ᵥ v = 0 := by
    exact Finset.sum_eq_zero fun i _ => by simp [poleVec, hM i]
  rw [this]; ring

/-- The polarised Weil Gram matrix is the symmetrisation of `gram` on photon-orthogonal windows. -/
theorem weilGram_eq {m : ℕ} {x : ℝ} {g : Fin m → ℝ → ℝ} (hg : ∀ i, IsWindow x (g i))
    (hM : ∀ i, poleMoment (g i) = 0) (i j : Fin m) :
    weilGram x g i j = (gram x g i j + gram x g j i) / 2 := by
  have e1 : ∀ k, combo g (Pi.single k 1) = g k := fun k => by
    funext t
    simp [combo, Pi.single_apply]
  have e2 : combo g (Pi.single i 1 + Pi.single j 1) = g i + g j := by
    funext t
    simp [combo, Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul]
  have h1 := weilForm_combo_pf hg hM x (Pi.single i 1 + Pi.single j 1)
  have h2 := weilForm_combo_pf hg hM x (Pi.single i 1)
  have h3 := weilForm_combo_pf hg hM x (Pi.single j 1)
  rw [e2] at h1
  rw [e1] at h2 h3
  unfold weilGram
  rw [h1, h2, h3]
  simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring

/-- `weilForm x (sum v_i g_i) = v^T G v` for the polarised Weil Gram matrix `G`, on photon-orthogonal windows. -/
theorem weilForm_combo_eq_weilGram {m : ℕ} {x : ℝ} {g : Fin m → ℝ → ℝ} (hg : ∀ i, IsWindow x (g i))
    (hM : ∀ i, poleMoment (g i) = 0) (v : Fin m → ℝ) :
    weilForm x (combo g v) = v ⬝ᵥ (weilGram x g *ᵥ v) := by
  rw [weilForm_combo_pf hg hM x v]
  have hG : weilGram x g = (1 / 2 : ℝ) • (gram x g + (gram x g)ᵀ) := by
    ext i j
    simp [weilGram_eq hg hM, Matrix.transpose_apply]
    ring
  rw [hG, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
  have : v ⬝ᵥ ((gram x g)ᵀ *ᵥ v) = v ⬝ᵥ (gram x g *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [this]
  simp only [smul_eq_mul]
  ring

/-- **Rank obstruction, matrix form.** If the polarised Weil Gram matrix `weilGram x g` of `m` photon-orthogonal windows of
level `x` is positive definite (`Matrix.PosDef`) and `N x` is finite-dimensional, then `m + 1 <= dim N x`. -/
theorem rank_obstruction_gram (R : HodgeRealisation) {x : ℝ} (hx : 1 < x) [FiniteDimensional ℝ (R.N x)]
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, IsWindow x (g i)) (hM : ∀ i, poleMoment (g i) = 0)
    (hG : (weilGram x g).PosDef) :
    m + 1 ≤ Module.finrank ℝ (R.N x) := by
  apply rank_obstruction R hx g hg hM
  intro v hv
  rw [weilForm_combo_eq_weilGram hg hM]
  have := (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hv
  simpa using this

/-- **Rank obstruction for the rank-10 lattice `U (+) E8(-1)`.** If `N x` is linearly isomorphic to `(Fin 2 (+) Fin 8) -> R`
(the underlying space of the lattice in `E8Hodge.lean`; `lattice_hodgeHyp` there shows that lattice itself satisfies the
Hodge hypothesis with `H = e + f`), then no more than `9` photon-orthogonal windows of one level can have a positive-definite
polarised Weil Gram matrix. Only the dimension 10 is used, not the E8 Gram form. -/
theorem rank_obstruction_lattice (R : HodgeRealisation) {x : ℝ} (hx : 1 < x)
    (e : R.N x ≃ₗ[ℝ] ((Fin 2 ⊕ Fin 8) → ℝ))
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, IsWindow x (g i)) (hM : ∀ i, poleMoment (g i) = 0)
    (hG : (weilGram x g).PosDef) : m ≤ 9 := by
  have : FiniteDimensional ℝ (R.N x) := LinearEquiv.finiteDimensional e.symm
  have h := rank_obstruction_gram R hx g hg hM hG
  rw [e.finrank_eq] at h
  simp at h
  omega

end Rank

/-! ## The converse: RH gives a realisation -/

section Converse

open MeasureTheory RH.ConnectWeil Matrix

/-- `0` is a window. -/
theorem isWindow_zero (x : ℝ) : IsWindow x (0 : ℝ → ℝ) where
  smooth := contDiff_const
  even := fun _ => rfl
  support := fun _ _ => rfl

/-- Windows of one level are closed under addition. -/
theorem isWindow_add {x : ℝ} {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow x h) : IsWindow x (f + h) where
  smooth := hf.smooth.add hh.smooth
  even := fun w => by simp [hf.even, hh.even]
  support := fun w hw => by simp [hf.support w hw, hh.support w hw]

/-- Windows of one level are closed under scalar multiplication. -/
theorem isWindow_smul {x : ℝ} (a : ℝ) {f : ℝ → ℝ} (hf : IsWindow x f) : IsWindow x (a • f) where
  smooth := hf.smooth.const_smul a
  even := fun w => by simp [hf.even]
  support := fun w hw => by simp [hf.support w hw]

/-- `poleMoment` is additive on windows of one level. -/
theorem poleMoment_add {x : ℝ} {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow x h) :
    poleMoment (f + h) = poleMoment f + poleMoment h := by
  unfold poleMoment
  rw [← integral_add (integrable_poleIntegrand hf) (integrable_poleIntegrand hh)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp [add_mul])

/-- `poleMoment` is homogeneous. -/
theorem poleMoment_smul (a : ℝ) (f : ℝ → ℝ) : poleMoment (a • f) = a * poleMoment f := by
  unfold poleMoment
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp [mul_assoc])

/-- `poleMoment 0 = 0`. -/
theorem poleMoment_zero : poleMoment (0 : ℝ → ℝ) = 0 := by simp [poleMoment]

/-- `weilForm x 0 = 0`. -/
theorem weilForm_zero (x : ℝ) : weilForm x (0 : ℝ → ℝ) = 0 := by
  simp [weilForm, poleMoment, cosTransform, primeComb, autocorr]

/-- The photon-free windows at level `x` (`IsWindow x g`, `poleMoment g = 0`): a real vector space. -/
def PF (x : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | IsWindow x g ∧ poleMoment g = 0}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨isWindow_add h1 h3, by rw [poleMoment_add h1 h3, h2, h4, add_zero]⟩
  zero_mem' := ⟨isWindow_zero x, poleMoment_zero⟩
  smul_mem' := fun a _ ⟨h1, h2⟩ => ⟨isWindow_smul a h1, by rw [poleMoment_smul, h2, mul_zero]⟩

/-- Membership in `PF x`. -/
theorem mem_PF {x : ℝ} {g : ℝ → ℝ} : g ∈ PF x ↔ IsWindow x g ∧ poleMoment g = 0 := Iff.rfl

/-- **Quadratic expansion along three photon-orthogonal windows** (from the sealed `weilForm_combo_all`):
`weilForm x (a f + b f' + c h)` is the explicit quadratic form in `(a, b, c)` with coefficients `gram x ![f, f', h]`. -/
theorem weilForm_three {x : ℝ} {f f' h : ℝ → ℝ} (hf : f ∈ PF x) (hf' : f' ∈ PF x) (hh : h ∈ PF x)
    (a b c : ℝ) :
    weilForm x (a • f + b • f' + c • h) =
      a * a * gram x ![f, f', h] 0 0 + a * b * gram x ![f, f', h] 0 1 + a * c * gram x ![f, f', h] 0 2
      + b * a * gram x ![f, f', h] 1 0 + b * b * gram x ![f, f', h] 1 1 + b * c * gram x ![f, f', h] 1 2
      + c * a * gram x ![f, f', h] 2 0 + c * b * gram x ![f, f', h] 2 1 + c * c * gram x ![f, f', h] 2 2 := by
  have hg : ∀ i, IsWindow x (![f, f', h] i) := by
    intro i; fin_cases i <;> simp [hf.1, hf'.1, hh.1]
  have hM : ∀ i, poleMoment (![f, f', h] i) = 0 := by
    intro i; fin_cases i <;> simp [hf.2, hf'.2, hh.2]
  have e : combo ![f, f', h] ![a, b, c] = a • f + b • f' + c • h := by
    funext t
    simp [combo, Fin.sum_univ_three]
  rw [← e, weilForm_combo_pf hg hM x ![a, b, c]]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- The polarisation of `weilForm x`: `(W(f+h) - W f - W h) / 2`. -/
noncomputable def polar (x : ℝ) (f h : ℝ → ℝ) : ℝ :=
  (weilForm x (f + h) - weilForm x f - weilForm x h) / 2

/-- The polarisation is symmetric. -/
theorem polar_comm (x : ℝ) (f h : ℝ → ℝ) : polar x f h = polar x h f := by
  unfold polar; rw [add_comm f h]; ring

/-- `polar x f 0 = 0`. -/
theorem polar_zero_right (x : ℝ) (f : ℝ → ℝ) : polar x f 0 = 0 := by
  simp [polar, weilForm_zero]

/-- The polarisation is additive in the first slot on `PF x`. -/
theorem polar_add_left {x : ℝ} {f f' h : ℝ → ℝ} (hf : f ∈ PF x) (hf' : f' ∈ PF x) (hh : h ∈ PF x) :
    polar x (f + f') h = polar x f h + polar x f' h := by
  have k1 := weilForm_three hf hf' hh 1 1 1
  have k2 := weilForm_three hf hf' hh 1 1 0
  have k3 := weilForm_three hf hf' hh 1 0 1
  have k4 := weilForm_three hf hf' hh 0 1 1
  have k5 := weilForm_three hf hf' hh 1 0 0
  have k6 := weilForm_three hf hf' hh 0 1 0
  have k7 := weilForm_three hf hf' hh 0 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at k1 k2 k3 k4 k5 k6 k7
  unfold polar
  rw [add_assoc] at k1
  rw [← add_assoc] at k1
  linarith

/-- The polarisation is homogeneous in the first slot on `PF x`. -/
theorem polar_smul_left {x : ℝ} {f h : ℝ → ℝ} (hf : f ∈ PF x) (hh : h ∈ PF x) (a : ℝ) :
    polar x (a • f) h = a * polar x f h := by
  have k1 := weilForm_three hf hh hh a 0 1
  have k2 := weilForm_three hf hh hh a 0 0
  have k3 := weilForm_three hf hh hh 1 0 0
  have k4 := weilForm_three hf hh hh 0 0 1
  have k5 := weilForm_three hf hh hh 1 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at k1 k2 k3 k4 k5
  unfold polar
  rw [k1, k2, k3, k4, k5]
  ring

/-- The polarisation of the Weil form recovers the Weil form on the diagonal of `PF x`. -/
theorem polar_self {x : ℝ} {f : ℝ → ℝ} (hf : f ∈ PF x) : polar x f f = weilForm x f := by
  have k1 := weilForm_three hf hf hf 2 0 0
  have k2 := weilForm_three hf hf hf 1 0 0
  simp only [one_smul, zero_smul, add_zero] at k1 k2
  have e : f + f = (2 : ℝ) • f := by rw [two_smul]
  unfold polar
  rw [e]
  linarith

/-- Additive in the second slot on `PF x`. -/
theorem polar_add_right {x : ℝ} {f h h' : ℝ → ℝ} (hf : f ∈ PF x) (hh : h ∈ PF x) (hh' : h' ∈ PF x) :
    polar x f (h + h') = polar x f h + polar x f h' := by
  rw [polar_comm x f, polar_comm x f h, polar_comm x f h', polar_add_left hh hh' hf]

/-- Homogeneous in the second slot on `PF x`. -/
theorem polar_smul_right {x : ℝ} {f h : ℝ → ℝ} (hf : f ∈ PF x) (hh : h ∈ PF x) (a : ℝ) :
    polar x f (a • h) = a * polar x f h := by
  rw [polar_comm x f, polar_comm x f h, polar_smul_left hh hf]

/-- A chosen linear projection of all functions onto the photon-free windows, the identity on them. -/
noncomputable def projPF (x : ℝ) : (ℝ → ℝ) →ₗ[ℝ] PF x :=
  Submodule.projectionOnto (PF x) (Classical.choose (Submodule.exists_isCompl (PF x)))
    (Classical.choose_spec (Submodule.exists_isCompl (PF x)))

/-- `projPF x` is the identity on `PF x`. -/
theorem projPF_apply {x : ℝ} {g : ℝ → ℝ} (hg : g ∈ PF x) : ((projPF x g : PF x) : ℝ → ℝ) = g := by
  have := Submodule.projectionOnto_apply_left
    (Classical.choose_spec (Submodule.exists_isCompl (PF x))) ⟨g, hg⟩
  exact congrArg Subtype.val this

/-- **RH gives a Hodge realisation** (the converse of `rh_of_hodgeRealisation`). `N x = PF x x R`,
`B ((f, a), (h, b)) = -polar x f h + a b`, `H = (0, 1)`, `U x = inl o projPF x`. The Hodge hypothesis for `(B, H)` is exactly the
photon-free positivity that RH gives (sealed hub). This is abstract (a restatement of RH), not a natural construction. -/
noncomputable def hodgeRealisation_of_rh (hRH : _root_.RiemannHypothesis) : HodgeRealisation where
  N := fun x => PF x × ℝ
  B := fun x => LinearMap.mk₂ ℝ (fun p q : PF x × ℝ => -polar x p.1 q.1 + p.2 * q.2)
    (by
      intro a b c
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
      rw [polar_add_left a.1.2 b.1.2 c.1.2]; ring)
    (by
      intro k a c
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul]
      rw [polar_smul_left a.1.2 c.1.2]; ring)
    (by
      intro a b c
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
      rw [polar_add_right a.1.2 b.1.2 c.1.2]; ring)
    (by
      intro k a c
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul]
      rw [polar_smul_right a.1.2 c.1.2]; ring)
  H := fun _ => (0, 1)
  U := fun x => (LinearMap.inl ℝ _ _).comp (projPF x)
  symm := by
    intro x _ a b
    simp only [LinearMap.mk₂_apply]
    rw [polar_comm]; ring
  pos := by
    intro x _
    simp [LinearMap.mk₂_apply, polar_zero_right]
  hodge := by
    intro x hx D hD
    have pf := (RH.Hub.leaf_iff_photonFree).mp ((RH.Hub.leaf_iff_mathlibRH).mpr hRH)
    have ha : D.2 = 0 := by simpa [LinearMap.mk₂_apply, polar_zero_right] using hD
    simp only [LinearMap.mk₂_apply]
    rw [ha]
    have h1 := polar_self D.1.2
    have h2 := pf x hx _ D.1.2.1 D.1.2.2
    simp only [mul_zero, add_zero]
    linarith
  orth := by
    intro x _ g hg hM
    simp [LinearMap.mk₂_apply, polar_zero_right]
  weil_eq := by
    intro x hx g hg hM
    have hgP : g ∈ PF x := ⟨hg, hM⟩
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.mk₂_apply]
    rw [projPF_apply hgP, polar_self hgP]
    ring

/-- **RH is equivalent to the existence of a Hodge realisation.** -/
theorem rh_iff_nonempty_hodgeRealisation : _root_.RiemannHypothesis ↔ Nonempty HodgeRealisation :=
  ⟨fun h => ⟨hodgeRealisation_of_rh h⟩, fun ⟨R⟩ => rh_of_hodgeRealisation R⟩

end Converse

end RH.Plans.HodgeRealisation
