/-
`RH.GrossKeatingHeight` — what a Gross–Keating-type statement gives the height half of the Born–height door
(`RH.Thesis.BornHeight.Construction`, sealed `nonempty_construction_iff`).

* `GKType`: the shape of a Gross–Keating statement. Cycles meeting properly, indexed by `Idx`; at each `t` a finite set
  of primes where they meet; local multiplicities `loc p t ≥ 0`; a coefficient `eisCoeff t = Σ_p loc p t · log p` (the
  Fourier coefficient at `t` of the weight-2 Siegel–Eisenstein series, its central derivative in Kudla's form).
  `GKType.eisCoeff_nonneg` is the only sign it carries.
* `GKHeight G`, `GKHeight.toConstruction`, `riemannHypothesis_of_gkHeight`: a Born half and, on every pole-free
  window, the Weil form written as the Born square plus a nonnegative combination of `G`'s coefficients, wired through
  the sealed `RH.Thesis.BornHeight.riemannHypothesis_of_construction`. The Gross–Keating sign is used once, to take
  the square root of the height term.
* `nonempty_gkHeight_iff`: for every `G`, a `GKHeight G` exists iff RH. `gkSplit_noBorn_iff`: with no Born half and
  one positive coefficient, writing the Weil form as a nonnegative combination of `G`'s coefficients on every window
  is RH.
* `HeightHalf b`, `heightHalf_iff`, `riemannHypothesis_of_heightHalf`: for any Born half `b`, a height half
  completing it exists iff `‖b x g‖² ≤ weilForm x g` on every pole-free window. `heightHalf_zero_iff`,
  `heightHalf_zero_iff_rh`: with `b = 0` that is the sealed `WeilHodgeIndex`, so RH.
* `hyp`, `hyp_basis_nonneg`, `hyp_hodge`: nonnegative local intersection numbers with an indefinite form (the
  hyperbolic plane, the Hodge index signature `(1, 1)`).
* `pointCount_nonneg`, `eq_sqrt_of_castelnuovo_one`: the function-field model. Every fixed-point count is
  nonnegative for every eigenvalue `a ∈ [1, q]`; the Castelnuovo–Severi bound at `n = 1` forces `a = √q`.
-/
import Mathlib
import Theorems.Thm_RH_Thesis_BornHeight_riemannHypothesis_of_construction
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Paths_WeilHodge_rh_iff_weilHodgeIndex

namespace RH.GrossKeatingHeight

open RH.Thesis

/-! ## The Gross–Keating-type statement -/

/-- **A Gross–Keating-type statement.** Properly meeting cycles indexed by `Idx`; for each `t` a finite set `supp t`
of primes where they meet; local multiplicities `loc p t ≥ 0`; and the coefficient `eisCoeff t`, equal to
`Σ_{p ∈ supp t} loc p t · log p`. On the Born–height route it is the candidate source of the height half's sign. -/
structure GKType where
  Idx : Type
  supp : Idx → Finset ℕ
  supp_prime : ∀ t, ∀ p ∈ supp t, p.Prime
  loc : ℕ → Idx → ℝ
  loc_nonneg : ∀ p t, 0 ≤ loc p t
  eisCoeff : Idx → ℝ
  coeff_eq : ∀ t, eisCoeff t = ∑ p ∈ supp t, loc p t * Real.log p

/-- **Every coefficient of a Gross–Keating-type statement is nonnegative.** It is the sign of the height term in
`GKHeight.toConstruction`. -/
theorem GKType.eisCoeff_nonneg (G : GKType) (t : G.Idx) : 0 ≤ G.eisCoeff t := by
  rw [G.coeff_eq t]
  refine Finset.sum_nonneg fun p hp => mul_nonneg (G.loc_nonneg p t) ?_
  exact Real.log_nonneg (by exact_mod_cast (G.supp_prime t p hp).one_lt.le)

/-! ## The height half from Gross–Keating coefficients, through the Born–height door -/

/-- **A Gross–Keating height.** A Born half `bornVec` into a real inner product space and, on every window of zero
pole moment at every level `x > 1`, the Weil form equal to `‖bornVec x g‖²` plus a nonnegative combination of the
coefficients of `G` over a finite set of cycles. It is the Born–height construction with its height half taken from
`G`. -/
structure GKHeight (G : GKType) where
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  bornVec : ℝ → (ℝ → ℝ) → E
  cycles : ℝ → (ℝ → ℝ) → Finset G.Idx
  weight : ℝ → (ℝ → ℝ) → G.Idx → ℝ
  weight_nonneg : ∀ x g t, 0 ≤ weight x g t
  split : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = ‖bornVec x g‖ ^ 2 + ∑ t ∈ cycles x g, weight x g t * G.eisCoeff t

attribute [instance] GKHeight.nacg GKHeight.ips

/-- The height term of a window: `Σ_{t ∈ cycles x g} weight x g t · eisCoeff t`. -/
noncomputable def GKHeight.height {G : GKType} (H : GKHeight G) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ t ∈ H.cycles x g, H.weight x g t * G.eisCoeff t

/-- The height term is nonnegative, by the Gross–Keating sign and the nonnegative weights. -/
theorem GKHeight.height_nonneg {G : GKType} (H : GKHeight G) (x : ℝ) (g : ℝ → ℝ) : 0 ≤ H.height x g :=
  Finset.sum_nonneg fun t _ => mul_nonneg (H.weight_nonneg x g t) (G.eisCoeff_nonneg t)

/-- **The Born–height construction of a Gross–Keating height:** height space `ℝ`, height form `(y, z) ↦ y z`, height
vector `√(height term)`. -/
noncomputable def GKHeight.toConstruction {G : GKType} (H : GKHeight G) :
    RH.Thesis.BornHeight.Construction where
  E := H.E
  bornVec := H.bornVec
  F := ℝ
  heightForm := LinearMap.mul ℝ ℝ
  height_psd := fun y => by rw [LinearMap.mul_apply']; exact mul_self_nonneg y
  heightVec := fun x g => Real.sqrt (H.height x g)
  split := by
    intro x hx g hg hM
    rw [H.split x hx g hg hM, LinearMap.mul_apply', Real.mul_self_sqrt (H.height_nonneg x g)]
    rfl

/-- **Mathlib's `RiemannHypothesis` from a Gross–Keating height**, through the sealed Born–height door
`RH.Thesis.BornHeight.riemannHypothesis_of_construction`. -/
theorem riemannHypothesis_of_gkHeight {G : GKType} (H : GKHeight G) : _root_.RiemannHypothesis :=
  RH.Thesis.BornHeight.riemannHypothesis_of_construction H.toConstruction

/-- RH gives photon-free positivity, through the sealed hub. -/
theorem photonFree_of_rh (h : _root_.RiemannHypothesis) : RH.Thesis.PhotonFree.PhotonFreePositivity :=
  RH.Hub.leaf_iff_photonFree.mp (RH.Hub.leaf_iff_mathlibRH.mpr h)

/-- **A Gross–Keating height exists, for any `G`, exactly when RH holds.** The converse takes no cycles and the Born
half `√weilForm`. -/
theorem nonempty_gkHeight_iff (G : GKType) : Nonempty (GKHeight G) ↔ _root_.RiemannHypothesis := by
  refine ⟨fun ⟨H⟩ => riemannHypothesis_of_gkHeight H, fun h => ?_⟩
  have hpf := photonFree_of_rh h
  refine ⟨{ E := ℝ, bornVec := fun x g => Real.sqrt (max (weilForm x g) 0), cycles := fun _ _ => ∅,
            weight := fun _ _ _ => 0, weight_nonneg := fun _ _ _ => le_rfl, split := ?_ }⟩
  intro x hx g hg hM
  have h0 := hpf x hx g hg hM
  simp [max_eq_left h0, Real.sq_sqrt h0]

/-- **With no Born half, the Gross–Keating split is RH.** Given one positive coefficient of `G`: maps sending each
window to finitely many cycles with nonnegative weights, so that on every pole-free window the Weil form is the
weighted sum of their coefficients, exist if and only if RH holds. It is the Born–height route with the Born half
zero and the height half taken from `G`. -/
theorem gkSplit_noBorn_iff (G : GKType) {t₀ : G.Idx} (ht₀ : 0 < G.eisCoeff t₀) :
    (∃ (cycles : ℝ → (ℝ → ℝ) → Finset G.Idx) (weight : ℝ → (ℝ → ℝ) → G.Idx → ℝ),
      (∀ x g t, 0 ≤ weight x g t) ∧
      ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        weilForm x g = ∑ t ∈ cycles x g, weight x g t * G.eisCoeff t) ↔ _root_.RiemannHypothesis := by
  constructor
  · rintro ⟨cyc, w, hw, hs⟩
    exact riemannHypothesis_of_gkHeight
      { E := ℝ, bornVec := fun _ _ => 0, cycles := cyc, weight := w, weight_nonneg := hw,
        split := fun x hx g hg hM => by rw [hs x hx g hg hM]; simp }
  · intro h
    have hpf := photonFree_of_rh h
    refine ⟨fun _ _ => {t₀}, fun x g _ => max (weilForm x g) 0 / G.eisCoeff t₀,
      fun x g _ => div_nonneg (le_max_right _ _) ht₀.le, ?_⟩
    intro x hx g hg hM
    have h0 := hpf x hx g hg hM
    rw [Finset.sum_singleton]
    beta_reduce
    rw [max_eq_left h0, div_mul_cancel₀ _ ht₀.ne']

/-! ## The height half's whole job, given a Born half -/

/-- **A height half completing the Born half `b`:** a real inner product space `F`, a bilinear form `h` with
`h y y ≥ 0` for every `y`, and a vector map `v`, with `weilForm x g = ‖b x g‖² + h (v x g) (v x g)` on every window of
zero pole moment at every level `x > 1`. With `b` it is a Born–height construction. -/
def HeightHalf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℝ → (ℝ → ℝ) → E) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (h : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (v : ℝ → (ℝ → ℝ) → F), (∀ y, 0 ≤ h y y) ∧
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      weilForm x g = ‖b x g‖ ^ 2 + h (v x g) (v x g)

/-- **A height half exists exactly when the Born half never exceeds the Weil form:** `HeightHalf b` iff
`‖b x g‖² ≤ weilForm x g` on every window of zero pole moment at every level `x > 1`. This inequality is what the
height half has to deliver on the Born–height route. -/
theorem heightHalf_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℝ → (ℝ → ℝ) → E) :
    HeightHalf b ↔
      ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ‖b x g‖ ^ 2 ≤ weilForm x g := by
  constructor
  · rintro ⟨F, _, _, h, v, hpsd, hs⟩ x hx g hg hM
    rw [hs x hx g hg hM]
    linarith [hpsd (v x g)]
  · intro hle
    refine ⟨ℝ, inferInstance, inferInstance, LinearMap.mul ℝ ℝ,
      fun x g => Real.sqrt (max (weilForm x g - ‖b x g‖ ^ 2) 0), fun y => ?_, ?_⟩
    · rw [LinearMap.mul_apply']; exact mul_self_nonneg y
    · intro x hx g hg hM
      have h0 : 0 ≤ weilForm x g - ‖b x g‖ ^ 2 := sub_nonneg.mpr (hle x hx g hg hM)
      rw [LinearMap.mul_apply', Real.mul_self_sqrt (le_max_right _ _), max_eq_left h0]
      ring

/-- **Mathlib's `RiemannHypothesis` from any Born half with a height half**, through the sealed Born–height door. -/
theorem riemannHypothesis_of_heightHalf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℝ → (ℝ → ℝ) → E) (hb : HeightHalf b) : _root_.RiemannHypothesis := by
  obtain ⟨F, _, _, h, v, hpsd, hs⟩ := hb
  exact RH.Thesis.BornHeight.riemannHypothesis_of_construction
    { E := E, bornVec := b, F := F, heightForm := h, height_psd := hpsd, heightVec := v, split := hs }

/-- **With the Born half `0`, a height half is the Hodge index condition:** `HeightHalf 0 ↔ WeilHodgeIndex`. -/
theorem heightHalf_zero_iff :
    HeightHalf (fun (_ : ℝ) (_ : ℝ → ℝ) => (0 : ℝ)) ↔ RH.Paths.WeilHodge.WeilHodgeIndex := by
  rw [heightHalf_iff]
  unfold RH.Paths.WeilHodge.WeilHodgeIndex
  simp

/-- **With the Born half `0`, a height half is RH**, through the sealed `rh_iff_weilHodgeIndex`. -/
theorem heightHalf_zero_iff_rh :
    HeightHalf (fun (_ : ℝ) (_ : ℝ → ℝ) => (0 : ℝ)) ↔ _root_.RiemannHypothesis :=
  heightHalf_zero_iff.trans RH.Paths.WeilHodge.rh_iff_weilHodgeIndex.symm

/-! ## Local against global -/

/-- The hyperbolic plane's pairing `⟪(a, b), (c, d)⟫ = a d + b c`: two classes of square `0` meeting once (the two
rulings of `ℙ¹ × ℙ¹`). -/
def hyp (u v : ℝ × ℝ) : ℝ := u.1 * v.2 + u.2 * v.1

/-- The pairing's four values on the basis classes, `0, 1, 1, 0`, are nonnegative. -/
theorem hyp_basis_nonneg :
    0 ≤ hyp (1, 0) (1, 0) ∧ 0 ≤ hyp (1, 0) (0, 1) ∧ 0 ≤ hyp (0, 1) (1, 0) ∧ 0 ≤ hyp (0, 1) (0, 1) := by
  norm_num [hyp]

/-- **Nonnegative entries, indefinite form.** The class `(1, 1)` has square `2 > 0`; the class `(1, −1)` is orthogonal
to it and has square `−2 < 0`. This is the Hodge index shape (positive on the ample class, negative on its
orthogonal complement); `WeilHodgeIndex` asks for the same sign of `−weilForm` on the photon-orthogonal windows. -/
theorem hyp_hodge : 0 < hyp (1, 1) (1, 1) ∧ hyp (1, 1) (1, -1) = 0 ∧ hyp (1, -1) (1, -1) < 0 := by
  norm_num [hyp]

/-- **Every fixed-point count is nonnegative off the line.** For `1 ≤ a ≤ q`, the genus-one model with Frobenius
eigenvalues `a` and `q / a` (product `q`) has `N_n = q^n + 1 − a^n − (q / a)^n ≥ 0` at every `n`. -/
theorem pointCount_nonneg {q a : ℝ} (ha : 1 ≤ a) (haq : a ≤ q) (n : ℕ) :
    0 ≤ q ^ n + 1 - a ^ n - (q / a) ^ n := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 ≤ q / a := by rw [le_div_iff₀ ha0]; linarith
  have hprod : a ^ n * (q / a) ^ n = q ^ n := by rw [← mul_pow, mul_div_cancel₀ q ha0.ne']
  have e : q ^ n + 1 - a ^ n - (q / a) ^ n = (a ^ n - 1) * ((q / a) ^ n - 1) := by
    rw [← hprod]; ring
  rw [e]
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ ha)) (sub_nonneg.mpr (one_le_pow₀ h1))

/-- **The Castelnuovo–Severi bound at `n = 1` is the line.** For `q > 0` and `a > 0`, `a + q / a ≤ 2 √q` forces
`a = √q`. -/
theorem eq_sqrt_of_castelnuovo_one {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (h : a + q / a ≤ 2 * Real.sqrt q) :
    a = Real.sqrt q := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hqa : q / a * a = q := div_mul_cancel₀ q ha.ne'
  have h2 : a * a + q ≤ 2 * Real.sqrt q * a := by
    have := mul_le_mul_of_nonneg_right h ha.le
    rw [add_mul, hqa] at this
    linarith
  have h3 : (a - Real.sqrt q) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have h4 : a - Real.sqrt q = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
  linarith

end RH.GrossKeatingHeight

#print axioms RH.GrossKeatingHeight.GKType.eisCoeff_nonneg
#print axioms RH.GrossKeatingHeight.GKHeight.height_nonneg
#print axioms RH.GrossKeatingHeight.GKHeight.toConstruction
#print axioms RH.GrossKeatingHeight.riemannHypothesis_of_gkHeight
#print axioms RH.GrossKeatingHeight.photonFree_of_rh
#print axioms RH.GrossKeatingHeight.nonempty_gkHeight_iff
#print axioms RH.GrossKeatingHeight.gkSplit_noBorn_iff
#print axioms RH.GrossKeatingHeight.heightHalf_iff
#print axioms RH.GrossKeatingHeight.riemannHypothesis_of_heightHalf
#print axioms RH.GrossKeatingHeight.heightHalf_zero_iff
#print axioms RH.GrossKeatingHeight.heightHalf_zero_iff_rh
#print axioms RH.GrossKeatingHeight.hyp_basis_nonneg
#print axioms RH.GrossKeatingHeight.hyp_hodge
#print axioms RH.GrossKeatingHeight.pointCount_nonneg
#print axioms RH.GrossKeatingHeight.eq_sqrt_of_castelnuovo_one
