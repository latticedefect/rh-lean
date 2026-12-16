import Vendor.Whole.Dec15.CdData.HeClass
import Vendor.Whole.Dec15.CdData.LocalDivision
import Vendor.Whole.Dec14.CdBalance.CdClassOne
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The class set of an order in a definite quaternion algebra is finite

For `ℍ[ℚ, a, b]` with `a, b < 0` and an order `Λ = span ℤ v₀`, the FLT tree's `ClassSet (finiteIdeleStabilizer Λ)` is
finite (`finite_classSet`). This is Minkowski's argument:

* **a short vector** (`exists_short_mem`): the real lattice of a class lattice `L` (in `ℝ⁴`, where `nrd` is the
  Euclidean norm, `sum_sq_realEmb`) has covolume `c`; the cube of side `2c^{1/4}` has volume `2⁴c`, so by Minkowski's
  convex body theorem `L` has `γ ≠ 0` with `nrd γ ≤ 4√c`;
* **a bounded overlattice** (`exists_overlattice`): then `γΛ ⊆ L` has index `[L : γΛ] = nrd(γ)²·covol(Λ)/c ≤
  16·covol(Λ)`, a constant `K₀`, so `K·L ⊆ γΛ` for `K = ⌊K₀⌋!`, and `γ⁻¹L`, a lattice of the same class, lies between `Λ`
  and `K⁻¹Λ`;
* **finitely many such lattices** (`finite_overlattices`): a lattice between `Λ` and `K⁻¹Λ` is determined by which of
  the `K⁴` points `Σ (cᵢ/K) v₀ᵢ` it contains.

This removes the finiteness hypothesis on the class set from the Čerednik–Drinfeld shtuka at every definite order.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra IsDedekindDomain NumberField RH.CdBalance
open scoped Quaternion Pointwise TensorProduct

namespace RH.CdData

section Overlattices

variable {a b : ℚ}

/-- `y = Σ qᵢ v₀ᵢ + Σ (rᵢ/K) v₀ᵢ` when `K y = Σ nᵢ v₀ᵢ`, `nᵢ = K qᵢ + rᵢ`. -/
theorem eq_add_of_natCast_smul_eq (v₀ : Fin 4 → ℍ[ℚ, a, b]) (K : ℕ) (hK : 0 < K) (y : ℍ[ℚ, a, b])
    (n : Fin 4 → ℤ) (hn : ∑ i, n i • v₀ i = (K : ℚ) • y) :
    y = ∑ i, (n i / (K : ℤ)) • v₀ i + ∑ i, (((n i % (K : ℤ)).toNat : ℚ) / K) • v₀ i := by
  have hK0 : (K : ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hy : y = (K : ℚ)⁻¹ • ∑ i, n i • v₀ i := by
    rw [hn, smul_smul, inv_mul_cancel₀ hK0, one_smul]
  rw [hy, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmod : (0 : ℤ) ≤ n i % (K : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hK.ne')
  have hdec : ((n i : ℤ) : ℚ) = (K : ℚ) * ((n i / (K : ℤ) : ℤ) : ℚ) + (((n i % (K : ℤ)).toNat : ℕ) : ℚ) := by
    have h1 := Int.mul_ediv_add_emod (n i) (K : ℤ)
    have h2 : (((n i % (K : ℤ)).toNat : ℕ) : ℤ) = n i % (K : ℤ) := Int.toNat_of_nonneg hmod
    have h3 : ((((n i % (K : ℤ)).toNat : ℕ) : ℤ) : ℚ) = (((n i % (K : ℤ)).toNat : ℕ) : ℚ) := by push_cast; ring
    rw [← h3, h2]
    exact_mod_cast h1.symm
  rw [← Int.cast_smul_eq_zsmul ℚ (n i), ← Int.cast_smul_eq_zsmul ℚ (n i / (K : ℤ)), smul_smul, hdec,
    mul_add, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul, add_smul, div_eq_inv_mul]

/-- **Finitely many lattices between `Λ` and `K⁻¹Λ`**: such a lattice is determined by which of the points
`Σ (cᵢ/K) v₀ᵢ`, `c ∈ (Fin K)⁴`, it contains. -/
theorem finite_overlattices (v₀ : Fin 4 → ℍ[ℚ, a, b]) (K : ℕ) (hK : 0 < K) :
    {L' : Submodule ℤ ℍ[ℚ, a, b] | Submodule.span ℤ (Set.range v₀) ≤ L' ∧
      ∀ y ∈ L', (K : ℚ) • y ∈ Submodule.span ℤ (Set.range v₀)}.Finite := by
  classical
  let t : (Fin 4 → Fin K) → ℍ[ℚ, a, b] := fun c => ∑ i, (((c i : ℕ) : ℚ) / K) • v₀ i
  let code : Submodule ℤ ℍ[ℚ, a, b] → Set (Fin 4 → Fin K) := fun L' => {c | t c ∈ L'}
  -- one inclusion, from equal codes
  have key : ∀ L₁ L₂ : Submodule ℤ ℍ[ℚ, a, b],
      (Submodule.span ℤ (Set.range v₀) ≤ L₁ ∧ ∀ y ∈ L₁, (K : ℚ) • y ∈ Submodule.span ℤ (Set.range v₀)) →
      Submodule.span ℤ (Set.range v₀) ≤ L₂ → code L₁ = code L₂ → L₁ ≤ L₂ := by
    intro L₁ L₂ ⟨h₁, hK₁⟩ h₂ hc y hy
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hK₁ y hy)
    have hdec := eq_add_of_natCast_smul_eq v₀ K hK y n hn
    have hq : ∀ L : Submodule ℤ ℍ[ℚ, a, b], Submodule.span ℤ (Set.range v₀) ≤ L →
        ∑ i, (n i / (K : ℤ)) • v₀ i ∈ L := fun L hL =>
      hL (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    let c : Fin 4 → Fin K := fun i => ⟨(n i % (K : ℤ)).toNat, by
      have hmod : n i % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hK)
      omega⟩
    have htc : t c = ∑ i, (((n i % (K : ℤ)).toNat : ℚ) / K) • v₀ i := rfl
    have hc₁ : c ∈ code L₁ := by
      show t c ∈ L₁
      have : t c = y - ∑ i, (n i / (K : ℤ)) • v₀ i := by
        rw [htc]
        conv_rhs => rw [hdec]
        abel
      rw [this]
      exact sub_mem hy (hq L₁ h₁)
    rw [hc] at hc₁
    have hc₂ : t c ∈ L₂ := hc₁
    rw [hdec, ← htc]
    exact add_mem (hq L₂ h₂) hc₂
  refine Set.Finite.of_finite_image (f := code) (Set.toFinite _) ?_
  intro L₁ h₁ L₂ h₂ hc
  exact le_antisymm (key L₁ L₂ h₁ h₂.1 hc) (key L₂ L₁ h₂ h₁.1 hc.symm)

end Overlattices

section Real

variable {a b : ℚ}

/-- On a definite algebra the real embedding is injective. -/
theorem realEmb_injective (ha : a < 0) (hb : b < 0) : Function.Injective (realEmbHom (a := a) (b := b)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have h1 := sum_sq_realEmb ha hb x
  have h2 : realEmb x = 0 := hx
  rw [h2] at h1
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h1
  have h3 := nrd_pos_of_ne_zero ha hb hx0
  have h4 : ((nrd x : ℚ) : ℝ) = 0 := h1.symm
  exact h3.ne' (by exact_mod_cast h4)

/-- **The real lattice** of a `ℤ`-submodule of `ℍ[ℚ, a, b]`: its image in `ℝ⁴`. -/
def realLattice (L : Submodule ℤ ℍ[ℚ, a, b]) : Submodule ℤ (Fin 4 → ℝ) :=
  L.map (realEmbHom (a := a) (b := b)).toIntLinearMap

theorem realEmb_mem_realLattice_iff (ha : a < 0) (hb : b < 0) (L : Submodule ℤ ℍ[ℚ, a, b]) (y : ℍ[ℚ, a, b]) :
    realEmb y ∈ realLattice L ↔ y ∈ L := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    have : z = y := realEmb_injective ha hb hzy
    rwa [← this]
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- The real lattice of `span ℤ v` is the span of `realEmb ∘ v`. -/
theorem realLattice_span (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) :
    realLattice (Submodule.span ℤ (Set.range v)) = Submodule.span ℤ (Set.range (realBasis ha hb v hv)) := by
  rw [realLattice, Submodule.map_span, range_realBasis, ← Set.range_comp]
  rfl

theorem realEmb_smul (q : ℚ) (x : ℍ[ℚ, a, b]) : realEmb (q • x) = (q : ℝ) • realEmb x := by
  funext j
  simp only [realEmb, map_smul, Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul, Pi.smul_apply]
  ring

/-- `x ∈ span ℤ u` gives `c • x ∈ span ℤ (c • u)`. -/
theorem smul_mem_span_smul (u : Fin 4 → (Fin 4 → ℝ)) (c : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ Submodule.span ℤ (Set.range u)) : c • x ∈ Submodule.span ℤ (Set.range fun i => c • u i) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | smul n y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ n hy

/-- **Discreteness of a sandwiched lattice**: if `N L ⊆ span v₀`, the real lattice of `L` is discrete. -/
theorem discreteTopology_realLattice (ha : a < 0) (hb : b < 0) (v₀ : Fin 4 → ℍ[ℚ, a, b])
    (hv₀ : (coordMatrix v₀).det ≠ 0) (L : Submodule ℤ ℍ[ℚ, a, b]) (N : ℕ) (hN : N ≠ 0)
    (hNL : ∀ y ∈ L, (N : ℚ) • y ∈ Submodule.span ℤ (Set.range v₀)) :
    DiscreteTopology (realLattice L) := by
  have hN' : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hN)
  let sb := (realBasis ha hb v₀ hv₀).isUnitSMul (w := fun _ : Fin 4 => (N : ℝ)⁻¹)
    (fun _ => isUnit_iff_ne_zero.mpr hN')
  have hsub : (realLattice L : Set (Fin 4 → ℝ)) ⊆ (Submodule.span ℤ (Set.range sb) : Set (Fin 4 → ℝ)) := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := realEmb_mem_span v₀ (hNL y hy)
    have h2 := smul_mem_span_smul (fun i => realEmb (v₀ i)) (N : ℝ)⁻¹ h1
    have h3 : (N : ℝ)⁻¹ • realEmb ((N : ℚ) • y) = realEmb y := by
      rw [realEmb_smul, smul_smul, Rat.cast_natCast, inv_mul_cancel₀ (by exact_mod_cast hN), one_smul]
    have h4 : (Set.range fun i => (N : ℝ)⁻¹ • realEmb (v₀ i)) = Set.range sb := by
      congr 1
      funext i
      rw [Module.Basis.isUnitSMul_apply, realBasis_apply]
    rw [h3, h4] at h2
    exact h2
  exact DiscreteTopology.of_subset (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range sb))) hsub

/-- **Spanning of a sandwiched lattice**: if `M v₀ᵢ ∈ L`, the real lattice of `L` spans `ℝ⁴`. -/
theorem isZLattice_realLattice (ha : a < 0) (hb : b < 0) (v₀ : Fin 4 → ℍ[ℚ, a, b])
    (hv₀ : (coordMatrix v₀).det ≠ 0) (L : Submodule ℤ ℍ[ℚ, a, b]) (M : ℕ) (hM : M ≠ 0)
    (hML : ∀ i, (M : ℚ) • v₀ i ∈ L) [DiscreteTopology (realLattice L)] : IsZLattice ℝ (realLattice L) := by
  refine ⟨eq_top_iff.mpr ?_⟩
  rw [← (realBasis ha hb v₀ hv₀).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h1 : realEmb ((M : ℚ) • v₀ i) ∈ realLattice L := ⟨_, hML i, rfl⟩
  have h2 : realBasis ha hb v₀ hv₀ i = (M : ℝ)⁻¹ • realEmb ((M : ℚ) • v₀ i) := by
    rw [realBasis_apply, realEmb_smul, smul_smul, Rat.cast_natCast, inv_mul_cancel₀ (by exact_mod_cast hM),
      one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

/-- **Minkowski's short vector.** If the real lattice of `L` is a discrete spanning lattice of covolume `c`, then `L` has
`γ ≠ 0` with `nrd γ ≤ 4√c`: the cube `[−r, r]⁴`, `r = c^{1/4}`, has volume `2⁴c`. -/
theorem exists_short_mem (ha : a < 0) (hb : b < 0) (L : Submodule ℤ ℍ[ℚ, a, b])
    [DiscreteTopology (realLattice L)] [IsZLattice ℝ (realLattice L)] :
    ∃ γ ∈ L, γ ≠ 0 ∧ ((nrd γ : ℚ) : ℝ) ≤ 4 * Real.sqrt (ZLattice.covolume (realLattice L)) := by
  classical
  set c := ZLattice.covolume (realLattice L) with hc
  have hc0 : 0 < c := ZLattice.covolume_pos _ _
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (realLattice L)) = 4 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ (realLattice L), Module.finrank_fin_fun]
  let bz := (Module.Free.chooseBasis ℤ (realLattice L)).reindex (Fintype.equivFinOfCardEq hcard)
  let bR := bz.ofZLatticeBasis ℝ (realLattice L)
  have hspan : Submodule.span ℤ (Set.range bR) = realLattice L :=
    Module.Basis.ofZLatticeBasis_span ℝ (realLattice L) bz
  have fund : MeasureTheory.IsAddFundamentalDomain (realLattice L).toAddSubgroup (ZSpan.fundamentalDomain bR)
      MeasureTheory.volume := by
    have h := ZSpan.isAddFundamentalDomain' bR MeasureTheory.volume
    rwa [hspan] at h
  have hcdet : c = |(Matrix.of fun i => bR i).det| := by
    rw [hc, ← hspan, covolume_span]
  have hvolF : MeasureTheory.volume (ZSpan.fundamentalDomain bR) = ENNReal.ofReal c := by
    rw [ZSpan.volume_fundamentalDomain, hcdet]
  set r := Real.sqrt (Real.sqrt c) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Real.sqrt c := Real.sq_sqrt (Real.sqrt_nonneg c)
  have hr4 : r ^ 4 = c := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2, Real.sq_sqrt hc0.le]
  have : DiscreteTopology (realLattice L).toAddSubgroup := ‹DiscreteTopology (realLattice L)›
  have hcount : Countable (realLattice L) := Countable.of_equiv _ bz.equivFun.toEquiv.symm
  have : Countable (realLattice L).toAddSubgroup := hcount
  obtain ⟨x, hx0, hxs⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure fund
    (s := Metric.closedBall (0 : Fin 4 → ℝ) r)
    (fun y hy => by rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff])
    (convex_closedBall 0 r) (isCompact_closedBall 0 r) (by
      rw [hvolF, Real.volume_pi_closedBall 0 hr0, Fintype.card_fin, Module.finrank_fin_fun,
        show (2 * r) ^ 4 = c * 2 ^ 4 by rw [mul_pow, hr4]; ring,
        ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat])
  obtain ⟨γ, hγL, hγx⟩ := (Submodule.mem_map).mp x.2
  have hγx' : realEmb γ = (x : Fin 4 → ℝ) := hγx
  refine ⟨γ, hγL, ?_, ?_⟩
  · rintro rfl
    apply hx0
    apply Subtype.ext
    rw [← hγx']
    exact map_zero realEmbHom
  · rw [← sum_sq_realEmb ha hb γ, hγx']
    have hle : ∀ j, (x : Fin 4 → ℝ) j ^ 2 ≤ r ^ 2 := by
      intro j
      have h1 : ‖(x : Fin 4 → ℝ) j‖ ≤ r :=
        (norm_le_pi_norm (x : Fin 4 → ℝ) j).trans (mem_closedBall_zero_iff.mp hxs)
      rw [Real.norm_eq_abs] at h1
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc ∑ j, (x : Fin 4 → ℝ) j ^ 2 ≤ ∑ _j : Fin 4, r ^ 2 := Finset.sum_le_sum fun j _ => hle j
      _ = 4 * Real.sqrt c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr2]
        norm_num

/-- The constant `K = ⌊16·covol(Λ)⌋!` of the order `Λ = span ℤ v₀`. -/
def classBound (ha : a < 0) (hb : b < 0) (v₀ : Fin 4 → ℍ[ℚ, a, b]) (hv₀ : (coordMatrix v₀).det ≠ 0) : ℕ :=
  (⌊16 * ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb v₀ hv₀)))⌋₊).factorial

theorem classBound_pos (ha : a < 0) (hb : b < 0) (v₀ : Fin 4 → ℍ[ℚ, a, b]) (hv₀ : (coordMatrix v₀).det ≠ 0) :
    0 < classBound ha hb v₀ hv₀ := Nat.factorial_pos _

/-- `span ℤ (γ v₀) = γ · span ℤ v₀`. -/
theorem exists_mul_eq_of_mem_span_mulLeft (v₀ : Fin 4 → ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b]) {z : ℍ[ℚ, a, b]}
    (hz : z ∈ Submodule.span ℤ (Set.range fun i => γ * v₀ i)) :
    ∃ μ ∈ Submodule.span ℤ (Set.range v₀), z = γ * μ := by
  have h : Submodule.span ℤ (Set.range fun i => γ * v₀ i) =
      (Submodule.span ℤ (Set.range v₀)).map (LinearMap.mulLeft ℤ γ) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h] at hz
  obtain ⟨μ, hμ, rfl⟩ := hz
  exact ⟨μ, hμ, rfl⟩

/-- **The index bound.** If the real lattice of `L` is discrete and spanning and `L · v₀ ⊆ L`, then `L` has `γ ≠ 0` with
`K L ⊆ γ · span ℤ v₀`, `K = classBound`: `[L : γΛ] = nrd(γ)²·covol(Λ)/covol(L) ≤ 16·covol(Λ)` by Minkowski. -/
theorem exists_mul_mem_span (ha : a < 0) (hb : b < 0) (v₀ : Fin 4 → ℍ[ℚ, a, b]) (hv₀ : (coordMatrix v₀).det ≠ 0)
    (L : Submodule ℤ ℍ[ℚ, a, b]) [DiscreteTopology (realLattice L)] [IsZLattice ℝ (realLattice L)]
    (hLΛ : ∀ γ ∈ L, ∀ i, γ * v₀ i ∈ L) :
    ∃ γ ∈ L, γ ≠ 0 ∧ ∀ z ∈ L,
      (classBound ha hb v₀ hv₀ : ℚ) • z ∈ Submodule.span ℤ (Set.range fun i => γ * v₀ i) := by
  obtain ⟨γ, hγL, hγ0, hγn⟩ := exists_short_mem ha hb L
  refine ⟨γ, hγL, hγ0, ?_⟩
  have hnrd0 : 0 < nrd γ := nrd_pos_of_ne_zero ha hb hγ0
  have hvγ := det_coordMatrix_mulLeft_ne_zero v₀ hv₀ γ hnrd0.ne'
  have hGL : Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v₀ i) hvγ)) ≤ realLattice L := by
    rw [Submodule.span_le, range_realBasis]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hLΛ γ hγL i, rfl⟩
  have hidx := ZLattice.covolume_div_covolume_eq_relIndex _ _ hGL
  rw [covolume_realBasis_mulLeft ha hb v₀ γ hv₀ hvγ] at hidx
  set m := (Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v₀ i) hvγ))).toAddSubgroup.relIndex
    (realLattice L).toAddSubgroup with hmdef
  set c := ZLattice.covolume (realLattice L) with hcdef
  set C₀ := ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb v₀ hv₀))) with hC₀def
  have hc0 : 0 < c := ZLattice.covolume_pos _ _
  have hC0 : 0 < C₀ := ZLattice.covolume_pos _ _
  have hn0 : (0 : ℝ) < ((nrd γ : ℚ) : ℝ) := by exact_mod_cast hnrd0
  have hn2 : ((nrd γ : ℚ) : ℝ) ^ 2 ≤ 16 * c := by
    have h1 : ((nrd γ : ℚ) : ℝ) ^ 2 ≤ (4 * Real.sqrt c) ^ 2 := pow_le_pow_left₀ hn0.le hγn 2
    rwa [mul_pow, Real.sq_sqrt hc0.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at h1
  have hm_le : (m : ℝ) ≤ 16 * C₀ := by
    rw [← hidx, div_le_iff₀ hc0]
    nlinarith
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, div_eq_zero_iff] at hidx
    rcases hidx with h | h
    · exact (mul_pos (pow_pos hn0 2) hC0).ne' h
    · exact hc0.ne' h
  have hmK : m ∣ classBound ha hb v₀ hv₀ :=
    Nat.dvd_factorial (Nat.pos_of_ne_zero hm0) (Nat.le_floor hm_le)
  intro z hz
  have hmz : m • realEmb z ∈ Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v₀ i) hvγ)) := by
    have h := AddSubgroup.nsmul_index_mem
      ((Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v₀ i) hvγ))).toAddSubgroup.addSubgroupOf
        (realLattice L).toAddSubgroup) (⟨realEmb z, ⟨z, hz, rfl⟩⟩ : (realLattice L).toAddSubgroup)
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at h
    exact h
  obtain ⟨k, hk⟩ := hmK
  have hKz : realEmb ((classBound ha hb v₀ hv₀ : ℚ) • z) ∈
      Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v₀ i) hvγ)) := by
    rw [realEmb_smul, Rat.cast_natCast, Nat.cast_smul_eq_nsmul, hk, mul_nsmul]
    exact nsmul_mem hmz k
  rw [← realLattice_span ha hb _ hvγ] at hKz
  exact (realEmb_mem_realLattice_iff ha hb _ _).mp hKz

end Real

section Classes

open P2MW.S_CerednikDrinfeld_exists_kernelIdealSet_eq_star_smul_ofFiniteIdele.CerednikDrinfeld.KernelIdealClasses
  (mul_mem_ofFiniteIdele)

variable {a b : ℚ}

/-- **A bounded overlattice in every class.** For an order `Λ = span ℤ v₀` of a definite algebra and every finite idele
`x`, some `g ∈ B×` moves the class lattice `L_x` to `L_{gx} = g L_x` with `Λ ⊆ g L_x` and `K·g L_x ⊆ Λ`. -/
theorem exists_overlattice (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (v₀ : Fin 4 → ℍ[ℚ, a, b]) (hv₀Λ : Submodule.span ℤ (Set.range v₀) = Λ) (hv₀ : (coordMatrix v₀).det ≠ 0)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ∃ g : (ℍ[ℚ, a, b])ˣ,
      Λ ≤ Submodule.ofFiniteIdele Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] g * x) ∧
      ∀ y ∈ Submodule.ofFiniteIdele Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] g * x),
        (classBound ha hb v₀ hv₀ : ℚ) • y ∈ Λ := by
  set L := Submodule.ofFiniteIdele Λ x with hLdef
  obtain ⟨N, hN0, hNL⟩ := exists_natCast_smul_mem_of_mem_ofFiniteIdele Λ hΛ x
  obtain ⟨M, hM0, hM1⟩ := exists_natCast_mem_ofFiniteIdele Λ hΛ x
  have hv₀mem : ∀ i, v₀ i ∈ Λ := fun i => hv₀Λ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hML : ∀ i, (M : ℚ) • v₀ i ∈ L := by
    intro i
    have h := mul_mem_ofFiniteIdele hΛ x hM1 (hv₀mem i)
    rwa [smul_mul_assoc, one_mul] at h
  have : DiscreteTopology (realLattice L) :=
    discreteTopology_realLattice ha hb v₀ hv₀ L N hN0 (by rw [hv₀Λ]; exact hNL)
  have : IsZLattice ℝ (realLattice L) := isZLattice_realLattice ha hb v₀ hv₀ L M hM0 hML
  obtain ⟨γ, hγL, hγ0, hK⟩ :=
    exists_mul_mem_span ha hb v₀ hv₀ L fun γ hγ i => mul_mem_ofFiniteIdele hΛ x hγ (hv₀mem i)
  have hγu : IsUnit γ := (isUnit_iff_nrd_ne_zero γ).mpr (nrd_pos_of_ne_zero ha hb hγ0).ne'
  have hinv : ((hγu.unit⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * γ = 1 := hγu.val_inv_mul
  refine ⟨hγu.unit⁻¹, ?_, ?_⟩
  · rw [Submodule.ofFiniteIdele_diagonal_mul]
    intro μ hμ
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨γ * μ, mul_mem_ofFiniteIdele hΛ x hγL hμ, ?_⟩
    show ((hγu.unit⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (γ * μ) = μ
    rw [← mul_assoc, hinv, one_mul]
  · rw [Submodule.ofFiniteIdele_diagonal_mul]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨μ, hμ, hμeq⟩ := exists_mul_eq_of_mem_span_mulLeft v₀ γ (hK z hz)
    show (classBound ha hb v₀ hv₀ : ℚ) • (((hγu.unit⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * z) ∈ Λ
    rw [← mul_smul_comm, hμeq, ← mul_assoc, hinv, one_mul, ← hv₀Λ]
    exact hμ

/-- **The class set of an order in a definite quaternion algebra is finite.** -/
theorem finite_classSet (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (v₀ : Fin 4 → ℍ[ℚ, a, b]) (hv₀Λ : Submodule.span ℤ (Set.range v₀) = Λ) :
    Finite (ClassSet (Submodule.finiteIdeleStabilizer Λ)) := by
  classical
  have hv₀ : (coordMatrix v₀).det ≠ 0 := det_coordMatrix_ne_zero_of_isOrder v₀ (hv₀Λ ▸ hΛ)
  have hS := finite_overlattices v₀ (classBound ha hb v₀ hv₀) (classBound_pos ha hb v₀ hv₀)
  rw [hv₀Λ] at hS
  have hch : ∀ c : ClassSet (Submodule.finiteIdeleStabilizer Λ), ∃ x, ClassSet.mk _ x = c :=
    ClassSet.mk_surjective
  choose x hx using hch
  have hov := fun c => exists_overlattice ha hb Λ hΛ v₀ hv₀Λ hv₀ (x c)
  choose g hg using hov
  let F : ClassSet (Submodule.finiteIdeleStabilizer Λ) →
      {L' : Submodule ℤ ℍ[ℚ, a, b] | Λ ≤ L' ∧ ∀ y ∈ L', (classBound ha hb v₀ hv₀ : ℚ) • y ∈ Λ} :=
    fun c => ⟨Submodule.ofFiniteIdele Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (g c) * x c), hg c⟩
  have e2 : ∀ c, ClassSet.mk (Submodule.finiteIdeleStabilizer Λ)
      (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (g c) * x c) = c := fun c =>
    (classSet_mk_eq_of_ofFiniteIdele_eq_smul Λ hΛ.fg hΛ.spanTop (x c) _ (g c)
      (Submodule.ofFiniteIdele_diagonal_mul Λ (g c) (x c))).trans (hx c)
  have hF : Function.Injective F := by
    intro c₁ c₂ h
    have h' := congrArg Subtype.val h
    have e1 := classSet_mk_eq_of_ofFiniteIdele_eq_smul Λ hΛ.fg hΛ.spanTop
      (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (g c₁) * x c₁)
      (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (g c₂) * x c₂) 1 (by rw [one_smul]; exact h'.symm)
    rw [← e2 c₁, ← e2 c₂, e1]
  have : Finite {L' : Submodule ℤ ℍ[ℚ, a, b] | Λ ≤ L' ∧
      ∀ y ∈ L', (classBound ha hb v₀ hv₀ : ℚ) • y ∈ Λ} := hS.to_subtype
  exact Finite.of_injective F hF

/-- **An order has four generators**: a `ℤ`-basis of `Λ` (free, finite) is a `ℚ`-basis of `ℍ[ℚ, a, b]`. -/
theorem exists_generators_of_isOrder (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) :
    ∃ v : Fin 4 → ℍ[ℚ, a, b], Submodule.span ℤ (Set.range v) = Λ := by
  classical
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.mpr hΛ.fg
  have : IsAddTorsionFree Λ := ⟨fun n hn x y hxy => by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hxy' : n • (x : ℍ[ℚ, a, b]) = n • (y : ℍ[ℚ, a, b]) := by
      have h := congrArg Subtype.val hxy
      simpa using h
    apply Subtype.ext
    calc (x : ℍ[ℚ, a, b]) = ((n : ℚ)⁻¹ * n) • (x : ℍ[ℚ, a, b]) := by rw [inv_mul_cancel₀ hn', one_smul]
      _ = (n : ℚ)⁻¹ • (n • (x : ℍ[ℚ, a, b])) := by rw [mul_smul, Nat.cast_smul_eq_nsmul]
      _ = (n : ℚ)⁻¹ • (n • (y : ℍ[ℚ, a, b])) := by rw [hxy']
      _ = y := by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn', one_smul]⟩
  let bΛ := Module.Free.chooseBasis ℤ Λ
  let v' : Module.Free.ChooseBasisIndex ℤ Λ → ℍ[ℚ, a, b] := fun i => (bΛ i : ℍ[ℚ, a, b])
  have hspanZ : Submodule.span ℤ (Set.range v') = Λ := by
    have h := congrArg (Submodule.map Λ.subtype) bΛ.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  have hliZ : LinearIndependent ℤ v' := bΛ.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  have hliQ : LinearIndependent ℚ v' := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hliZ
  have hspanQ : ⊤ ≤ Submodule.span ℚ (Set.range v') := by
    rw [← hΛ.spanTop, Submodule.span_le]
    intro x hx
    rw [← hspanZ] at hx
    exact Submodule.span_le_restrictScalars ℤ ℚ _ hx
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = 4 := by
    rw [← QuaternionAlgebra.finrank_eq_four (R := ℚ) (c₁ := a) (c₂ := 0) (c₃ := b),
      Module.finrank_eq_card_basis (Module.Basis.mk hliQ hspanQ)]
  refine ⟨v' ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hspanZ]

/-- **The class set of every order in a definite quaternion algebra is finite.** -/
theorem finite_classSet_of_isOrder (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) :
    Finite (ClassSet (Submodule.finiteIdeleStabilizer Λ)) := by
  obtain ⟨v₀, hv₀⟩ := exists_generators_of_isOrder Λ hΛ
  exact finite_classSet ha hb Λ hΛ v₀ hv₀

/-- The class set of an order in a definite algebra as a `Fintype`. -/
abbrev fintypeClassSet (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) :
    Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
  @Fintype.ofFinite _ (finite_classSet_of_isOrder ha hb Λ hΛ)

end Classes

end RH.CdData
