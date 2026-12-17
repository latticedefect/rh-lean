-- MOVED from intake/raw/plans_2026-11-10/wire_weil/WireWeil.lean@b7e95cc6c (whole file, raw).
import Vendor.Whole.Nov07.EichlerFromRamanujan
import Vendor.Whole.Nov07.WeilDeligne.RamanujanFromPointCount
import Vendor.Whole.Nov07.WeilDeligne.ESWeilFromWeilKummer
import Vendor.Whole.Nov07.FrSurjectiveFromFLT
import Vendor.Whole.Nov07.BrandtHalfFromEmbedding
import Theorems.Thm_RH_P2M_WeilConjectures_weil_conjectures_curves

/-!
# The doors of the Weil–Eichler chain

Each door concludes `RH.EsTower.EichlerCorrespondence m B primes`, the hypothesis of `RH.EsTower.pencil_hodge_of_eichler`
(and of `ramanujan_of_eichler`, `pencil_of_eichler`, `lap_gap_of_eichler`), from the inputs the chain still cites at each
Hecke prime `ℓ`; every compiled link is applied, not restated.

* `eichlerCorrespondence_of_zeta_numerator`: the Weil conjectures for curves come from
  `RH.P2M.WeilConjectures.weil_conjectures_curves`; the one input is a smooth projective geometrically irreducible curve
  over `𝔽_ℓ` whose zeta numerator is `∏ (1 − α_j T)(1 − β_j T)` over the Satake pairs of the Brandt cusp eigenvalues.
* `eichlerCorrespondence_of_weil_pointCount`: the same input as a point count, with the Weil conjectures
  (`WeilConjecturesStatement`) as a hypothesis; applies `test_ramanujan_of_pointCount` (Deligne's Lemme 1.5.2).
* `eichlerCorrespondence_of_tate_embedding`: FLT's Eichler–Shimura on `Pic⁰` in characteristic `ℓ`, a Tate realization
  `ρ` with the Weil property of `ρ Fr`, and a Hecke-equivariant embedding `φ` of the Brandt cusp module; applies
  `frE_surjective`, `brandtHalf_of_embedding`, `eichlerCorrespondence_of_brandtHalf`.
* `eichlerCorrespondence_of_tate_lefschetz`: as the previous door with the Weil property replaced by the Weil
  conjectures, the Lefschetz count of `ρ Fr` and the Weil pairing; applies `test_ramanujan_of_weil_kummer`.

The modules `Plans.Nov07.*` are the intake files of `plans_2026-11-07/weil_deligne/` laid out as modules (imports
rewritten to the module names); `Plans.Nov07.PositiveExponentialSums` is AxiomMath/Stacks'
`StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/PositiveExponentialSums` with `module` and `public` dropped.
-/

namespace RH.EsTower.Wire

open Matrix RH.EsTower AlgebraicGeometry CategoryTheory AlgebraicCurve ModularCurve

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `EichlerCorrespondence m B primes` holds if, for every `ℓ ∈ primes`, `ℓ` is prime and there are a finite field `k`
of characteristic `ℓ` with `ℓ` elements, a smooth geometrically irreducible projective curve `f : X ⟶ Spec k`, complex
numbers `α j, β j` and `L ∈ ℚ[T]` with `Z(X, T) · (1 − T)(1 − ℓ T) = L`, `L = ∏_j (1 − α j T)(1 − β j T)` over `ℂ`,
and every eigenvalue `λ` of `B ℓ` on a nonzero real vector `v` with `m ⬝ᵥ v = 0` equal to `α j + β j` for some `j`.
Proof path: `pencil_hodge_of_eichler` (`EichlerCorrespondence` gives the Hodge hypothesis of the pencil form
`pencilForm m (2√ℓ) (B ℓ)` at every Hecke prime) — the Weil conjectures for curves bound every reciprocal root of the
zeta numerator by `√ℓ`, so every photon-free Brandt eigenvalue has `|λ| ≤ 2√ℓ`. -/
theorem eichlerCorrespondence_of_zeta_numerator {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (hZ : ∀ ℓ ∈ primes, ∃ (_ : Fact ℓ.Prime) (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k ℓ)
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (_ : SmoothOfRelativeDimension 1 f) (_ : GeometricallyIrreducible f),
      WeilConjectures.IsProjectiveOver k f ∧ Nat.card k = ℓ ∧
      ∃ (κ : Type) (_ : Fintype κ) (α β : κ → ℂ) (L : Polynomial ℚ),
        WeilConjectures.zetaFunction ℓ f *
            (((1 - Polynomial.X) * (1 - Polynomial.C (ℓ : ℚ) * Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) =
          (L : PowerSeries ℚ) ∧
        L.map (algebraMap ℚ ℂ) =
          ∏ j, (1 - Polynomial.C (α j) * Polynomial.X) * (1 - Polynomial.C (β j) * Polynomial.X) ∧
        ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ j, (lam : ℂ) = α j + β j) :
    EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => ?_
  obtain ⟨hp, k, _, _, _, Y, f, _, _, hproj, hcard, κ, _, α, β, L, hzeta, hL, hcover⟩ := hZ ℓ hℓ
  obtain ⟨P, A, hPz, hP0, hP2, hP1, -, -, hA⟩ :=
    RH.P2M.WeilConjectures.weil_conjectures_curves ℓ k Y f hproj
  have hEven : (Finset.range (2 * 1 + 1)).filter Even = {0, 2} := by decide
  have hOdd : (Finset.range (2 * 1 + 1)).filter Odd = {1} := by decide
  rw [hEven, hOdd, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton, hP0, hP2,
    hcard] at hPz
  have hcoe : ((((1 - Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
      (((1 - Polynomial.C ((ℓ : ℤ) ^ 1) * Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℚ) : Polynomial ℚ) :
        PowerSeries ℚ)) =
      (((1 - Polynomial.X) * (1 - Polynomial.C (ℓ : ℚ) * Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [← Polynomial.coe_mul]; congr 1; simp
  rw [hcoe, hzeta, Polynomial.coe_inj] at hPz
  have hPA : ((A 1).map (fun a : ℂ => (1 : Polynomial ℂ) - Polynomial.C a * Polynomial.X)).prod =
      ∏ j, (1 - Polynomial.C (α j) * Polynomial.X) * (1 - Polynomial.C (β j) * Polynomial.X) := by
    rw [← (hP1 1 le_rfl le_rfl).1, ← hL, hPz, Polynomial.map_map]; rfl
  have hmem : ∀ z : ℂ, z ≠ 0 → (∃ j, z = α j ∨ z = β j) → z ∈ A 1 := by
    intro z hz ⟨j, hj⟩
    have h0 : Polynomial.eval z⁻¹
        (∏ j, (1 - Polynomial.C (α j) * Polynomial.X) * (1 - Polynomial.C (β j) * Polynomial.X)) = 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rcases hj with rfl | rfl <;> simp [hz]
    rw [← hPA, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h0
    obtain ⟨a, ha, hav⟩ := Multiset.mem_map.1 h0
    simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hav
    have : a = z := by
      field_simp at hav
      linear_combination -hav
    exact this ▸ ha
  obtain ⟨j, hj⟩ := hcover v lam hv hperp hev
  have hle : ∀ z : ℂ, (∃ j, z = α j ∨ z = β j) → ‖z‖ ≤ Real.sqrt ℓ := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]; exact Real.sqrt_nonneg _
    · rw [hA 1 le_rfl le_rfl z (hmem z hz0 hz), hcard, Real.sqrt_eq_rpow]; norm_num
  have h1 := hle (α j) ⟨j, Or.inl rfl⟩
  have h2 := hle (β j) ⟨j, Or.inr rfl⟩
  have : ‖(lam : ℂ)‖ ≤ 2 * Real.sqrt ℓ := by
    rw [hj]; exact (norm_add_le _ _).trans (by linarith)
  simpa [Complex.norm_real, Real.norm_eq_abs] using this

/-- `EichlerCorrespondence m B primes` holds if the Weil conjectures hold (`WeilConjecturesStatement`) and, for every
`ℓ ∈ primes`, there are a finite field `F` with `ℓ` elements, a smooth proper geometrically irreducible curve `X` over
`Spec F`, and complex numbers `α j, β j` such that for every `n ≥ 1` some extension `E` of `F` of degree `n` has
`#X(E) = 1 + ℓⁿ − ∑_j (α jⁿ + β jⁿ)`, and every eigenvalue `λ` of `B ℓ` on a nonzero real vector `v` with `m ⬝ᵥ v = 0`
equals `α j + β j` for some `j`. Proof path: `pencil_hodge_of_eichler` (`EichlerCorrespondence` gives the Hodge
hypothesis of the pencil form `pencilForm m (2√ℓ) (B ℓ)` at every Hecke prime) — Deligne's power-sum lemma against the
Frobenius eigenvalues of `H¹` bounds `|α j + β j|` by `2√ℓ`. -/
theorem eichlerCorrespondence_of_weil_pointCount (hW : RHIntake.PointCount.WeilConjecturesStatement)
    {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (hPC : ∀ ℓ ∈ primes, ∃ (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = ℓ)
      (X : Over (Spec (.of F))) (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom)
      (_ : SmoothOfRelativeDimension 1 X.hom) (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
      (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
        Module.finrank F E = n ∧
        (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
          1 + (ℓ : ℂ) ^ n - ∑ j, (α j ^ n + β j ^ n)) ∧
      ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ j, (lam : ℂ) = α j + β j) :
    EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => ?_
  obtain ⟨F, _, _, hF, X, _, _, _, κ, _, α, β, hLef, hcover⟩ := hPC ℓ hℓ
  obtain ⟨j, hj⟩ := hcover v lam hv hperp hev
  have h := (RHIntake.PointCount.test_ramanujan_of_pointCount hW F hF X α β hLef j).2.2
  rw [← hj] at h
  simpa [Complex.norm_real, Real.norm_eq_abs] using h

/-- `EichlerCorrespondence m B primes` holds if, for every `ℓ ∈ primes`, there are an algebraically closed field `K` of
characteristic `ℓ` (`ℓ` prime), a level `N` at which FLT's modular function field `K(j, j_N)` is a curve over `K`,
FLT's modular polynomial data at `ℓ` with the Kronecker congruence, a finite-dimensional complex space `V`, a ring map
`ρ : End(Pic⁰) → End_ℂ V` and a `ℂ`-linear `φ : ℂ^ι → V` such that every eigenvalue of `ρ Fr` has absolute value
`√ℓ`, `φ` is injective on real vectors `v` with `m ⬝ᵥ v = 0`, and `φ (B ℓ w) = ρ T (φ w)` for every `w`, where `Fr`
and `T` are FLT's Frobenius push-forward and Hecke fibre on `Pic⁰` of that function field. Proof path:
`pencil_hodge_of_eichler` (`EichlerCorrespondence` gives the Hodge hypothesis of the pencil form
`pencilForm m (2√ℓ) (B ℓ)` at every Hecke prime) — FLT's Eichler–Shimura relations `Ver ∘ Fr = ℓ`, `T = Fr + Ver`
with `Fr` surjective make `ρ` an Eichler–Shimura–Weil datum, and `φ` carries each photon-free Brandt eigenvalue to an
eigenvalue of `ρ T`. -/
theorem eichlerCorrespondence_of_tate_embedding {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : ∀ ℓ ∈ primes,
      ∃ (K : Type) (_ : Field K) (N : ℕ) (_ : NeZero N) (_ : IsAlgClosed K)
        (_ : IsCurveOver K (modularFunctionFieldC K N)) (_ : Fact ℓ.Prime) (_ : CharP K ℓ)
        (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
        (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
        (φ : (ι → ℂ) →ₗ[ℂ] V),
        (∀ α : ℂ, Module.End.HasEigenvalue (ρ (RHIntake.FLTLink.FrE K N data hKr)) α → ‖α‖ = Real.sqrt ℓ) ∧
        (∀ v : ι → ℝ, m ⬝ᵥ v = 0 → φ (fun i => (v i : ℂ)) = 0 → v = 0) ∧
        (∀ w : ι → ℂ, φ ((B ℓ).map (Complex.ofRealHom) *ᵥ w) = ρ (RHIntake.FLTLink.TE K N data hKr) (φ w))) :
    EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerAll.eichlerCorrespondence_of_brandtHalf
    (RHIntake.BrandtEmbed.brandtHalf_of_embedding fun ℓ hℓ => ?_)
  obtain ⟨K, _, N, _, _, _, _, _, data, hKr, V, _, _, _, ρ, φ, hweil, hinj, hint⟩ := h ℓ hℓ
  exact ⟨K, inferInstance, N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, data, hKr,
    V, inferInstance, inferInstance, inferInstance, ρ, φ, RHIntake.FrSurj.frE_surjective K N data hKr, hweil, hinj,
    hint⟩

/-- `EichlerCorrespondence m B primes` holds if the Weil conjectures hold (`WeilConjecturesStatement`) and, for every
`ℓ ∈ primes`, there are FLT's modular curve data in characteristic `ℓ` (`K`, `N`, `data`, `hKr` as in
`eichlerCorrespondence_of_tate_embedding`), a finite-dimensional complex space `V`, a ring map `ρ : End(Pic⁰) → End_ℂ V`,
a `ℂ`-linear `φ : ℂ^ι → V`, a finite field `F` with `ℓ` elements and a smooth proper geometrically irreducible curve `X`
over `Spec F`, such that for every `n ≥ 1` some extension `E` of `F` of degree `n` has `#X(E) = 1 + ℓⁿ − ∑ λⁿ` over the
roots `λ` of the characteristic polynomial of `ρ Fr`, those roots are stable under `λ ↦ ℓ/λ`, `φ` is injective on real
vectors `v` with `m ⬝ᵥ v = 0`, and `φ (B ℓ w) = ρ T (φ w)` for every `w`. Proof path: `pencil_hodge_of_eichler`
(`EichlerCorrespondence` gives the Hodge hypothesis of the pencil form `pencilForm m (2√ℓ) (B ℓ)` at every Hecke
prime) — Deligne's power-sum lemma and the pairing give `‖λ‖ = √ℓ` for the eigenvalues of `ρ Fr`, FLT's
Eichler–Shimura relations bound the eigenvalues of `ρ T = ρ Fr + ρ Ver` by `2√ℓ`, and `φ` carries each photon-free
Brandt eigenvalue to one of them. -/
theorem eichlerCorrespondence_of_tate_lefschetz (hW : RHIntake.PointCount.WeilConjecturesStatement)
    {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : ∀ ℓ ∈ primes,
      ∃ (K : Type) (_ : Field K) (N : ℕ) (_ : NeZero N) (_ : IsAlgClosed K)
        (_ : IsCurveOver K (modularFunctionFieldC K N)) (_ : Fact ℓ.Prime) (_ : CharP K ℓ)
        (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
        (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
        (φ : (ι → ℂ) →ₗ[ℂ] V) (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = ℓ)
        (X : Over (Spec (.of F))) (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom)
        (_ : SmoothOfRelativeDimension 1 X.hom),
        (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
          Module.finrank F E = n ∧
          (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
            1 + (ℓ : ℂ) ^ n -
              (((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (· ^ n)).sum) ∧
        ((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (fun z => (ℓ : ℂ) / z) =
          (LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots ∧
        (∀ v : ι → ℝ, m ⬝ᵥ v = 0 → φ (fun i => (v i : ℂ)) = 0 → v = 0) ∧
        (∀ w : ι → ℂ, φ ((B ℓ).map (Complex.ofRealHom) *ᵥ w) = ρ (RHIntake.FLTLink.TE K N data hKr) (φ w))) :
    EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => ?_
  obtain ⟨K, _, N, _, _, _, hp, _, data, hKr, V, _, _, _, ρ, φ, F, _, _, hF, X, _, _, _, hLef, hdual, hinj, hint⟩ :=
    h ℓ hℓ
  have hsurj := RHIntake.FrSurj.frE_surjective K N data hKr
  have hFV : ρ (RHIntake.FLTLink.FrE K N data hKr) * ρ (RHIntake.FLTLink.VerE K N data hKr) =
      (ℓ : Module.End ℂ V) := by
    rw [← map_mul, RHIntake.FLTLink.fr_mul_ver K N data hKr hsurj]; exact map_natCast ρ ℓ
  have hVF : ρ (RHIntake.FLTLink.VerE K N data hKr) * ρ (RHIntake.FLTLink.FrE K N data hKr) =
      (ℓ : Module.End ℂ V) := by
    rw [← map_mul, RHIntake.FLTLink.ver_mul_fr K N data hKr]; exact map_natCast ρ ℓ
  have hR := RHIntake.WeilKummer.test_ramanujan_of_weil_kummer hW hp.out.pos F hF X V
    (ρ (RHIntake.FLTLink.FrE K N data hKr)) (ρ (RHIntake.FLTLink.VerE K N data hKr)) hFV hVF hLef hdual
  set w : ι → ℂ := fun i => (v i : ℂ) with hw
  have hBw : (B ℓ).map Complex.ofRealHom *ᵥ w = (lam : ℂ) • w := by
    funext i
    have := congrFun hev i
    have h2 := RingHom.map_mulVec Complex.ofRealHom (B ℓ) v i
    rw [this] at h2
    change ((B ℓ).map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ v)) i = _
    rw [← h2]
    simp [hw]
  have hφ0 : φ w ≠ 0 := fun h0 => hv (hinj v hperp h0)
  have hT : Module.End.HasEigenvalue
      (ρ (RHIntake.FLTLink.FrE K N data hKr) + ρ (RHIntake.FLTLink.VerE K N data hKr)) (lam : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := φ w)
    refine ⟨?_, hφ0⟩
    rw [Module.End.mem_eigenspace_iff, ← map_add, ← RHIntake.FLTLink.T_eq_add K N data hKr, ← hint, hBw, map_smul]
  have := (hR _ hT).2
  simpa using this

end

end RH.EsTower.Wire

