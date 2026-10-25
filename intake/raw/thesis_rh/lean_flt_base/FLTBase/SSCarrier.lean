import FLTBase.SSImports
import FLTBase.HeckeTowerFromPrimes

/-!
# The supersingular Brandt tower at every prime level `q ≥ 5`, from the FLT supplier

The tip `ClippedGlobalClose` consumes `InvolutedHeckeTower (height k) (level k)` and a `HeckeEichlerMetric`.
This file builds both at every prime `q ≥ 5` from the kernel-checked FLT development
(anthropics/fermats-last-theorem @ aa2d8b34):

* rank `H(q)` = the number of supersingular places of `X₀(1)` over `𝔽̄_q` (residue field of a valuation
  subring of `ℚ̄` over `q`); `ssH_eq` is the Deuring/Eichler class number
  `⌊q/12⌋ + [q ≡ 2 mod 3] + [q ≡ 3 mod 4]` (FLT `card_eq_of_ssJSet`), so `H(167) = 15`;
* `T_ℓ` = the transpose of FLT's `SSLevelDatum.vertexHecke ℓ` (level `M = 1`, auxiliary prime `s = 2`),
  reindexed to `Fin H`; `T_n` by the Hecke recursion (`HeckeTowerFromPrimes`);
* level operator `T_q` = Frobenius on supersingular points, an involution because every supersingular
  `j` has `j^{q²} = j` (FLT `pow_q_sq_eq_self_of_mem_ssJSet`);
* Eichler weights = the place widths `jWidth j ∈ {1,2,3}` (FLT's width Eichler relation at `ℓ ≠ q`; at
  `ℓ = q` because Frobenius fixes `0` and `1728`).

FLT inputs (statements read in full, 2026-09-23): `SSLevelDatum.exists_heckeRowSums_and_adjointPair_laws`,
`nonempty_ssLevelDatum`, `ssPlaces_finite`, `pow_q_sq_eq_self_of_mem_ssJSet`,
`frobOnPlacesGeomLevel_charLGeomPlaceOfPoint`, `mem_ssPlaces_one_iff_exists_charLGeomPlaceOfPoint_eq`,
`placeRamificationJ_charLGeomPlaceOfPoint_eq_one_and_placeWidth_eq_jWidth`, `card_eq_of_ssJSet`,
`exists_equiv_ssJSet_coe_eq_evalAt_jGeomGen_of_forall_mem_iff_mem_ssPlaces`,
`charP_residueField_of_liesOverPrime`, `isAlgClosed_residueField_algebraicClosure_rat`,
`exists_liesOverPrime_algebraicClosure_rat`.

Tier: theorem-grade (kernel-checked). This is the carrier. The RH content of the tip is in its two
same-map limits, which this file does not touch.
-/

namespace RHClose.SSCarrier

open Matrix ModularCurve
open RHClose.HeckeLOperator RHClose.InvoluteQToP RHClose.HeckeRecursionNonneg RHClose.HeckeTowerFromPrimes

noncomputable section

variable (q : ℕ) [hq : Fact q.Prime]

/-! ## The residue field `𝔽̄_q` and the supersingular places -/

/-- A valuation subring of `ℚ̄` lying over `q`. -/
def ssA : ValuationSubring (AlgebraicClosure ℚ) :=
  (ValuationSubring.exists_liesOverPrime_algebraicClosure_rat ⟨q, hq.out⟩).choose

theorem ssA_liesOver : (ssA q).LiesOverPrime q :=
  (ValuationSubring.exists_liesOverPrime_algebraicClosure_rat ⟨q, hq.out⟩).choose_spec

/-- The residue field, an algebraic closure of `𝔽_q`. -/
abbrev ssK : Type := IsLocalRing.ResidueField ↥(ssA q)

instance ssK_charP : CharP (ssK q) q :=
  ValuationSubring.charP_residueField_of_liesOverPrime q (ssA q) (ssA_liesOver q)

instance ssK_isAlgClosed : IsAlgClosed (ssK q) :=
  ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat (ssA q)

instance ssK_decEq : DecidableEq (ssK q) := Classical.decEq _

instance ssFintype (N : ℕ) [NeZero N] : Fintype ↥(ssPlaces q N (ssK q)) :=
  (ssPlaces_finite q N (ssK q)).fintype

instance ssDecEq (N : ℕ) [NeZero N] : DecidableEq ↥(ssPlaces q N (ssK q)) := Classical.decEq _

/-- The supersingular points of `X₀(1)` over `𝔽̄_q`. -/
abbrev SS : Type := ↥(ssPlaces q 1 (ssK q))

/-- The rank: the number of supersingular points. -/
def ssH : ℕ := Fintype.card (SS q)

/-- The ordering of the supersingular points. -/
def ssE : SS q ≃ Fin (ssH q) := Fintype.equivFin _

/-- FLT's level datum at `M = 1` with auxiliary prime `s = 2`. -/
def ssDatum (hq5 : 5 ≤ q) : SSLevelDatum q (ssK q) 1 2 :=
  Classical.choice (nonempty_ssLevelDatum 1 2 q (by norm_num) hq.out.not_dvd_one (by omega)
    (ssA q) (ssA_liesOver q))

variable (hq5 : 5 ≤ q)

/-- FLT's vertex Hecke matrices (Brandt matrices, column convention). -/
abbrev VH (ℓ : Nat.Primes) : Matrix (SS q) (SS q) ℤ := (ssDatum q hq5).vertexHecke ℓ

/-! ## Frobenius on the supersingular points -/

/-- Frobenius on places of `X₀(1)`. -/
abbrev frob : Place (ssK q) (modularFunctionFieldC (ssK q) 1) → Place (ssK q) (modularFunctionFieldC (ssK q) 1) :=
  frobOnPlacesGeomLevel (ssK q) 1 (ssDatum q hq5).frobData (ssDatum q hq5).kronecker

theorem frob_frob (x : SS q) : frob q hq5 (frob q hq5 x.1) = x.1 := by
  obtain ⟨a, ha, hax⟩ := (mem_ssPlaces_one_iff_exists_charLGeomPlaceOfPoint_eq q (ssK q) x.1).mp x.2
  rw [← hax, frob, frobOnPlacesGeomLevel_charLGeomPlaceOfPoint, frobOnPlacesGeomLevel_charLGeomPlaceOfPoint,
    show (a ^ q) ^ q = a ^ (q ^ 2) by rw [← pow_mul, sq], pow_q_sq_eq_self_of_mem_ssJSet q ha]

theorem jWidth_pow_q (a : ssK q) : jWidth (a ^ q) = jWidth a := by
  have h0 : a ^ q = 0 ↔ a = 0 := pow_eq_zero_iff hq.out.ne_zero
  have hf : ((1728 : ℕ) : ssK q) ^ q = ((1728 : ℕ) : ssK q) := by
    have := frobenius_natCast (ssK q) q 1728
    rwa [frobenius_def] at this
  have h1 : a ^ q = 1728 ↔ a = 1728 := by
    have e : (1728 : ssK q) = ((1728 : ℕ) : ssK q) := by norm_num
    rw [e]
    constructor
    · intro h
      apply frobenius_inj (ssK q) q
      rw [frobenius_def, frobenius_def, h, hf]
    · rintro rfl; exact hf
  unfold jWidth
  simp only [h0, h1]

theorem placeWidth_frob (x : SS q) : placeWidth 1 (frob q hq5 x.1) = placeWidth 1 x.1 := by
  obtain ⟨a, ha, hax⟩ := (mem_ssPlaces_one_iff_exists_charLGeomPlaceOfPoint_eq q (ssK q) x.1).mp x.2
  rw [← hax, frob, frobOnPlacesGeomLevel_charLGeomPlaceOfPoint,
    (placeRamificationJ_charLGeomPlaceOfPoint_eq_one_and_placeWidth_eq_jWidth (a ^ q)).2,
    (placeRamificationJ_charLGeomPlaceOfPoint_eq_one_and_placeWidth_eq_jWidth a).2, jWidth_pow_q]

open Classical in
theorem VH_level (y x : SS q) :
    VH q hq5 ⟨q, hq.out⟩ y x = if frob q hq5 x.1 = y.1 then 1 else 0 := by
  simp [VH, SSLevelDatum.vertexHecke, ssHeckeFamilyC, ssFrobMatrixC, frob]

theorem VH_nonneg (ℓ : Nat.Primes) (y x : SS q) : 0 ≤ VH q hq5 ℓ y x := by
  simp only [VH, SSLevelDatum.vertexHecke, ssHeckeFamilyC]
  split_ifs
  · simp only [ssFrobMatrixC, Matrix.of_apply]; split_ifs <;> norm_num
  · simp only [ssHeckeMatrixC, Matrix.of_apply]
    apply finsum_nonneg
    intro W
    split_ifs <;> positivity

/-! ## The supplier's laws at `M = 1`, `s = 2` -/

/-- The place width, the Eichler weight. -/
abbrev wd (x : SS q) : ℕ+ := Nat.toPNat' (placeWidth 1 x.1)

theorem not_dvd_of_ne {ℓ : Nat.Primes} (h : (ℓ : ℕ) ≠ q) : ¬ (ℓ : ℕ) ∣ 1 * q := by
  rw [one_mul]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq ℓ.2 hq.out).mp hd)

theorem laws :
    (∀ ℓ ℓ' : Nat.Primes, Commute (VH q hq5 ℓ) (VH q hq5 ℓ')) ∧
    (∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ q → ∀ x, ∑ y, VH q hq5 ℓ y x = ((ℓ : ℕ) : ℤ) + 1) ∧
    (∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ q → ∀ i j,
      (wd q i : ℤ) * VH q hq5 ℓ i j = (wd q j : ℤ) * VH q hq5 ℓ j i) ∧
    (∃ σ : Equiv.Perm (SS q), ∀ i j, VH q hq5 ⟨q, hq.out⟩ i j = if i = σ j then 1 else 0) := by
  obtain ⟨n₁, -, n₂, hn₂, padj, -, -, hcV, -, -, -, hwV, -, hn₂eq, -, hperm, -⟩ :=
    SSLevelDatum.exists_heckeRowSums_and_adjointPair_laws 1 2 q Nat.prime_two hq5 (by omega)
      hq.out.not_dvd_one (by norm_num) (ssA q) (ssDatum q hq5)
  refine ⟨hcV, fun ℓ hℓ x => ?_, fun ℓ hℓ i j => hwV ℓ (not_dvd_of_ne q hℓ) i j, hperm⟩
  rw [← hn₂eq ℓ (not_dvd_of_ne q hℓ)]
  simpa [Matrix.transpose_apply] using hn₂ ℓ x

/-- The Frobenius permutation, an involution. -/
theorem exists_perm_involution :
    ∃ σ : Equiv.Perm (SS q), (∀ i j, VH q hq5 ⟨q, hq.out⟩ i j = if i = σ j then 1 else 0) ∧
      ∀ j, σ (σ j) = j := by
  obtain ⟨σ, hσ⟩ := (laws q hq5).2.2.2
  have hfσ : ∀ j, (σ j).1 = frob q hq5 j.1 := by
    intro j
    have h1 := hσ (σ j) j
    rw [if_pos rfl, VH_level] at h1
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h1
    exact absurd h1 (by norm_num)
  refine ⟨σ, hσ, fun j => Subtype.ext ?_⟩
  rw [hfσ, hfσ, frob_frob]

/-! ## The family on `Fin H` -/

/-- `T_ℓ` for a prime `ℓ`: the transposed vertex Hecke matrix, reindexed. -/
def Vp (ℓ : Nat.Primes) : Matrix (Fin (ssH q)) (Fin (ssH q)) ℤ :=
  (VH q hq5 ℓ)ᵀ.submatrix (ssE q).symm (ssE q).symm

/-- `T_ℓ` indexed by naturals (zero off the primes). -/
def V (ℓ : ℕ) : Matrix (Fin (ssH q)) (Fin (ssH q)) ℤ :=
  if h : ℓ.Prime then Vp q hq5 ⟨ℓ, h⟩ else 0

theorem V_prime {ℓ : ℕ} (h : ℓ.Prime) : V q hq5 ℓ = Vp q hq5 ⟨ℓ, h⟩ := by
  simp [V, h]

theorem Vp_apply (ℓ : Nat.Primes) (a b : Fin (ssH q)) :
    Vp q hq5 ℓ a b = VH q hq5 ℓ ((ssE q).symm b) ((ssE q).symm a) := rfl

theorem Vp_mul (ℓ ℓ' : Nat.Primes) :
    Vp q hq5 ℓ * Vp q hq5 ℓ' = ((VH q hq5 ℓ' * VH q hq5 ℓ)ᵀ).submatrix (ssE q).symm (ssE q).symm := by
  rw [Vp, Vp, Matrix.submatrix_mul_equiv, Matrix.transpose_mul]

theorem Vp_commute (ℓ ℓ' : Nat.Primes) : Commute (Vp q hq5 ℓ) (Vp q hq5 ℓ') := by
  show Vp q hq5 ℓ * Vp q hq5 ℓ' = Vp q hq5 ℓ' * Vp q hq5 ℓ
  rw [Vp_mul, Vp_mul, ((laws q hq5).1 ℓ ℓ').eq]

theorem sum_Vp (ℓ : Nat.Primes) (a : Fin (ssH q)) :
    ∑ b, Vp q hq5 ℓ a b = ∑ y, VH q hq5 ℓ y ((ssE q).symm a) := by
  simp only [Vp_apply]
  exact Equiv.sum_comp (ssE q).symm (fun y => VH q hq5 ℓ y ((ssE q).symm a))

theorem VH_sq_level : VH q hq5 ⟨q, hq.out⟩ * VH q hq5 ⟨q, hq.out⟩ = 1 := by
  obtain ⟨σ, hσ, hσσ⟩ := exists_perm_involution q hq5
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hσ, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (σ j), if_pos (Finset.mem_univ _), hσσ]
  by_cases h : i = j <;> simp [h]

/-- **The prime family**: FLT's supersingular Brandt matrices at level `q`. -/
def family : PrimeHeckeFamily (ssH q) q where
  V := V q hq5
  commute := fun ℓ ℓ' hℓ hℓ' => by
    rw [V_prime q hq5 hℓ, V_prime q hq5 hℓ']; exact Vp_commute q hq5 _ _
  nonneg := fun ℓ hℓ a b => by
    rw [V_prime q hq5 hℓ, Vp_apply]; exact VH_nonneg q hq5 _ _ _
  ward := fun ℓ hℓ hne a => by
    rw [V_prime q hq5 hℓ, sum_Vp]
    exact (laws q hq5).2.1 ⟨ℓ, hℓ⟩ hne _
  supp := fun ℓ hℓ hne a b hab => by
    rw [V_prime q hq5 hℓ, Vp_apply] at hab ⊢
    have hw := (laws q hq5).2.2.1 ⟨ℓ, hℓ⟩ hne ((ssE q).symm b) ((ssE q).symm a)
    have hpos : (0 : ℤ) < (wd q ((ssE q).symm b) : ℤ) * VH q hq5 ⟨ℓ, hℓ⟩ ((ssE q).symm b) ((ssE q).symm a) :=
      mul_pos (by exact_mod_cast (wd q _).pos) hab
    rw [hw] at hpos
    exact pos_of_mul_pos_right hpos (by exact_mod_cast (wd q _).pos.le)
  level_prime := hq.out
  level_involution := by
    show V q hq5 q * V q hq5 q = 1
    rw [V_prime q hq5 hq.out, Vp_mul, VH_sq_level, Matrix.transpose_one, Matrix.submatrix_one_equiv]
  level_photon := by
    show V q hq5 q *ᵥ photon (ssH q) = photon (ssH q)
    obtain ⟨σ, hσ, -⟩ := exists_perm_involution q hq5
    funext a
    rw [V_prime q hq5 hq.out]
    simp only [Matrix.mulVec, dotProduct, photon, mul_one]
    rw [sum_Vp]
    simp only [hσ]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

/-- **The Eichler weights**: the place widths. -/
def weights : PrimeEichlerWeights (family q hq5) where
  weight a := ((wd q ((ssE q).symm a) : ℕ) : ℝ)
  weight_pos a := by exact_mod_cast (wd q _).pos
  eichler_prime ℓ hℓ a b := by
    show ((V q hq5 ℓ a b : ℤ) : ℝ) * _ = ((V q hq5 ℓ b a : ℤ) : ℝ) * _
    rw [V_prime q hq5 hℓ, Vp_apply, Vp_apply]
    by_cases hne : ℓ = q
    · subst hne
      obtain ⟨σ, hσ, hσσ⟩ := exists_perm_involution ℓ hq5
      rw [hσ, hσ]
      by_cases h : (ssE ℓ).symm b = σ ((ssE ℓ).symm a)
      · have h' : (ssE ℓ).symm a = σ ((ssE ℓ).symm b) := by rw [h, hσσ]
        rw [if_pos h, if_pos h']
        have hfσ : ((σ ((ssE ℓ).symm a)).1) = frob ℓ hq5 ((ssE ℓ).symm a).1 := by
          have h1 := hσ (σ ((ssE ℓ).symm a)) ((ssE ℓ).symm a)
          rw [if_pos rfl, VH_level] at h1
          by_contra hn
          rw [if_neg (Ne.symm hn)] at h1
          exact absurd h1 (by norm_num)
        have hw : wd ℓ ((ssE ℓ).symm b) = wd ℓ ((ssE ℓ).symm a) := by
          simp only [wd]; rw [h, hfσ, placeWidth_frob]
        rw [hw]
      · have h' : ¬ (ssE ℓ).symm a = σ ((ssE ℓ).symm b) := by
          intro h'; apply h; rw [h', hσσ]
        rw [if_neg h, if_neg h']; simp
    · have hw := (laws q hq5).2.2.1 ⟨ℓ, hℓ⟩ hne ((ssE q).symm b) ((ssE q).symm a)
      have hR := congrArg (fun z : ℤ => (z : ℝ)) hw
      push_cast at hR
      linarith

/-! ## The carrier the tip consumes -/

/-- **The supersingular Brandt tower at level `q`.** -/
def tower : InvolutedHeckeTower (ssH q) q := toInvolutedHeckeTower (family q hq5)

/-- **Its Eichler metric.** -/
def metric : HeckeEichlerMetric (tower q hq5) := toHeckeEichlerMetric (weights q hq5)

theorem tower_T_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (a b : Fin (ssH q)) :
    (tower q hq5).toHeckeTower.T ℓ a b =
      (ssDatum q hq5).vertexHecke ⟨ℓ, hℓ⟩ ((ssE q).symm b) ((ssE q).symm a) := by
  show T (family q hq5) ℓ a b = _
  rw [T_prime (family q hq5) hℓ]
  show V q hq5 ℓ a b = _
  rw [V_prime q hq5 hℓ, Vp_apply]

/-! ## The rank is the supersingular class number -/

omit hq5 in
theorem card_SS_eq_card_ssJSet [Fintype ↥(ssJSet q (ssK q))] :
    ssH q = Fintype.card ↥(ssJSet q (ssK q)) := by
  obtain ⟨τ, -⟩ := exists_equiv_ssJSet_coe_eq_evalAt_jGeomGen_of_forall_mem_iff_mem_ssPlaces q (ssK q)
    (ssPlaces q 1 (ssK q)).toFinset (fun w => Set.mem_toFinset)
  rw [ssH, ← Fintype.card_congr τ]
  exact (Fintype.card_of_subtype _ (fun x => Set.mem_toFinset)).symm.trans
    (Fintype.card_of_subtype _ (fun x => Iff.rfl))

/-- **`H(q)` = the supersingular class number** `⌊q/12⌋ + [q ≡ 2 (3)] + [q ≡ 3 (4)]`. -/
theorem ssH_eq : ssH q = q / 12 + (if q % 3 = 2 then 1 else 0) + (if q % 4 = 3 then 1 else 0) := by
  classical
  obtain ⟨τ, -⟩ := exists_equiv_ssJSet_coe_eq_evalAt_jGeomGen_of_forall_mem_iff_mem_ssPlaces q (ssK q)
    (ssPlaces q 1 (ssK q)).toFinset (fun w => Set.mem_toFinset)
  letI : Fintype ↥(ssJSet q (ssK q)) := Fintype.ofEquiv _ τ
  have hS : ∀ j, j ∈ (Finset.univ : Finset ↥(ssJSet q (ssK q))).map (Function.Embedding.subtype _) ↔
      j ∈ ssJSet q (ssK q) := by
    intro j; simp
  rw [card_SS_eq_card_ssJSet q, ← card_eq_of_ssJSet q hq5 (ssK q) _ hS, Finset.card_map, Finset.card_univ]


/-! ## The tower over the levels -/

omit hq5 in
/-- The rank is positive: a supersingular `j` exists (FLT `ssJSet_nonempty`). -/
theorem ssH_pos : 0 < ssH q := by
  obtain ⟨a, ha⟩ := (ssJSet_nonempty : (ssJSet q (ssK q)).Nonempty)
  exact Fintype.card_pos_iff.mpr ⟨⟨charLGeomPlaceOfPoint (ssK q) a,
    (mem_ssPlaces_one_iff_exists_charLGeomPlaceOfPoint_eq q (ssK q) _).mpr ⟨a, ha, rfl⟩⟩⟩

end

/-- The `k`-th level: the least prime `≥ k + 5`. -/
def lvl (k : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (k + 5))

theorem lvl_spec (k : ℕ) : k + 5 ≤ lvl k ∧ (lvl k).Prime := Nat.find_spec (Nat.exists_infinite_primes (k + 5))

instance lvl_fact (k : ℕ) : Fact (lvl k).Prime := ⟨(lvl_spec k).2⟩

theorem five_le_lvl (k : ℕ) : 5 ≤ lvl k := by have := (lvl_spec k).1; omega

theorem lvl_tendsto : Filter.Tendsto lvl Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun k => le_trans (Nat.le_add_right k 5) (lvl_spec k).1) Filter.tendsto_id

noncomputable section

/-- **The carrier sequence**: the supersingular Brandt tower at the `k`-th level. -/
def towerSeq (k : ℕ) : InvolutedHeckeTower (ssH (lvl k)) (lvl k) := tower (lvl k) (five_le_lvl k)

/-- **Its Eichler metrics.** -/
def metricSeq (k : ℕ) : HeckeEichlerMetric (towerSeq k) := metric (lvl k) (five_le_lvl k)

theorem towerSeq_nonempty (k : ℕ) : 0 < ssH (lvl k) := ssH_pos (lvl k)

end

end RHClose.SSCarrier
