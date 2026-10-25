import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import OAI.Bridge.PhotonPrincipalSplit
import OAI.NumberTheory.DirichletL.GaussSum.SexticRadialPoisson

/-!
# The photon class across blocks, in OpenAI's sextic rows (2026-10-20)

`PhotonPrincipalSplit` proves the braid exactly in each Poisson block `(s, A)`. The photon class of block `c = c(s, A)` is the
set of free rows `u` whose image mod `c` is a unit sixth power (`blockPhotonClass`). The class varies with the block.
This file writes the membership exactly, summed over blocks, in OpenAI's own sextic objects.

* `indicator_nsmul_eq_avg`, `cross_block_photon` (**proved**, any finite abelian group): the indicator of the `n`-th
  powers is the average of the characters of `G/nG`. Summed over blocks, this is a density term plus the non-trivial
  character sums.
* `canonicalSextic_unit_eq_one_iff` (**proved**): at a good prime `P` (`λ ∉ P`, odd characteristic), a unit mod `P`
  is a sixth power iff OpenAI's `canonicalSextic P` is `1` on it. Uses the cyclicity of `(O/P)ˣ` and OpenAI's
  `canonicalSextic_pow_six`, `canonicalSextic_pow_ne_one`.
* `sixth_indicator_local` (**proved**): `1[x unit sixth power mod P] = (1/6) Σ_{j<6} χ_P^j(x)`.
* `mem_photonResidues_iff_local` (**proved**, CRT through OpenAI's `quotientProdEquivPi`): for `(c) = ∏ P_i`, the
  photon residues mod `c` are the intersection of the local ones.
* `blockPhotonClass_eq_sexticRows` (**proved**): `1[u ∈ class(c)] = 6^{-ω} Σ_{j : ι → Fin 6} finiteSexticRow P j u`.
* `cross_block_sexticRows` (**proved**): summed over blocks with weights `a_s`,
  `Σ_s a_s 1[u ∈ class(c_s)] = Σ_s a_s 6^{-ω_s} row_s(0, u) + Σ_s a_s 6^{-ω_s} Σ_{j ≠ 0} row_s(j, u)`.
  The `j = 0` term is the coprimality density, the same for `u = 1` and for every `u` coprime to the moduli.

**Open (the estimate):** the photon class reduces to the signal `u = 1` across the full sum exactly when the
`j ≠ 0` sum cancels for `u ≠ 1`. Here `u` is fixed and the modulus `c_s` varies. The tool for that is a large sieve
for sextic symbols. OpenAI's `cubicLargeSieve` (`CubicGram/SieveImprovement`) is stated on the separate `Eisenstein`
type with `cubicSymbol` on primary squarefree balls. It covers the cubic part (`j` all even) only after it is
transported to `O`/`canonicalSextic`. That transport is now `CubicSieveTransport` (2026-10-23). It covers the constant rows
`j ≡ 2, 4` in mean square over primary squarefree free rows (`cross_block_cubic_rows`).
-/

namespace OAI

noncomputable section
open scoped BigOperators Classical

namespace Bridge.CrossBlockPhoton

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The subgroup of `n`-th multiples `nG` (multiplicatively: the `n`-th powers). -/
def powers (G : Type*) [AddCommGroup G] (n : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom n : G →+ G).range

/-- **Orthogonality on `G/nG`.** The indicator of `nG` is the average of the characters of `G/nG`. -/
theorem indicator_nsmul_eq_avg (n : ℕ) (x : G) :
    (if x ∈ powers G n then (1 : ℂ) else 0) =
      (Fintype.card (G ⧸ powers G n) : ℂ)⁻¹ *
        ∑ ψ : AddChar (G ⧸ powers G n) ℂ, ψ (QuotientAddGroup.mk x) := by
  rw [AddChar.sum_apply_eq_ite]
  have hcard : (Fintype.card (G ⧸ powers G n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hx : x ∈ powers G n
  · have h0 : (QuotientAddGroup.mk x : G ⧸ powers G n) = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    simp [hx, h0, hcard]
  · have h0 : (QuotientAddGroup.mk x : G ⧸ powers G n) ≠ 0 := fun h =>
      hx ((QuotientAddGroup.eq_zero_iff x).mp h)
    simp [hx, h0]

/-- **The photon class across blocks.** For a finite family of blocks `s` with groups `G s`, images `u s` of the row, and
weights `a s`: membership in the blocks' photon classes is a density main term plus non-trivial character sums. -/
theorem cross_block_photon {ι : Type*} (T : Finset ι) (G : ι → Type*) [∀ s, AddCommGroup (G s)]
    [∀ s, Fintype (G s)] (n : ℕ) (u : ∀ s, G s) (a : ι → ℂ) :
    ∑ s ∈ T, a s * (if u s ∈ powers (G s) n then (1 : ℂ) else 0) =
      (∑ s ∈ T, a s * (Fintype.card (G s ⧸ powers (G s) n) : ℂ)⁻¹) +
        ∑ s ∈ T, a s * (Fintype.card (G s ⧸ powers (G s) n) : ℂ)⁻¹ *
          ∑ ψ ∈ (Finset.univ.erase (0 : AddChar (G s ⧸ powers (G s) n) ℂ)),
            ψ (QuotientAddGroup.mk (u s)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [indicator_nsmul_eq_avg n (u s), ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar _ ℂ))]
  simp only [AddChar.zero_apply]
  ring

section Local
open ActualEisensteinCubic

/-- **Local: a unit mod `P` is a sixth power iff OpenAI's sextic character is `1` on it.** -/
theorem canonicalSextic_unit_eq_one_iff (P : Ideal O) [P.IsMaximal] (hg : lambda ∉ P)
    (hc : ringChar (O ⧸ P) ≠ 2) (a : (O ⧸ P)ˣ) :
    canonicalSextic P hg a = 1 ↔ ∃ t : (O ⧸ P)ˣ, a = t ^ 6 := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  set χ := canonicalSextic P hg with hχ
  have h6 : ∀ b : (O ⧸ P)ˣ, χ (b : O ⧸ P) ^ 6 = 1 := fun b => by
    rw [← MulChar.pow_apply_coe, canonicalSextic_pow_six, MulChar.one_apply_coe]
  constructor
  · intro ha
    obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := (O ⧸ P)ˣ)
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.mpr (hgen a))
    replace hk : g ^ k = a := hk
    set ζ := χ (g : O ⧸ P)
    have hpow : ∀ i : ℕ, χ ((g ^ i : (O ⧸ P)ˣ) : O ⧸ P) = ζ ^ i := fun i => by
      rw [Units.val_pow_eq_pow_val, map_pow]
    have hζk : ζ ^ k = 1 := by rw [← hpow, hk, ha]
    have hζr : ζ ^ (k % 6) = 1 := by
      have h := hζk
      rw [← Nat.div_add_mod k 6, pow_add, pow_mul, h6 g, one_pow, one_mul] at h
      exact h
    have hχr : χ ^ (k % 6) = 1 := by
      ext b
      obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers.mpr (hgen b))
      replace hi : g ^ i = b := hi
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← hi, hpow, ← pow_mul, mul_comm, pow_mul,
        hζr, one_pow]
    have hr : k % 6 = 0 := by
      by_contra hr
      exact canonicalSextic_pow_ne_one P hg hc hr (Nat.mod_lt _ (by norm_num)) hχr
    refine ⟨g ^ (k / 6), ?_⟩
    rw [← hk, ← pow_mul, mul_comm, ← Nat.div_add_mod k 6, hr, add_zero, Nat.mul_div_cancel_left _
      (by norm_num : 0 < 6)]
  · rintro ⟨t, rfl⟩
    rw [Units.val_pow_eq_pow_val, map_pow, h6]

/-- **Local orthogonality: the unit sixth powers mod `P` are the average of OpenAI's sextic characters.** -/
theorem sixth_indicator_local (P : Ideal O) [P.IsMaximal] (hg : lambda ∉ P)
    (hc : ringChar (O ⧸ P) ≠ 2) (x : O ⧸ P) :
    (if IsUnit x ∧ ∃ t, x = t ^ 6 then (1 : ℂ) else 0) =
      (6 : ℂ)⁻¹ * ∑ j : Fin 6, (canonicalSextic P hg ^ (j : ℕ)) x := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  by_cases hx : IsUnit x
  · obtain ⟨a, rfl⟩ := hx
    simp only [MulChar.pow_apply_coe]
    rw [Fin.sum_univ_eq_sum_range (fun j => canonicalSextic P hg (a : O ⧸ P) ^ j) 6]
    have h6 : canonicalSextic P hg (a : O ⧸ P) ^ 6 = 1 := by
      rw [← MulChar.pow_apply_coe, canonicalSextic_pow_six, MulChar.one_apply_coe]
    have hiff : (IsUnit (a : O ⧸ P) ∧ ∃ t, (a : O ⧸ P) = t ^ 6) ↔ canonicalSextic P hg a = 1 := by
      rw [canonicalSextic_unit_eq_one_iff P hg hc]
      constructor
      · rintro ⟨-, t, ht⟩
        have ht0 : t ≠ 0 := by
          rintro rfl
          exact a.ne_zero (by rw [ht]; simp)
        exact ⟨Units.mk0 t ht0, Units.ext (by rw [ht, Units.val_pow_eq_pow_val, Units.val_mk0])⟩
      · rintro ⟨t, rfl⟩
        exact ⟨(t ^ 6).isUnit, t, by rw [Units.val_pow_eq_pow_val]⟩
    by_cases h1 : canonicalSextic P hg (a : O ⧸ P) = 1
    · rw [ite_eq_left (hiff.mpr h1), h1]
      simp
    · rw [ite_eq_right (fun h => h1 (hiff.mp h)), geom_sum_eq h1, h6, sub_self, zero_div, mul_zero]
  · rw [ite_eq_right (fun h => hx h.1)]
    simp [MulChar.map_nonunit _ hx]

/-- **CRT: the photon class of a squarefree block is the intersection of the local photon classes.** -/
theorem mem_photonResidues_iff_local {ι : Type*} [Fintype ι] (P : ι → Ideal O)
    (hcop : Pairwise (Function.onFun IsCoprime P)) (c : O) (hc : Ideal.span {c} = ∏ i, P i) (u : O) :
    Ideal.Quotient.mk (Ideal.span {c}) u ∈ Bridge.PhotonPrincipalSplit.photonResidues c ↔
      ∀ i, IsUnit (Ideal.Quotient.mk (P i) u) ∧ ∃ t, Ideal.Quotient.mk (P i) u = t ^ 6 := by
  let e : (O ⧸ Ideal.span {c}) ≃+* ∀ i, O ⧸ P i :=
    (Ideal.quotEquivOfEq hc).trans (IdealGaussCRT.quotientProdEquivPi P hcop)
  have he : ∀ i, e (Ideal.Quotient.mk (Ideal.span {c}) u) i = Ideal.Quotient.mk (P i) u := fun i => by
    simp [e]
  simp only [Bridge.PhotonPrincipalSplit.photonResidues, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu, t, ht⟩ i
    refine ⟨?_, e t i, ?_⟩
    · rw [← he]
      exact (Pi.isUnit_iff.mp ((MulEquiv.isUnit_map e.toMulEquiv).mpr hu)) i
    · rw [← he, ht, map_pow, Pi.pow_apply]
  · intro h
    choose hu t ht using h
    refine ⟨(MulEquiv.isUnit_map e.toMulEquiv).mp (Pi.isUnit_iff.mpr fun i => by
      change IsUnit (e _ i); rw [he]; exact hu i), e.symm t, ?_⟩
    apply e.injective
    funext i
    rw [he, ht, map_pow, e.apply_symm_apply, Pi.pow_apply]

/-- **The photon class of a squarefree block, in OpenAI's sextic rows.** For `c` with `(c) = ∏ P_i` (distinct good
primes), membership of the free row `u` in the block photon class is `6^{-ω}` times the sum of OpenAI's
`finiteSexticRow` over all exponent vectors `j : ι → Fin 6`. The vector `j = 0` is the coprimality mask (density); the
others are the non-trivial sextic rows. -/
theorem blockPhotonClass_eq_sexticRows {ι : Type*} [Fintype ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, lambda ∉ P i) (hch : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (hcop : Pairwise (Function.onFun IsCoprime P)) (c : O) (hc : Ideal.span {c} = ∏ i, P i)
    (u : SevenEighths.HeckeInverseAmplification.FreeRow) :
    (if u ∈ Bridge.PhotonPrincipalSplit.blockPhotonClass c then (1 : ℂ) else 0) =
      (6 : ℂ)⁻¹ ^ Fintype.card ι *
        ∑ j : ι → Fin 6, finiteSexticRow P hg (fun i => (j i : ℕ)) u.val := by
  have hmem : u ∈ Bridge.PhotonPrincipalSplit.blockPhotonClass c ↔
      ∀ i, IsUnit (Ideal.Quotient.mk (P i) u.val) ∧ ∃ t, Ideal.Quotient.mk (P i) u.val = t ^ 6 :=
    mem_photonResidues_iff_local P hcop c hc u.val
  have hprod : (if u ∈ Bridge.PhotonPrincipalSplit.blockPhotonClass c then (1 : ℂ) else 0) =
      ∏ i, (if IsUnit (Ideal.Quotient.mk (P i) u.val) ∧ ∃ t, Ideal.Quotient.mk (P i) u.val = t ^ 6
        then (1 : ℂ) else 0) := by
    rw [Finset.prod_boole]
    simp only [hmem, Finset.mem_univ, true_imp_iff]
  rw [hprod]
  simp_rw [sixth_indicator_local (P _) (hg _) (hch _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_univ_sum,
    Fintype.piFinset_univ]
  rfl

/-- **The photon class summed over blocks, in OpenAI's sextic rows (exact).** For blocks `s ∈ T` with squarefree
moduli `(c_s) = ∏ P_{s,i}` and weights `a_s`, the row `u`'s total photon membership is

`Σ_s a_s·1[u ∈ class(c_s)] = Σ_s a_s 6^{-ω_s}·row_s(0, u) + Σ_s a_s 6^{-ω_s}·Σ_{j ≠ 0} row_s(j, u)`,

with `row_s = finiteSexticRow (P s)`. The first sum is the coprimality density: the same for every `u` coprime to the
moduli, `u = 1` included. The second sum is the non-trivial sextic rows over the amplitudes. The photon class reduces
to the signal `u = 1` across the full sum exactly when the second sum cancels for `u ≠ 1`. -/
theorem cross_block_sexticRows {σ : Type*} (T : Finset σ) (ι : σ → Type*) [∀ s, Fintype (ι s)]
    (P : ∀ s, ι s → Ideal O) [∀ s i, (P s i).IsMaximal] (hg : ∀ s i, lambda ∉ P s i)
    (hch : ∀ s i, ringChar (O ⧸ P s i) ≠ 2) (hcop : ∀ s, Pairwise (Function.onFun IsCoprime (P s)))
    (c : σ → O) (hc : ∀ s, Ideal.span {c s} = ∏ i, P s i)
    (u : SevenEighths.HeckeInverseAmplification.FreeRow) (a : σ → ℂ) :
    ∑ s ∈ T, a s * (if u ∈ Bridge.PhotonPrincipalSplit.blockPhotonClass (c s) then (1 : ℂ) else 0) =
      (∑ s ∈ T, a s * (6 : ℂ)⁻¹ ^ Fintype.card (ι s) * finiteSexticRow (P s) (hg s) (fun _ => 0) u.val) +
        ∑ s ∈ T, a s * (6 : ℂ)⁻¹ ^ Fintype.card (ι s) *
          ∑ j ∈ (Finset.univ.erase (0 : ι s → Fin 6)),
            finiteSexticRow (P s) (hg s) (fun i => (j i : ℕ)) u.val := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [blockPhotonClass_eq_sexticRows (P s) (hg s) (hch s) (hcop s) (c s) (hc s) u,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ι s → Fin 6))]
  simp only [Pi.zero_apply, Fin.val_zero]
  ring

/-- **The signal does not cancel.** At `u = 1` every non-trivial sextic row is `1`, so the `j ≠ 0` sum is
`6^ω − 1`, and with the density `6^{-ω}` the block membership is `1`. Cancellation can only happen at `u ≠ 1`. -/
theorem sexticRows_signal {ι : Type*} [Fintype ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, lambda ∉ P i) :
    ∑ j ∈ (Finset.univ.erase (0 : ι → Fin 6)), finiteSexticRow P hg (fun i => (j i : ℕ)) 1 =
      (6 : ℂ) ^ Fintype.card ι - 1 := by
  simp only [finiteSexticRow, map_one, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  push_cast
  ring

end Local

end Bridge.CrossBlockPhoton

end

end OAI

#print axioms OAI.Bridge.CrossBlockPhoton.indicator_nsmul_eq_avg
#print axioms OAI.Bridge.CrossBlockPhoton.cross_block_photon
#print axioms OAI.Bridge.CrossBlockPhoton.canonicalSextic_unit_eq_one_iff
#print axioms OAI.Bridge.CrossBlockPhoton.sixth_indicator_local
#print axioms OAI.Bridge.CrossBlockPhoton.mem_photonResidues_iff_local
#print axioms OAI.Bridge.CrossBlockPhoton.blockPhotonClass_eq_sexticRows
#print axioms OAI.Bridge.CrossBlockPhoton.cross_block_sexticRows
#print axioms OAI.Bridge.CrossBlockPhoton.sexticRows_signal
