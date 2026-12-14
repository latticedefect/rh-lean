import Vendor.Whole.Dec14.FreyStitch.Deuring
import Vendor.Whole.Dec14.FreyStitch.Conductor
import Vendor.FLT.Definitions.Def_FLTPrelim_Modularity
import Definitions.Def_U64_GluedGenus

/-!
# The Frey curve's Galois side: traces, GlobalHolonomy, modularity and Ribet

In the FLT tree's terms (`Def_FLTPrelim_Modularity`): `apOfModel W p = p + 1 − #W(𝔽_p)`, `IsSemistableModel`,
`IsModularModelOfLevel W N` (a normalized weight-2 eigenform on `Γ₀(N)` with `a_p(f) = a_p(W)` at the good `p ∤ N`).

* **Proved.**
  - `apOfModel_freyAB_dvd_iff`: `p ∣ a_p(E_{A,B}) ⇔ p ∣ deuring` (Deuring, on the FLT tree's traces).
  - `freyGaloisRep_supersingular`: given GlobalHolonomy's `HasGaloisRep 2` for the Frey curve (`FreyHasGaloisRep`), its
    Frobenius traces mark the supersingular primes.
  - Frey–Hellegouarch: `v_q(Δ) = 2p·v_q(abc)` at odd `q`, while `p ∤ v_2(Δ)`, so Serre's level is `2`
    (`serreLevel_frey`).
  - The Frey curve is semistable (`isSemistableModel_frey`) with full rational `2`-torsion
    (`fullRationalTwoTorsion_frey`).
  - `no_freyPackage`: from the three stated inputs below, there is no Frey package.
* **Stated, not proved.**
  - `FreyHasGaloisRep` (the Tate module);
  - `SemistableModularity` (Wiles, Taylor–Wiles);
  - `MazurRibet` (Serre's Prop. 6 with Ribet's level lowering);
  - `NoLevelTwo` (`S₂(Γ₀(2)) = 0`).
-/

set_option autoImplicit false

open OAI.NumberTheory.ABC

namespace RH.FreyStitch

/-! ## Traces of Frobenius and Deuring -/

/-- The Frey curve over `ℤ` reduces mod `p` to the Frey curve over `𝔽_p`. -/
theorem reductionMod_freyAB (A B : ℤ) (p : ℕ) :
    (freyAB A B).reductionMod p = freyAB (A : ZMod p) (B : ZMod p) := by
  ext <;> simp [WeierstrassCurve.reductionMod, freyAB]

/-- The FLT tree's `a_p` of the Frey curve: `p + 1 − #E_{A,B}(𝔽_p)`. -/
theorem apOfModel_freyAB (A B : ℤ) (p : ℕ) [Fact p.Prime] :
    (freyAB A B).apOfModel p =
      (p : ℤ) + 1 - (Nat.card (freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point : ℤ) := by
  rw [WeierstrassCurve.apOfModel, reductionMod_freyAB, WeierstrassCurve.traceOfFrobenius,
    WeierstrassCurve.card, Nat.card_zmod]

/-- **Deuring on the FLT tree's traces.** At an odd prime `p` where the Frey curve has good reduction,
`p ∣ a_p(E_{A,B})` exactly when `p ∣ deuring ((p − 1)/2) A B`: the supersingular primes of the Frey curve are the
zeros of Deuring's polynomial. -/
theorem apOfModel_freyAB_dvd_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A B : ℤ)
    (hΔ : (freyAB (A : ZMod p) (B : ZMod p)).Δ ≠ 0) :
    (p : ℤ) ∣ (freyAB A B).apOfModel p ↔ (p : ℤ) ∣ deuring ((p - 1) / 2) A B := by
  rw [apOfModel_freyAB]
  exact freyAB_trace_dvd_iff hp A B hΔ

/-! ## GlobalHolonomy's Galois representation for the Frey curve (stated) -/

/-- **The Frey curve's `ℓ`-adic representation, in GlobalHolonomy's form**: `HasGaloisRep 2` with Frobenius traces the
FLT tree's `a_p(E_{A,B})`. Classically the Tate module of `E_{A,B}`; stated here, not proved. -/
def FreyHasGaloisRep (A B : ℤ) : Prop :=
  RH.GluedGenus.HasGaloisRep 2 (fun p => ((freyAB A B).apOfModel p : ℚ))

/-- **Through Deuring, the representation's Frobenius traces mark the supersingular primes.** Given `FreyHasGaloisRep`,
at every odd good prime `p` outside its finite set, the trace of a Frobenius at `p` is `a_p`, and `p ∣ a_p` exactly when
`p ∣ deuring ((p − 1)/2) A B`. -/
theorem freyGaloisRep_supersingular {A B : ℤ} (h : FreyHasGaloisRep A B) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime)
      (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ),
      Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
      ∀ p, (hp : p.Prime) → p ∉ S → p ≠ 2 → (freyAB (A : ZMod p) (B : ZMod p)).Δ ≠ 0 →
        ∀ σ, RH.GluedGenus.IsFrobeniusAt σ p →
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
              algebraMap ℚ (PadicAlgCl ℓ) ((freyAB A B).apOfModel p : ℚ) ∧
            ((p : ℤ) ∣ (freyAB A B).apOfModel p ↔ (p : ℤ) ∣ deuring ((p - 1) / 2) A B) := by
  obtain ⟨ℓ, hℓ, ρ, S, hcont, htr⟩ := h
  refine ⟨ℓ, hℓ, ρ, S, hcont, fun p hp hS hp2 hΔ σ hσ => ⟨htr p hp hS σ hσ, ?_⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  exact apOfModel_freyAB_dvd_iff hp2 A B hΔ

/-! ## Frey and Hellegouarch: the valuations of `Δ` and Serre's level -/

/-- Serre's level of the mod-`p` representation of a semistable minimal `W`: the product of the primes `q ∣ Δ` with
`p ∤ v_q(Δ)` (Ribet removes the others). -/
def serreLevel (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  ∏ q ∈ W.Δ.natAbs.primeFactors with ¬ p ∣ padicValNat q W.Δ.natAbs, q

/-- `v_q(Δ) + v_q(2⁸) = 2p · v_q(abc)` for the FLT tree's Frey curve. -/
theorem padicValNat_freyΔ (P : FreyPackage) (q : ℕ) [Fact q.Prime] :
    padicValNat q P.freyCurveInt.Δ.natAbs + padicValNat q (2 ^ 8) =
      2 * P.p * padicValNat q (P.a * P.b * P.c).natAbs := by
  have h := congrArg Int.natAbs (freyCurveInt_Δ P)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow] at h
  norm_num at h
  have hΔ : P.freyCurveInt.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (freyCurveInt_Δ_ne_zero P)
  have habc : (P.a * P.b * P.c).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr P.habc0
  have := congrArg (padicValNat q) h
  rw [padicValNat.mul (by norm_num) hΔ, padicValNat.pow, padicValNat.pow] at this
  rw [show (2 : ℕ) ^ 8 = 256 by norm_num]
  rw [add_comm, this]
  ring

/-- **Frey–Hellegouarch.** At an odd prime `q`, `v_q(Δ(freyCurveInt P)) = 2p · v_q(abc)`: divisible by `p`, so Ribet
removes `q` from the level. -/
theorem p_dvd_padicValNat_freyΔ (P : FreyPackage) {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) :
    P.p ∣ padicValNat q P.freyCurveInt.Δ.natAbs := by
  have h := padicValNat_freyΔ P q
  have h0 : padicValNat q (2 ^ 8) = 0 := padicValNat.eq_zero_of_not_dvd fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp (hq.out.dvd_of_dvd_pow hd))
  rw [h0, add_zero] at h
  rw [h]
  exact ⟨2 * padicValNat q (P.a * P.b * P.c).natAbs, by ring⟩

/-- At `2`, `v_2(Δ) + 8 = 2p · v_2(abc)`, and `p ∤ v_2(Δ)` since `p ∤ 8`: `2` stays in the level. -/
theorem not_p_dvd_padicValNat_two_freyΔ (P : FreyPackage) :
    ¬ P.p ∣ padicValNat 2 P.freyCurveInt.Δ.natAbs := by
  have h := padicValNat_freyΔ P 2
  rw [padicValNat.prime_pow] at h
  intro hd
  have h8 : P.p ∣ 8 := by
    have : P.p ∣ 2 * P.p * padicValNat 2 (P.a * P.b * P.c).natAbs := ⟨2 * padicValNat 2 (P.a * P.b * P.c).natAbs, by ring⟩
    rw [← h] at this
    exact (Nat.dvd_add_right hd).mp this
  have h2 : P.p = 2 := (Nat.prime_dvd_prime_iff_eq P.pp Nat.prime_two).mp
    (P.pp.dvd_of_dvd_pow (show P.p ∣ 2 ^ 3 by simpa using h8))
  have := P.hp5
  omega

/-- **Serre's level of the Frey curve is `2`.** -/
theorem serreLevel_frey (P : FreyPackage) : serreLevel P.freyCurveInt P.p = 2 := by
  have hΔ : P.freyCurveInt.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (freyCurveInt_Δ_ne_zero P)
  have hset : (P.freyCurveInt.Δ.natAbs.primeFactors.filter
      fun q => ¬ P.p ∣ padicValNat q P.freyCurveInt.Δ.natAbs) = {2} := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hq, -, -⟩, hnd⟩
      by_contra hq2
      have : Fact q.Prime := ⟨hq⟩
      exact hnd (p_dvd_padicValNat_freyΔ P hq2)
    · rintro rfl
      refine ⟨⟨Nat.prime_two, ?_, hΔ⟩, not_p_dvd_padicValNat_two_freyΔ P⟩
      have h2 : ((2 : ℕ) : ℤ) ∣ P.freyCurveInt.Δ :=
        (dvd_freyΔ_iff P Nat.prime_two).mpr (((two_dvd_b P).mul_left _).mul_right _)
      exact Int.natCast_dvd.mp h2
  rw [serreLevel, Finset.prod_filter, ← Finset.prod_filter, hset, Finset.prod_singleton]

/-- The FLT tree's integral Frey curve is semistable in its sense (`IsSemistableModel`). -/
theorem isSemistableModel_frey (P : FreyPackage) : P.freyCurveInt.IsSemistableModel :=
  fun _ hq hqΔ => not_dvd_freyc₄ P hq ((dvd_freyΔ_iff P hq).mp hqΔ)

/-- `W` has full rational `2`-torsion: its two-torsion polynomial over `ℚ` splits. -/
def FullRationalTwoTorsion (W : WeierstrassCurve ℤ) : Prop :=
  ∃ e₁ e₂ e₃ : ℚ, (W.baseChange ℚ).twoTorsionPolynomial.toPoly =
    Polynomial.C 4 * ((Polynomial.X - Polynomial.C e₁) * (Polynomial.X - Polynomial.C e₂) *
      (Polynomial.X - Polynomial.C e₃))

/-- The Frey curve has full rational `2`-torsion: roots `0`, `aᵖ/4`, `−bᵖ/4`. -/
theorem fullRationalTwoTorsion_frey (P : FreyPackage) : FullRationalTwoTorsion P.freyCurveInt := by
  refine ⟨0, (P.a : ℚ) ^ P.p / 4, -((P.b : ℚ) ^ P.p / 4), ?_⟩
  rw [freyCurveInt_baseChange]
  apply Polynomial.funext
  intro x
  simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, FreyPackage.freyCurve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub]
  ring

/-! ## Modularity and Ribet (stated) and the chain to Fermat -/

/-- **Modularity of semistable curves** (Wiles; Taylor–Wiles), in the FLT tree's terms: a semistable integral model with
`Δ ≠ 0` is modular of level `rad(Δ)`, its conductor. Stated, not proved. -/
def SemistableModularity : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → W.IsSemistableModel →
    W.IsModularModelOfLevel (radical W.Δ.natAbs)

/-- **Mazur and Ribet** (Serre's `ε`-conjecture, as used for Fermat): for a modular, semistable, globally minimal `W`
with full rational `2`-torsion and a prime `p ≥ 5`, the mod-`p` representation (irreducible by Mazur) comes from a
normalized weight-2 eigenform of level `serreLevel W p`. Stated, not proved. -/
def MazurRibet : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime → 5 ≤ p → W.Δ ≠ 0 → W.IsSemistableModel →
    Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal W → FullRationalTwoTorsion W → W.IsModularModel →
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 (serreLevel W p)) 2, f.IsNormalizedEigenform

/-- **No weight-2 eigenform on `Γ₀(2)`**: `S₂(Γ₀(2)) = 0` (`X₀(2)` has genus `0`). Stated, not proved. -/
def NoLevelTwo : Prop :=
  ∀ f : CuspForm (CongruenceSubgroup.Gamma0 2) 2, ¬ f.IsNormalizedEigenform

/-- **The chain: modularity, Mazur–Ribet and `S₂(Γ₀(2)) = 0` leave no Frey package.** The Frey curve of a Frey package is
semistable, globally minimal, with full rational `2`-torsion (all proved here), so it is modular of level `rad(abc)`;
Ribet moves it to Serre's level, which is `2` (`serreLevel_frey`); there is no eigenform there. -/
theorem no_freyPackage (hMod : SemistableModularity) (hRib : MazurRibet) (hTwo : NoLevelTwo) (P : FreyPackage) :
    False := by
  have hΔ := freyCurveInt_Δ_ne_zero P
  have hss := isSemistableModel_frey P
  have hmod : P.freyCurveInt.IsModularModel :=
    ⟨_, RH.AbcRow.radical_pos _, hMod _ hΔ hss⟩
  have h := hRib _ P.p P.pp P.hp5 hΔ hss (isGloballyMinimal_frey P) (fullRationalTwoTorsion_frey P) hmod
  rw [serreLevel_frey] at h
  obtain ⟨f, hf⟩ := h
  exact hTwo f hf

end RH.FreyStitch
