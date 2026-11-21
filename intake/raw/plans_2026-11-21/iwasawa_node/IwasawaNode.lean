import Core
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# IwasawaNode: the Iwasawa-tower count in place of the Brandt towers, through the icosian field

Tom, 2026-11-21: "we shoud really change the brandt towers to Iwasawa towers", "via the iconsin", "Build the Iwasawa node".

The record's tower doors (`RH.BrandtLatch.riemannHypothesis_of_pencil_limit`, `riemannHypothesis_of_intertwining_limit`)
run along Brandt modules at growing prime levels; each level is a new spectrum, and the levels' forms tend to Serre's average
law, not to `ζ`'s Weil form. The outside tree (alpo.ge, read as text) runs along the 2-power cyclotomic (Iwasawa) tower
instead: its top input `VWin` bounds the Galois-cohomology lengths `len(E, l, e)` (the `ℤ_l`-length of `Ш¹(E, ℚ_l/ℤ_l(e))`) of
the Tate twists over the number fields `E` cut out of `ℚ(ζ_N)`, `2^{e+2} ∣ N`, page by page. This file states that count on
our objects and wires it into the alpo skeleton's core.

* `IsChiField`, `WinPair`, `PageN`, `VVle`, `VAt`, `VWinAt`, `VWin`: the outside tree's definitions
  (`CharacterBoxes/ExistsPageN.lean`), Mathlib objects and our `PChar`, with the lengths an input (`ShaInput`): the tree
  defines them from its own continuous Galois cohomology (`Formalism/GaloisCohomology/Statement.lean:75–78`), which is not in
  this repository; the choice of algebraic closure and place data is absorbed into the input.
* Through the icosian field: `IsIcosianChiField` adds `√5 ∈ E`; such fields occur exactly in the towers of the `ψ` whose cyclic
  group contains `χ₅` (the golden level, `ℚ(√5) ⊂ ℚ(ζ₅)`, the icosians' field). `VWinIcosian`, `vWinIcosian_of_vWin`.
* The nodes, as named statements (no `sorry`): `IwasawaCount S` (the count, `VWin S`), `UnitLink S` (the count gives the
  per-unit inequality at every cyclic level: the outside tree's `each_unit_bound_statement` with `ChainTied`), `HostSupply`
  (a good host on windows at every level: the tree's `HostConditions.c`, a pointwise or mean-square bound over the family of
  host characters).
* The doors (proved): `windowBound_of_iwasawa`, `everyCharacter_of_iwasawa` (`EveryCharacter` is the GRH root's statement),
  `riemannHypothesis_of_iwasawa`, through `RH.AlpoSkeleton.Core.windowBound_of_nodes` and the proved windowed Landau step.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IwasawaNode

open RH.AlpoSkeleton RH.AlpoSkeleton.Core NumberField

/-- **The Galois-cohomology lengths, as an input.** `len E l e` stands for the `ℤ_l`-length of `Ш¹(E, ℚ_l/ℤ_l(e))`, the
Tate–Shafarevich group of the `e`-th Tate twist (`⊤` when infinite). On the proof path it is the quantity the Iwasawa-tower
count bounds; it is not defined in this repository. -/
structure ShaInput where
  len : (E : Type) → [Field E] → [NumberField E] → ℕ → ℤ → ℕ∞

variable (S : ShaInput)

/-- **The count at a field.** The lengths of the twists `1 ≤ e < t` are finite at every prime `l`, and
`Σ_{l ∈ T} log l · Σ_{1 ≤ e < t} len(E, l, e) ≤ B` for every finite set `T` of primes. On the proof path it is the size of the
cohomological data at one page of the tower. -/
def VVle (E : Type) [Field E] [NumberField E] (t : ℕ) (B : ℝ) : Prop :=
  (∀ l : ℕ, l.Prime → ∀ e : ℕ, 0 < e → e < t → S.len E l e ≠ ⊤) ∧
    ∀ T : Finset Nat.Primes,
      ∑ l ∈ T, Real.log (l : ℕ) * ∑ e ∈ Finset.Ico 1 t, ((S.len E (l : ℕ) e).toNat : ℝ) ≤ B

/-- `VVle` is monotone: fewer twists and a larger bound. -/
theorem VVle.mono {E : Type} [Field E] [NumberField E] {t t' : ℕ} {B B' : ℝ} (h : VVle S E t B) (ht : t' ≤ t)
    (hB : B ≤ B') : VVle S E t' B' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l hl e he1 he2 => h1 l hl e he1 (lt_of_lt_of_le he2 ht), fun T => le_trans ?_ ((h2 T).trans hB)⟩
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => by positivity
  simp only [Finset.mem_Ico] at he ⊢
  omega

/-- **The tower's fields.** `E` embeds in `ℚ(ζ_N)` with `2^{e+2}, ψ.N, q, d ∣ N` as the fixed field of the residues `a` with
`a ≡ ±1 (mod 2^{e+2})`, `ψ(a) = 1`, `(a/q) = (a/d) = 1`. On the proof path these are the pages of the 2-power cyclotomic
(Iwasawa) tower over the level of `ψ`, twisted by the auxiliary primes `q`, `d`. -/
def IsChiField (ψ : PChar) (e q d : ℕ) (E : Type) [Field E] [NumberField E] : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (j : E →ₐ[ℚ] CyclotomicField N ℚ) (ζ : CyclotomicField N ℚ),
    2 ^ (e + 2) ∣ N ∧ ψ.N ∣ N ∧ q ∣ N ∧ d ∣ N ∧ IsPrimitiveRoot ζ N ∧
    ∀ (τ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) (a : ℕ), τ ζ = ζ ^ a →
      ((∀ x : E, τ (j x) = j x) ↔
        (a ≡ 1 [MOD 2 ^ (e + 2)] ∨ a + 1 ≡ 0 [MOD 2 ^ (e + 2)]) ∧ ψ.val a = 1 ∧
          jacobiSym (a : ℤ) q = 1 ∧ jacobiSym (a : ℤ) d = 1)

/-- **Through the icosian field.** A tower field containing `√5`, that is containing the icosians' field `ℚ(√5)`. On the proof
path it restricts the tower to the golden level's (`χ₅ ∈ ⟨ψ⟩`). -/
def IsIcosianChiField (ψ : PChar) (e q d : ℕ) (E : Type) [Field E] [NumberField E] : Prop :=
  IsChiField ψ e q d E ∧ ∃ r : E, r ^ 2 = 5

/-- The auxiliary primes of a window: `q ≡ 3 (mod 8)`, `d ≡ 7 (mod 16)` of sizes `log q ≈ Y^{ε/5}`, `log d ≈ Y^{ε/5} log² Y`,
`q ∣ d + 1`, and every odd prime `≤ Y^{ε/5}` dividing `d + 1`. -/
structure WinPair (eps Y : ℝ) (q d : ℕ) : Prop where
  q_prime : q.Prime
  q_mod : q % 8 = 3
  q_lo : Y ^ (eps / 5) / 2 < Real.log q
  q_up : Real.log q ≤ Y ^ (eps / 5)
  d_prime : d.Prime
  d_mod : d % 16 = 7
  d_lo : Y ^ (eps / 5) * Real.log Y ^ 2 / 2 < Real.log d
  d_up : Real.log d ≤ Y ^ (eps / 5) * Real.log Y ^ 2
  d_q : q ∣ d + 1
  d_small : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℝ) ≤ Y ^ (eps / 5) → p ∣ d + 1

/-- The page of the tower at `x`: `x^{2+8ε} ≤ 2^e ≤ 2 x^{2+8ε}`. -/
def PageN (eps x : ℝ) (e : ℕ) : Prop := x ^ (2 + 8 * eps) ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 * x ^ (2 + 8 * eps)

/-- The count at the page `e` and point `x`: every tower field has `VVle E ⌊x^{Ct}⌋ √(exp(x^ε))`. -/
def VAt (ψ : PChar) (eps Ct : ℝ) (q d e : ℕ) (x : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], IsChiField ψ e q d E → VVle S E ⌊x ^ Ct⌋₊ (Real.sqrt (Real.exp (x ^ eps)))

/-- The count at the icosian pages only. -/
def VAtIcosian (ψ : PChar) (eps Ct : ℝ) (q d e : ℕ) (x : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], IsIcosianChiField ψ e q d E →
    VVle S E ⌊x ^ Ct⌋₊ (Real.sqrt (Real.exp (x ^ eps)))

/-- **The count on windows at `ψ`**: for every small `ε` and every choice of pages, beyond some `X₀` every window pair `q, d`
has a window `[Y, Y²]` on which the count holds at the pages. -/
def VWinAt (ψ : PChar) (Ct : ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∀ e : ℝ → ℕ, (∀ x ≥ (1 : ℝ), PageN eps x (e x)) →
    ∃ J : ℝ, 1 ≤ J ∧ ∃ X0 : ℝ, ∀ X ≥ X0, ∀ q d : ℕ, WinPair eps (X ^ (1 / J)) q d →
      ∃ Y : ℝ, X ^ (1 / J) ≤ Y ∧ Y ^ (2 : ℝ) ≤ X ∧ ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (2 : ℝ) → VAt S ψ eps Ct q d (e x) x

/-- The same on the icosian pages. -/
def VWinAtIcosian (ψ : PChar) (Ct : ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∀ e : ℝ → ℕ, (∀ x ≥ (1 : ℝ), PageN eps x (e x)) →
    ∃ J : ℝ, 1 ≤ J ∧ ∃ X0 : ℝ, ∀ X ≥ X0, ∀ q d : ℕ, WinPair eps (X ^ (1 / J)) q d →
      ∃ Y : ℝ, X ^ (1 / J) ≤ Y ∧ Y ^ (2 : ℝ) ≤ X ∧ ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (2 : ℝ) →
        VAtIcosian S ψ eps Ct q d (e x) x

/-- **The Iwasawa-tower count** (the outside tree's `VWin`, constant `401`). -/
def VWin : Prop := ∀ ψ : PChar, VWinAt S ψ 401

/-- The count through the icosian field. -/
def VWinIcosian : Prop := ∀ ψ : PChar, VWinAtIcosian S ψ 401

/-- The count gives its icosian part. -/
theorem vWinIcosian_of_vWin (h : VWin S) : VWinIcosian S := by
  intro ψ eps he he' e hpage
  obtain ⟨J, hJ, X0, hX⟩ := h ψ eps he he' e hpage
  refine ⟨J, hJ, X0, fun X hX0 q d hw => ?_⟩
  obtain ⟨Y, h1, h2, hY⟩ := hX X hX0 q d hw
  exact ⟨Y, h1, h2, fun x hx1 hx2 E _ _ hE => hY x hx1 hx2 E hE.1⟩

/-! ## The nodes and the doors -/

/-- **Node: the count.** -/
def IwasawaCount : Prop := VWin S

/-- **Node: the link.** The count gives the per-unit inequality of the core at every cyclic level (the outside tree's
`each_unit_bound_statement` composed with `ChainTied`'s existence). -/
def UnitLink : Prop := VWin S → ∀ ψ : PChar, UnitBoundOnWindows ψ

/-- **Node: the hosts.** A good real host on windows at every cyclic level (the outside tree's `HostConditions.c`: a
pointwise or a mean-square bound over the family of host characters). -/
def HostSupply : Prop := ∀ ψ : PChar, HostOnWindows ψ

/-- **With the lengths abstract, the count is free.** For the zero lengths `VWin` holds (`J = 2`, `Y = √X`), so the split into
`IwasawaCount` and `UnitLink` carries content only for the true lengths (the outside tree's `shaLen`); for any other input
`UnitLink` alone is the whole node. -/
theorem iwasawaCount_zero : IwasawaCount ⟨fun _ _ _ _ _ => 0⟩ := by
  intro ψ eps _ _ e _
  refine ⟨2, by norm_num, 1, fun X hX q d _ => ⟨X ^ ((1 : ℝ) / 2), le_rfl, ?_, fun x _ _ E _ _ _ => ⟨?_, fun T => ?_⟩⟩⟩
  · rw [← Real.rpow_mul (by linarith)]; norm_num
  · intro l _ e _ _; simp
  · simp only [ENat.toNat_zero, Nat.cast_zero, Finset.sum_const_zero, mul_zero]
    positivity

/-- **Door: the Iwasawa tower gives the bound on windows (N4).** -/
theorem windowBound_of_iwasawa (hV : IwasawaCount S) (hL : UnitLink S) (hH : HostSupply) : WindowBound :=
  windowBound_of_nodes hH (hL hV)

/-- **Door: the Iwasawa tower gives `EveryCharacter`**, the GRH root's statement, through the proved windowed Landau step. -/
theorem everyCharacter_of_iwasawa (hV : IwasawaCount S) (hL : UnitLink S) (hH : HostSupply) :
    RH.AlpoClose.EveryCharacter :=
  imprimitive (zeroFreeAll_of_windows formB_strip_cyc (windowBound_of_iwasawa S hV hL hH))

/-- **Door: the Iwasawa tower gives Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_iwasawa (hV : IwasawaCount S) (hL : UnitLink S) (hH : HostSupply) :
    RiemannHypothesis :=
  RH.AlpoClose.riemannHypothesis_of_everyCharacter (everyCharacter_of_iwasawa S hV hL hH)

end RH.IwasawaNode

end

#print axioms RH.IwasawaNode.VVle.mono
#print axioms RH.IwasawaNode.vWinIcosian_of_vWin
#print axioms RH.IwasawaNode.iwasawaCount_zero
#print axioms RH.IwasawaNode.windowBound_of_iwasawa
#print axioms RH.IwasawaNode.everyCharacter_of_iwasawa
#print axioms RH.IwasawaNode.riemannHypothesis_of_iwasawa
