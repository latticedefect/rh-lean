import Mathlib
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_RH_Thesis_Cert41
import Definitions.Def_RH_Thesis_Cert83

/-!
# The Eichler mass formula `Σ 1/|Aut(E)| = (p − 1)/24` at p = 41, 83, 167, with the photon

Tom: "8 and 24... are the densest", "yeah go".  Packing intake, Task 2 (Brandt side).

Sources of the literals (nothing here is re-derived from quaternion orders):
* p = 167: the sealed `Definitions/Def_RH_Thesis_Ramanujan167.lean` (`brandt167`, `mass167`, `frob167`),
  imported, not copied.
* p = 83 and p = 41: the sealed `Definitions/Def_RH_Thesis_Cert83.lean` and `Def_RH_Thesis_Cert41.lean`
  (`RH.Thesis.Cert83.brandt/mass`, `RH.Thesis.Cert41.brandt/mass`; Sage `BrandtModule(p).hecke_matrix(2)` and Eichler
  weights `12/|Aut(E)|`, in the row order of those files), imported, not copied.

## What is proved (all `decide +kernel`, kernel-checked)
For each p ∈ {41, 83, 167}: with `aut p i = |Aut(E_i)|` (the automorphism group order of the i-th supersingular curve,
4 at j = 1728, 6 at j = 0, 2 otherwise; recorded as data, with `mass i * aut i = 12` checked against the file's weights)
* `eichler_p`: `Σ_i 1/|Aut(E_i)| = (p − 1)/24`  (the Eichler–Deuring mass formula, at p),
* `massDiv_p`: `Σ_i mass_i/12 = (p − 1)/24`  (the same sum in the weight normalisation of the Cert files),
* `selfAdjoint_p`: `diag(mass) * B₂(p)` is symmetric (B₂(p) is self-adjoint for the mass inner product),
* `rowSum_p`: `B₂(p) · 1 = 3 · 1`  (the photon: the all-ones vector is an eigenvector with eigenvalue 1 + 2 = 3),
* `pairs_p`: the number of Frobenius-swapped supersingular pairs is 0, 1, 2 for p = 41, 83, 167.

## Classical context (NOT proved here; quoted as documentation)
* **Ogg's theorem** (Ogg 1974, the "monstrous moonshine" observation): the Atkin–Lehner quotient `X₀(p)⁺` has genus 0
  iff `p` divides the order of the Monster group, i.e. iff `p ∈ {2,3,5,7,11,13,17,19,23,29,31,41,47,59,71}` (the 15
  supersingular primes).  41 is in the list; 83 and 167 are not.  Below, `monsterPrimes` records the list as data and
  the three membership facts are checked; that the list is the genus-0 list is Ogg's theorem and is not formalised.
* **Genera of `X₀(p)⁺`** along the Cunningham chain 41 → 83 → 167 (83 = 2·41 + 1, 167 = 2·83 + 1): 0, 1, 2.  The genera
  of `X₀(p)` itself are 3, 7, 14 (= number of supersingular j's minus 1, for 83 and 167; the same count gives 3 at 41).
  The genus of `X₀(p)⁺` agrees, at these three primes, with the number of Frobenius-swapped supersingular pairs
  (conjugate `j, j^p` in `𝔽_{p²} ∖ 𝔽_p`): 0 at 41 (all four `j` lie in `𝔽₄₁`), 1 at 83, 2 at 167.  That count is
  proved below from the Sage data (`pairs_p`); that it equals the genus is an observation on these three primes (Sage),
  not a theorem here.  The genera themselves are classical tables, not formalised.
-/

set_option autoImplicit false

namespace RH.Thesis.PackingMass

open Matrix

/-! ## p = 41 (sealed `Def_RH_Thesis_Cert41`: `RH.Thesis.Cert41.brandt`, `.mass`) -/

abbrev brandt41 := RH.Thesis.Cert41.brandt
abbrev mass41 := RH.Thesis.Cert41.mass


/-- `|Aut(E_i)|` at p = 41 (j = 0 has 6, the other three have 2). -/
def aut41 : Fin 4 → ℕ := ![6, 2, 2, 2]

/-- Frobenius `j ↦ j⁴¹` is the identity: all four supersingular `j` lie in `𝔽₄₁`. -/
def frob41 : Equiv.Perm (Fin 4) := 1

/-! ## p = 83 (sealed `Def_RH_Thesis_Cert83`: `RH.Thesis.Cert83.brandt`, `.mass`) -/

abbrev brandt83 := RH.Thesis.Cert83.brandt
abbrev mass83 := RH.Thesis.Cert83.mass


/-- `|Aut(E_i)|` at p = 83 (j = 1728 has 4, j = 0 has 6, the other six have 2). -/
def aut83 : Fin 8 → ℕ := ![4, 2, 2, 2, 2, 2, 2, 6]

/-- Frobenius on the supersingular `j`'s of 83: the swap of the two non-`𝔽₈₃` ones (`Cert83.frob83`). -/
def frob83 : Equiv.Perm (Fin 8) := Equiv.swap 2 3

/-! ## p = 167 (sealed `Def_RH_Thesis_Ramanujan167`) -/

open RH.Thesis.Ramanujan167 in
/-- `|Aut(E_i)|` at p = 167 (j = 1728 has 4, j = 0 has 6, the other thirteen have 2). -/
def aut167 : Fin 15 → ℕ := ![4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2]

/-! ## The mass formula -/

theorem mass_aut41 : ∀ i, mass41 i * aut41 i = 12 := by decide +kernel
theorem mass_aut83 : ∀ i, mass83 i * aut83 i = 12 := by decide +kernel
theorem mass_aut167 : ∀ i, RH.Thesis.Ramanujan167.mass167 i * aut167 i = 12 := by decide +kernel

theorem eichler41 : ∑ i, (1 : ℚ) / (aut41 i : ℚ) = ((41 : ℚ) - 1) / 24 := by decide +kernel
theorem eichler83 : ∑ i, (1 : ℚ) / (aut83 i : ℚ) = ((83 : ℚ) - 1) / 24 := by decide +kernel
theorem eichler167 : ∑ i, (1 : ℚ) / (aut167 i : ℚ) = ((167 : ℚ) - 1) / 24 := by decide +kernel

theorem massDiv41 : ∑ i, (mass41 i : ℚ) / 12 = ((41 : ℚ) - 1) / 24 := by decide +kernel
theorem massDiv83 : ∑ i, (mass83 i : ℚ) / 12 = ((83 : ℚ) - 1) / 24 := by decide +kernel
theorem massDiv167 :
    ∑ i, (RH.Thesis.Ramanujan167.mass167 i : ℚ) / 12 = ((167 : ℚ) - 1) / 24 := by decide +kernel

/-- Integer form: `Σ mass = (p − 1)/2`. -/
theorem massSum41 : ∑ i, mass41 i = 20 := by decide +kernel
theorem massSum83 : ∑ i, mass83 i = 41 := by decide +kernel
theorem massSum167 : ∑ i, RH.Thesis.Ramanujan167.mass167 i = 83 := by decide +kernel

/-! ## Self-adjointness and the photon -/

theorem selfAdjoint41 : diagonal mass41 * brandt41 = (diagonal mass41 * brandt41)ᵀ := by decide +kernel
theorem selfAdjoint83 : diagonal mass83 * brandt83 = (diagonal mass83 * brandt83)ᵀ := by decide +kernel
theorem selfAdjoint167 :
    diagonal RH.Thesis.Ramanujan167.mass167 * RH.Thesis.Ramanujan167.brandt167
      = (diagonal RH.Thesis.Ramanujan167.mass167 * RH.Thesis.Ramanujan167.brandt167)ᵀ := by
  decide +kernel

theorem rowSum41 : brandt41 *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel
theorem rowSum83 : brandt83 *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel
theorem rowSum167 : RH.Thesis.Ramanujan167.brandt167 *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel

/-! ## Frobenius-swapped pairs -/

/-- Number of 2-cycles of an involution on `Fin n`: moved points over two. -/
def swappedPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => σ i ≠ i).card / 2

theorem pairs41 : swappedPairs frob41 = 0 := by decide +kernel
theorem pairs83 : swappedPairs frob83 = 1 := by decide +kernel
theorem pairs167 : swappedPairs RH.Thesis.Ramanujan167.frob167 = 2 := by decide +kernel

/-- Frobenius is a symmetry of the graph at 41 (trivially) and 83 (the swap of `ssJ 2`, `ssJ 3`). -/
theorem frob83_comm : brandt83.submatrix frob83 frob83 = brandt83 := by decide +kernel

/-! ## Ogg's list, as data -/

/-- The 15 primes dividing `|Monster|` (= the supersingular primes), as recorded data. -/
def monsterPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

theorem monsterPrimes_prime : ∀ p ∈ monsterPrimes, p.Prime := by decide +kernel

/-- 41 is a Monster prime (so `X₀(41)⁺` has genus 0, by Ogg); 83 and 167 are not (genus 1 and 2). -/
theorem ogg_membership : 41 ∈ monsterPrimes ∧ 83 ∉ monsterPrimes ∧ 167 ∉ monsterPrimes := by
  decide +kernel

/-- The Cunningham chain 41 → 83 → 167 and the three pair counts 0, 1, 2 together. -/
theorem chain_and_pairs :
    Nat.Prime 41 ∧ Nat.Prime 83 ∧ Nat.Prime 167 ∧ 83 = 2 * 41 + 1 ∧ 167 = 2 * 83 + 1 ∧
      swappedPairs frob41 = 0 ∧ swappedPairs frob83 = 1 ∧
      swappedPairs RH.Thesis.Ramanujan167.frob167 = 2 :=
  ⟨by norm_num, by norm_num, by norm_num, rfl, rfl, pairs41, pairs83, pairs167⟩

end RH.Thesis.PackingMass
