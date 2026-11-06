-- VENDORED from intake/raw/plans_2026-11-01/packing/MassFormula.lean@3fa75e06 (whole file; commit 3fa75e06, Eichler mass formula at 41/83/167): the module laid out at Gate A as Plans.Nov01.MassFormula, minus the
-- declarations frozen in ['Def_RH_Lattice_MassFormula'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_RH_Thesis_Cert41
import Definitions.Def_RH_Thesis_Cert83
import Definitions.Def_RH_Lattice_MassFormula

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













/-! ## p = 83 (sealed `Def_RH_Thesis_Cert83`: `RH.Thesis.Cert83.brandt`, `.mass`) -/













/-! ## p = 167 (sealed `Def_RH_Thesis_Ramanujan167`) -/




/-! ## The mass formula -/

theorem mass_aut41_vendored : ∀ i, mass41 i * aut41 i = 12 := by decide +kernel
theorem mass_aut83_vendored : ∀ i, mass83 i * aut83 i = 12 := by decide +kernel
theorem mass_aut167_vendored : ∀ i, RH.Thesis.Ramanujan167.mass167 i * aut167 i = 12 := by decide +kernel

theorem eichler41_vendored : ∑ i, (1 : ℚ) / (aut41 i : ℚ) = ((41 : ℚ) - 1) / 24 := by decide +kernel
theorem eichler83_vendored : ∑ i, (1 : ℚ) / (aut83 i : ℚ) = ((83 : ℚ) - 1) / 24 := by decide +kernel
theorem eichler167_vendored : ∑ i, (1 : ℚ) / (aut167 i : ℚ) = ((167 : ℚ) - 1) / 24 := by decide +kernel

theorem massDiv41_vendored : ∑ i, (mass41 i : ℚ) / 12 = ((41 : ℚ) - 1) / 24 := by decide +kernel
theorem massDiv83_vendored : ∑ i, (mass83 i : ℚ) / 12 = ((83 : ℚ) - 1) / 24 := by decide +kernel
theorem massDiv167_vendored :
    ∑ i, (RH.Thesis.Ramanujan167.mass167 i : ℚ) / 12 = ((167 : ℚ) - 1) / 24 := by decide +kernel

/-- Integer form: `Σ mass = (p − 1)/2`. -/
theorem massSum41_vendored : ∑ i, mass41 i = 20 := by decide +kernel
theorem massSum83_vendored : ∑ i, mass83 i = 41 := by decide +kernel
theorem massSum167_vendored : ∑ i, RH.Thesis.Ramanujan167.mass167 i = 83 := by decide +kernel

/-! ## Self-adjointness and the photon -/

theorem selfAdjoint41_vendored : diagonal mass41 * brandt41 = (diagonal mass41 * brandt41)ᵀ := by decide +kernel
theorem selfAdjoint83_vendored : diagonal mass83 * brandt83 = (diagonal mass83 * brandt83)ᵀ := by decide +kernel
theorem selfAdjoint167_vendored :
    diagonal RH.Thesis.Ramanujan167.mass167 * RH.Thesis.Ramanujan167.brandt167
      = (diagonal RH.Thesis.Ramanujan167.mass167 * RH.Thesis.Ramanujan167.brandt167)ᵀ := by
  decide +kernel

theorem rowSum41_vendored : brandt41 *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel
theorem rowSum83_vendored : brandt83 *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel
theorem rowSum167_vendored : RH.Thesis.Ramanujan167.brandt167 *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel

/-! ## Frobenius-swapped pairs -/




theorem pairs41_vendored : swappedPairs frob41 = 0 := by decide +kernel
theorem pairs83_vendored : swappedPairs frob83 = 1 := by decide +kernel
theorem pairs167_vendored : swappedPairs RH.Thesis.Ramanujan167.frob167 = 2 := by decide +kernel

/-- Frobenius is a symmetry of the graph at 41 (trivially) and 83 (the swap of `ssJ 2`, `ssJ 3`). -/
theorem frob83_comm_vendored : brandt83.submatrix frob83 frob83 = brandt83 := by decide +kernel

/-! ## Ogg's list, as data -/




theorem monsterPrimes_prime_vendored : ∀ p ∈ monsterPrimes, p.Prime := by decide +kernel

/-- 41 is a Monster prime (so `X₀(41)⁺` has genus 0, by Ogg); 83 and 167 are not (genus 1 and 2). -/
theorem ogg_membership_vendored : 41 ∈ monsterPrimes ∧ 83 ∉ monsterPrimes ∧ 167 ∉ monsterPrimes := by
  decide +kernel

/-- The Cunningham chain 41 → 83 → 167 and the three pair counts 0, 1, 2 together. -/
theorem chain_and_pairs_vendored :
    Nat.Prime 41 ∧ Nat.Prime 83 ∧ Nat.Prime 167 ∧ 83 = 2 * 41 + 1 ∧ 167 = 2 * 83 + 1 ∧
      swappedPairs frob41 = 0 ∧ swappedPairs frob83 = 1 ∧
      swappedPairs RH.Thesis.Ramanujan167.frob167 = 2 :=
  ⟨by norm_num, by norm_num, by norm_num, rfl, rfl, pairs41_vendored, pairs83_vendored, pairs167_vendored⟩

end RH.Thesis.PackingMass
