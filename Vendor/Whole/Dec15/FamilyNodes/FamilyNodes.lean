import Vendor.Whole.Dec15.FamilyNodes.QuadDescent
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Theorems.Thm_RH_GluedGenus_HasGaloisRep_congr
import Theorems.Thm_RH_GluedGenus_holonomyOver_of_transfer

/-!
# The family's Frobenius equation, with its open nodes named

`RH.ShtukaFamily.globalHolonomy_of_5040` gives `GlobalHolonomy S.G` for every member `S : Shtuka k` (rank `8k`) from
three nodes: `QuadraticDescent (8k) ℓ`, a unitary transfer with grh-compact's theorem over every `ℚ(√-D)`, and
`Twist5040 ℓ S.G`. Here the first node is cut down with what `QuadDescent` proves:
* the photon needs no descent (`photon_woven`);
* a matter system strongly irreducible over some `ℚ(√-D₀)` descends (`hasGaloisRep_of_stronglyIrreducible`);
* what is left is the descent for the matter systems that are **not** strongly irreducible over any `ℚ(√-D₀)`
  (`ReducibleDescent`).

`globalHolonomy_of_family_nodes` and `globalHolonomy_of_unitary_nodes` are the two wired forms. Their hypotheses are
exactly the open part of the family's Frobenius equation:
* `htr` (the transfer, `UnitaryTransfer`, with grh-compact's theorem over `ℚ(√-D, ζ₅₀₄₀)`: `UnitaryHolonomy5040`; or over
  `ℚ(√-D)`: `UnitaryHolonomyAt`). Open. `UnitaryGenus` is data: a degenerate datum can satisfy it (as `transfer_rank8`'s
  one-class `unitaryE8` does), so a proof of it must name the real genus of `L ⊗ 𝒪_E` (see the notes);
* `htw` (`Twist5040`, the existence through the `ζ₅₀₄₀` layer). Open. Its uniqueness half is `TwistStitch`;
* `hred` (`ReducibleDescent`). Open: the reducible case of the quadratic descent. At rank 8 it holds (only the photon,
  `reducibleDescent_one`); at rank 16 the matter `Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ …` is reducible, so it is the case that matters.
-/

set_option autoImplicit false

namespace RH.FamilyNodes

open RH.GluedGenus RH.ShtukaFamily

variable {k : ℕ}

/-- **The remaining descent node of a member.** Every matter eigen-system (one that differs from the photon count at
some prime) that is not strongly irreducible over any `ℚ(√-D₀)` descends from the imaginary quadratic fields to `ℚ`. -/
def ReducibleDescent (ℓ : ℕ) [Fact ℓ.Prime] (S : Shtuka k) : Prop :=
  ∀ f a, IsHeckeEigen S.G f a → (∃ p, p.Prime ∧ a p ≠ (photonCount (8 * k) p : ℚ)) →
    ¬ StronglyIrreducibleAt ℓ (8 * k) a → DescendsAt (8 * k) ℓ a

/-- Every eigen-system of a member descends, given the reducible case: the photon by `photon_woven`, a strongly
irreducible system by `hasGaloisRep_of_stronglyIrreducible`. -/
theorem descendsAt_of_member (S : Shtuka k) (hk : 1 ≤ k) (ℓ : ℕ) [Fact ℓ.Prime] (hred : ReducibleDescent ℓ S) :
    ∀ f a, IsHeckeEigen S.G f a → DescendsAt (8 * k) ℓ a := by
  intro f a hf
  by_cases hph : ∀ p, p.Prime → a p = (photonCount (8 * k) p : ℚ)
  · intro _
    have h := photon_woven S hk
    rw [S.rank_eq] at h
    exact HasGaloisRep.congr (fun p hp => (hph p hp).symm) h
  · by_cases hs : StronglyIrreducibleAt ℓ (8 * k) a
    · exact hasGaloisRep_of_stronglyIrreducible hs
    · have hm : ∃ p, p.Prime ∧ a p ≠ (photonCount (8 * k) p : ℚ) := by
        by_contra hc
        exact hph fun p hp => by_contra fun hne => hc ⟨p, hp, hne⟩
      exact hred f a hf hm hs

/-- **Rank 8 needs no descent**: every eigen-system of the member `k = 1` is the photon (`rank8_only_photon`). -/
theorem reducibleDescent_one (ℓ : ℕ) [Fact ℓ.Prime] : ReducibleDescent ℓ shtukaOne := by
  intro f a hf hm _
  exfalso
  obtain ⟨p, hp, hne⟩ := hm
  exact hne (by rw [rank8_only_photon hf p hp])

/-- **The family's Frobenius equation through grh-compact's form, with the open part named.** For every member of rank
`8k` (`k ≥ 1`) and every prime `ℓ`: the transfer with grh-compact's theorem over every `ℚ(√-D, ζ₅₀₄₀)` (`htr`), the
existence through the `ζ₅₀₄₀` layer (`htw`) and the descent for the reducible matter systems (`hred`) give
`GlobalHolonomy S.G`. Against `globalHolonomy_of_5040`, `QuadraticDescent (8k) ℓ` is replaced by `ReducibleDescent`. -/
theorem globalHolonomy_of_family_nodes (S : Shtuka k) (hk : 1 ≤ k) (ℓ : ℕ) [Fact ℓ.Prime]
    (htr : ∀ D, Squarefree D → 0 < D → ∃ U : UnitaryGenus D, UnitaryTransfer S.G U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ S.G) (hred : ReducibleDescent ℓ S) : GlobalHolonomy S.G := by
  intro f a hf
  have hdesc := descendsAt_of_member S hk ℓ hred f a hf
  rw [S.rank_eq]
  refine hdesc fun D hD hD0 => ?_
  obtain ⟨U, ⟨hrank, hT⟩, hU⟩ := htr D hD hD0
  obtain ⟨g, b, hg, hba⟩ := hT f a hf
  have hb := hU g b hg
  rw [hrank] at hb
  obtain ⟨ρ, hc, htrace⟩ := hb
  have h5040 : HasGaloisRepOn5040 ℓ D S.G.rank a :=
    ⟨ρ, hc, fun p hp hpd σ hσ => by
      rw [htrace p hp hpd σ hσ, hba p hp ⟨⟨σ, (Subgroup.mem_inf.1 σ.2).1⟩, hσ⟩]⟩
  have h := htw f a hf D hD hD0 h5040
  rwa [S.rank_eq] at h

/-- **The same through the unitary side over `ℚ(√-D)`** (`UnitaryHolonomyAt`, no `ζ₅₀₄₀` layer): the transfer and the
descent for the reducible matter systems give `GlobalHolonomy S.G`. -/
theorem globalHolonomy_of_unitary_nodes (S : Shtuka k) (hk : 1 ≤ k) (ℓ : ℕ) [Fact ℓ.Prime]
    (htr : ∀ D, Squarefree D → 0 < D → ∃ U : UnitaryGenus D, UnitaryTransfer S.G U ∧ UnitaryHolonomyAt ℓ U)
    (hred : ReducibleDescent ℓ S) : GlobalHolonomy S.G := by
  intro f a hf
  have hdesc := descendsAt_of_member S hk ℓ hred f a hf
  rw [S.rank_eq]
  refine hdesc fun D hD hD0 => ?_
  obtain ⟨U, hT, hU⟩ := htr D hD hD0
  have h := holonomyOver_of_transfer ℓ S.G U hT hU f a hf
  rwa [S.rank_eq] at h

/-- **`QuadraticDescent` is no longer a node of the family.** `globalHolonomy_of_5040`'s descent hypothesis implies
`ReducibleDescent`, so the wired theorem is at least as strong. -/
theorem reducibleDescent_of_quadraticDescent (S : Shtuka k) (ℓ : ℕ) [Fact ℓ.Prime]
    (hdesc : QuadraticDescent (8 * k) ℓ) : ReducibleDescent ℓ S :=
  fun _ a _ _ _ => hdesc a

end RH.FamilyNodes
