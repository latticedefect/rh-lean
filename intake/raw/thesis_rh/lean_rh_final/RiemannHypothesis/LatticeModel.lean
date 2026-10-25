import SpherePacking.CohnElkies.Prereqs
import SpherePacking.CohnElkies.LPBoundAux
import SpherePacking.CohnElkies.DualSubmoduleDiscrete

/-!
# The lattice model: the explicit formula where it is already proved

For a full-rank ℤ-lattice `Λ ⊆ ℝᵈ` and a Schwartz function `f`, Poisson
summation at `v = 0` reads, in the Weil form's own anatomy:

  `Σ_{ℓ∈Λ} f(ℓ)  =  𝓕f(0)/covol  +  (1/covol)·Σ_{0≠m∈Λ*} 𝓕f(m)`
       comb              pole                 zero side

— the **explicit formula of the lattice's zeta function** (Epstein zeta):
the geometric sum over the lattice equals the kept zero-mode (the pole)
plus the sum over the dual's nonzero frequencies (the "zeros"). This is
`SchwartzMap.PoissonSummation_Lattices` re-read, not new analysis — the
zero side of the explicit formula EXISTS, kernel-checked, for every
lattice; ζ's remaining difficulty is precisely the transport from this
additive lattice to the multiplicative one {log n, Λ(n)}.

## Physical reading (the disguise map)

The flat vacuum's trace identity: states (dual modes) ↔ orbits (lattice
vectors), the pole carrying the volume term. The lattice vacuum satisfies
its own Riemann hypothesis trivially — its dual "zeros" are real by
construction. The crystal (Brandt/167) is the discrete model whose
continuum limit asks the same identity of the multiplicative vacuum,
where the reality of the dual modes IS RH.

Provenance: Tom's question "are we missing the obvious in sphere
packing" (2026-07-03 night); the sweep verdict that the multiplicative
carrier needs no new object — only this identity's transport.
-/

namespace RiemannHypothesis.LatticeModel

open scoped FourierTransform SchwartzMap
open MeasureTheory

variable {d : ℕ}
variable (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- **The lattice explicit formula** (Poisson at `v = 0`, in Weil-form
anatomy): the comb (lattice sum) equals the pole (kept `0`-mode) plus the
zero side (nonzero dual modes), each weighted by the covolume. -/
theorem lattice_explicit_formula (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑' ℓ : Λ, f ℓ
      = (1 / ZLattice.covolume Λ) * ((𝓕 ⇑f) 0
          + ∑' m : (({0}ᶜ : Set (SchwartzMap.dualLattice (d := d) Λ))),
              (𝓕 ⇑f) ((m : SchwartzMap.dualLattice (d := d) Λ) :
                EuclideanSpace ℝ (Fin d))) := by
  -- Poisson summation at v = 0: every character is 1.
  have hpoisson := SchwartzMap.PoissonSummation_Lattices (d := d) Λ f 0
  -- Hoist the covolume into a plain local constant. `ZLattice.covolume` carries
  -- an `autoParam` (`:= by volume_tac`) measure argument; re-elaborating
  -- `ZLattice.covolume Λ` from source text as a *calc-step type ascription*
  -- (as opposed to a type inferred from an application) is what blows up
  -- `whnf`/`isDefEq` here. `set` folds every existing occurrence (goal and
  -- `hpoisson`) once, so every later mention is a cheap local `fvar`.
  set c : ℝ := ZLattice.covolume Λ with hc
  have hchar :
      (fun m : SchwartzMap.dualLattice (d := d) Λ =>
          (𝓕 ⇑f) m * Complex.exp (2 * Real.pi * Complex.I *
            (⟪(0 : EuclideanSpace ℝ (Fin d)), (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ] : ℂ)))
        = fun m : SchwartzMap.dualLattice (d := d) Λ => (𝓕 ⇑f) m := by
    funext m
    simp
  -- The dual-side series is summable (Schwartz decay on the dual lattice).
  have hsummable : Summable
      (fun m : SchwartzMap.dualLattice (d := d) Λ => (𝓕 ⇑f) m) := by
    have hnorm := SpherePacking.CohnElkies.LPBoundAux.summable_norm_comp_add_zlattice
      (Λ := SchwartzMap.dualLattice (d := d) Λ)
      (f := (FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)) f)
      (a := (0 : EuclideanSpace ℝ (Fin d)))
    refine Summable.of_norm ?_
    simpa using hnorm
  -- Split off the m = 0 term via the singleton/complement decomposition.
  have hsplit :
      (∑' x : ({0} : Set (SchwartzMap.dualLattice (d := d) Λ)),
          (𝓕 ⇑f) ((x : SchwartzMap.dualLattice (d := d) Λ) : EuclideanSpace ℝ (Fin d)))
        + (∑' x : (({0}ᶜ : Set (SchwartzMap.dualLattice (d := d) Λ))),
            (𝓕 ⇑f) ((x : SchwartzMap.dualLattice (d := d) Λ) : EuclideanSpace ℝ (Fin d)))
        = ∑' m : SchwartzMap.dualLattice (d := d) Λ, (𝓕 ⇑f) m :=
    hsummable.tsum_subtype_add_tsum_subtype_compl ({0} : Set _)
  have hsingle :
      (∑' x : ({0} : Set (SchwartzMap.dualLattice (d := d) Λ)),
          (𝓕 ⇑f) ((x : SchwartzMap.dualLattice (d := d) Λ) : EuclideanSpace ℝ (Fin d)))
        = (𝓕 ⇑f) 0 :=
    (tsum_singleton (0 : SchwartzMap.dualLattice (d := d) Λ)
      (fun m : SchwartzMap.dualLattice (d := d) Λ =>
        (𝓕 ⇑f) (m : EuclideanSpace ℝ (Fin d)))).trans
      (congrArg (𝓕 ⇑f) (ZeroMemClass.coe_zero _))
  calc
    ∑' ℓ : Λ, f ℓ
        = ∑' ℓ : Λ, f (0 + ℓ) := by simp
    _ = (1 / c) *
          ∑' m : SchwartzMap.dualLattice (d := d) Λ,
            (𝓕 ⇑f) m * Complex.exp (2 * Real.pi * Complex.I *
              (⟪(0 : EuclideanSpace ℝ (Fin d)), (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ] : ℂ)) :=
        hpoisson
    _ = (1 / c) *
          ∑' m : SchwartzMap.dualLattice (d := d) Λ, (𝓕 ⇑f) m := by rw [hchar]
    _ = (1 / c) * ((𝓕 ⇑f) 0
          + ∑' m : (({0}ᶜ : Set (SchwartzMap.dualLattice (d := d) Λ))),
              (𝓕 ⇑f) ((m : SchwartzMap.dualLattice (d := d) Λ) :
                EuclideanSpace ℝ (Fin d))) := by
        rw [← hsplit, hsingle]
  rfl

end RiemannHypothesis.LatticeModel
