/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.LaguerrePolya
import ClassicalRH.Confluence.EichlerMetric

/-!
# RHClose.SpectralDoor — the THIRD source of real-rootedness: symmetry (Hilbert–Pólya, in door form)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on:** `RHClose/LaguerrePolya.lean` (`RealRootedApprox`,
`rh_of_realRootedApprox`), `ClassicalRH/Confluence/EichlerMetric.lean`
(`quasi_hermitian_real_spectrum`, `B167R_real_spectrum` — the Brandt matrix's real spectrum in the
Eichler metric, already proved in the tree), Mathlib
`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀` (`Mathlib/Analysis/Matrix/Spectrum.lean:168`),
`Matrix.charpoly`. Searched all four corpora for a "characteristic polynomials converging to `Ξ`"
or Hilbert–Pólya door: absent.

## The three structural sources of real-rootedness (Tom, 2026-09-04: "you could use E8")

A real-rooted approximating sequence closes RH (`LaguerrePolya.rh_of_realRootedApprox`). The
approximants must be real-rooted BEFORE their zeros are known, or the argument is circular. Exactly
three structural sources are known, and the tree now names all three:

1. **Coupling positivity** — Lee–Yang. `RHClose/LeeYangDoor.lean`, `RHClose/PrimonFerromagnet.lean`.
2. **The heat semigroup** — de Bruijn–Newman. `RHClose/DeBruijnNewman.lean`. Reaches only `t > Λ`,
   and `Λ = 0`, so it cannot reach `Ξ` itself by itself.
3. **Symmetry** — *this file*. The characteristic polynomial of a real symmetric (or quasi-Hermitian)
   matrix is real-rooted for free: no positivity hypothesis, no semigroup, no limit. This is the
   cheapest of the three, and it is the one the framework's own objects supply: the `E₈` Gram matrix
   is symmetric (`ClassicalRH/GoldenTermini.lean`, `decide`-checked), and `B₂(167)` — not symmetric —
   is quasi-Hermitian in the Eichler metric with its real spectrum PROVED
   (`EichlerMetric.B167R_real_spectrum`).

**What symmetry does not supply is the convergence**, which is the same gap as always: H-283 shows the
level tower's limit is Plancherel, not the zeros. This file therefore states the door and records the
crystal as an instance of its hypothesis's *first* half, not of the whole.
-/

namespace RHClose.SpectralDoor

open Complex Filter Topology Matrix

noncomputable section

/-- **A spectral approximating sequence**: entire functions given as characteristic polynomials of
real matrices whose spectra are real (`hreal` is the real-rootedness, supplied by symmetry or by
quasi-Hermiticity, never by knowing the zeros), converging locally uniformly to `f`. The scalars
`c k` are required nonzero so the reality of the charpoly's roots transports to reality of the
(scaled) approximant's roots — a zero scalar would make the approximant vanish identically and
carry no root information. -/
def SpectralApprox (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ → Type) (_ : ∀ k, Fintype (n k)) (_ : ∀ k, DecidableEq (n k))
    (A : ∀ k, Matrix (n k) (n k) ℝ) (c : ℕ → ℂ), (∀ k, c k ≠ 0) ∧
    (∀ k, ∀ z : ℂ, ((A k).charpoly.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0) ∧
    TendstoLocallyUniformly
      (fun k z => c k * ((A k).charpoly.map (algebraMap ℝ ℂ)).eval z) f Filter.atTop

/-- **Hermitian ⟹ real-rooted, for free.** The complexified characteristic polynomial of a real
Hermitian matrix vanishes only at real points — the third source of real-rootedness, with no
positivity and no limit. -/
theorem charpoly_roots_real_of_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (z : ℂ)
    (hz : (A.charpoly.map (algebraMap ℝ ℂ)).eval z = 0) : z.im = 0 := by
  rw [hA.charpoly_eq] at hz
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hz
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  have hzi : z = (hA.eigenvalues i : ℂ) := by
    have := sub_eq_zero.mp hi
    simpa using this
  rw [hzi]
  exact Complex.ofReal_im _

/-- **Quasi-Hermitian ⟹ real-rooted**, via the tree's own `quasi_hermitian_real_spectrum`: the
Eichler relation `B · diag d = diag d · Bᵀ` with `d > 0` is enough; the matrix itself need not be
symmetric. This is the crystal's case (`B₂(167)` with the Eichler weights). -/
theorem charpoly_roots_real_of_eichler {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) (d : m → ℝ) (hd : ∀ i, 0 < d i)
    (hE : B * Matrix.diagonal d = Matrix.diagonal d * Bᵀ) (z : ℂ)
    (hz : (B.charpoly.map (algebraMap ℝ ℂ)).eval z = 0) : z.im = 0 := by
  obtain ⟨C, hC, hEq, -⟩ :=
    ClassicalRH.Confluence.EichlerMetric.quasi_hermitian_real_spectrum B d hd hE
  rw [hEq] at hz
  exact charpoly_roots_real_of_isHermitian hC z hz

/-- **The spectral door.** A spectral approximating sequence for `Ξ` on the critical line implies
the Riemann Hypothesis — Hilbert–Pólya in door form, routed through the Laguerre–Pólya door. -/
theorem rh_of_spectralApprox (h : SpectralApprox RiemannHypothesis.LeeYangBridge.Xi_line) :
    RiemannHypothesis.RiemannHypothesis := by
  obtain ⟨n, _, _, A, c, hc, hreal, hconv⟩ := h
  apply RHClose.LaguerrePolya.rh_of_realRootedApprox
  refine ⟨fun k => Polynomial.C (c k) * ((A k).charpoly.map (algebraMap ℝ ℂ)), ?_, ?_⟩
  · intro k z hz
    rw [Polynomial.eval_mul, Polynomial.eval_C] at hz
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 (hc k)
    · exact hreal k z h0
  · have heq : (fun k z => (Polynomial.C (c k) * ((A k).charpoly.map (algebraMap ℝ ℂ))).eval z)
        = (fun k z => c k * ((A k).charpoly.map (algebraMap ℝ ℂ)).eval z) := by
      funext k z
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [heq]
    exact hconv

/-- **The crystal supplies the real-rootedness half.** Every zero of `B₂(167)`'s complexified
characteristic polynomial is real — from `EichlerMetric.B167R_real_spectrum`, i.e. from symmetry
in the Eichler metric alone. What it does not supply is a sequence converging to `Ξ` (H-283: the
level tower's limit is Plancherel). -/
theorem brandt167_charpoly_roots_real (z : ℂ)
    (hz : ((ClassicalRH.Confluence.EichlerMetric.B167R).charpoly.map
      (algebraMap ℝ ℂ)).eval z = 0) : z.im = 0 :=
  charpoly_roots_real_of_eichler ClassicalRH.Confluence.EichlerMetric.B167R
    ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR
    ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR_pos
    ClassicalRH.Confluence.EichlerMetric.B167R_eichler_relation z hz

/-! ## The Hermitian door, and nested towers (Tom's quasicrystal route)

`SpectralApprox` carries a real-rootedness hypothesis. For HERMITIAN matrices it is redundant —
`charpoly_roots_real_of_isHermitian` supplies it — so the door's hypothesis simplifies to
"symmetric, scaled, convergent". That is the form a nested quasicrystal tower satisfies by
construction: each shell's operator is symmetric, and the tower converges or it does not; nothing
about the zeros need be assumed. -/

/-- **A Hermitian approximating sequence** — symmetry and convergence only, no real-rootedness
hypothesis. -/
def HermitianApprox (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ → Type) (_ : ∀ k, Fintype (n k)) (_ : ∀ k, DecidableEq (n k))
    (A : ∀ k, Matrix (n k) (n k) ℝ) (c : ℕ → ℂ), (∀ k, c k ≠ 0) ∧ (∀ k, (A k).IsHermitian) ∧
    TendstoLocallyUniformly
      (fun k z => c k * ((A k).charpoly.map (algebraMap ℝ ℂ)).eval z) f Filter.atTop

/-- A Hermitian approximating sequence is a spectral one: symmetry supplies the real-rootedness. -/
theorem spectralApprox_of_hermitianApprox {f : ℂ → ℂ} (h : HermitianApprox f) :
    SpectralApprox f := by
  obtain ⟨n, hf, hd, A, c, hc, hherm, hconv⟩ := h
  exact ⟨n, hf, hd, A, c, hc, fun k z hz => charpoly_roots_real_of_isHermitian (hherm k) z hz,
    hconv⟩

/-- **The Hermitian door.** Symmetric matrices, nonzero scalars, locally uniform convergence to `Ξ`
— nothing about the zeros — imply the Riemann Hypothesis. This is the door a nested quasicrystal
tower is required to enter. -/
theorem rh_of_hermitianApprox (h : HermitianApprox RiemannHypothesis.LeeYangBridge.Xi_line) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_spectralApprox (spectralApprox_of_hermitianApprox h)

/-- **The quasi-Hermitian door**: the crystal's own case. The matrices need not be symmetric; the
Eichler relation with positive weights is enough (`EichlerMetric.quasi_hermitian_real_spectrum`),
which is exactly what `B₂(p)` satisfies at every level. -/
def EichlerApprox (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ → Type) (_ : ∀ k, Fintype (n k)) (_ : ∀ k, DecidableEq (n k))
    (A : ∀ k, Matrix (n k) (n k) ℝ) (d : ∀ k, n k → ℝ) (c : ℕ → ℂ),
    (∀ k, c k ≠ 0) ∧ (∀ k i, 0 < d k i) ∧
    (∀ k, A k * Matrix.diagonal (d k) = Matrix.diagonal (d k) * (A k)ᵀ) ∧
    TendstoLocallyUniformly
      (fun k z => c k * ((A k).charpoly.map (algebraMap ℝ ℂ)).eval z) f Filter.atTop

theorem rh_of_eichlerApprox (h : EichlerApprox RiemannHypothesis.LeeYangBridge.Xi_line) :
    RiemannHypothesis.RiemannHypothesis := by
  obtain ⟨n, hf, hd, A, d, c, hc, hdpos, hE, hconv⟩ := h
  exact rh_of_spectralApprox
    ⟨n, hf, hd, A, c, hc,
      fun k z hz => charpoly_roots_real_of_eichler (A k) (d k) (hdpos k) (hE k) z hz, hconv⟩


end

end RHClose.SpectralDoor
