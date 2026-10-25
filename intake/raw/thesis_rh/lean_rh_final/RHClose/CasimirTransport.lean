import RiemannHypothesis.Transport
import RHClose.GraphCasimir

/-!
# RHClose.CasimirTransport — the transport hypothesis in Casimir form

`RiemannHypothesis.Transport.TransportHypothesis` (the ledger's operator route, `proof.md`
"The finish" → "Heisenberg + Hurwitz" → "the von Neumann form of (v)") asks for a symmetric
operator `A` whose eigenvalues include the Berry–Keating value `i(2z − 1)` at every nontrivial
zero `z`. Squaring that value gives the Casimir:

    ((i(2z − 1))² + 1) / 4 = z(1 − z) = casimir z.

So the Casimir operator is `B = (A² + 1)/4`, the Berry–Keating operator squared plus a quarter.
This is the same shape as the archimedean Hamiltonian `A†A = (−i∂)² + ¼`
(`RiemannHypothesis.Oscillator.creA_annA`), whose symbol on the critical line is
`casimir(½ + iτ) = ¼ + τ²` (`GraphCasimir.casimir_critical_line`).

This module states the hypothesis in that form and proves:

* `casimirTransport_of_transport`: the July hypothesis implies the Casimir form. The Casimir form
  is therefore no stronger: it asks only for a symmetric operator with the zeros' Casimirs among
  its eigenvalues. It needs no square root and carries no first-order domain choice.
* `re_inner_casimirOf_ge`: the constructed operator is bounded below by `¼`, because
  `B − ¼ = ¼·A²` is a square, `⟪Bv, v⟫ = ¼(‖Av‖² + ‖v‖²)`. The ledger's closing shape
  (`proof.md` 2026-07-02: "`W(g) ≥ 0` becomes `‖Tg‖²`") at the operator level.
* `casimir_eigenvalue_ge_quarter`: every eigenvalue of such an operator is real and `≥ ¼`,
  the Casimir floor of `GraphCasimir.rh_iff_casimir_ge_quarter`.
* `rh_of_casimirTransport`: RH from the Casimir form alone.

The hypothesis itself is RH-strength: constructing `V` and `B` with the zeros' Casimirs as
eigenvalues is the whole open content, exactly as for `TransportHypothesis`. Nothing here
constructs them.

Corpus search (2026-09-23; RHClose, RiemannHypothesis, ClassicalRH, PrimeNumberTheoremAnd,
SpherePacking): `TransportHypothesis` is consumed only by `Transport.riemann_hypothesis_confluence`
and `Retirement`; no file relates it to `casimir`; `SpectralDoor` treats finite matrices only.
-/

namespace RHClose.CasimirTransport

open Complex RHClose.GraphCasimir
open scoped InnerProductSpace

/-- **The transport hypothesis in Casimir form.** A complex inner-product space `V` and a
symmetric operator `B` on it such that every nontrivial zero `z` contributes the eigenvalue
`casimir z = z(1 − z)`. -/
def CasimirTransportHypothesis : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (B : V →ₗ[ℂ] V),
    B.IsSymmetric ∧
    ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
      Module.End.HasEigenvalue B (casimir z)

/-- **The Casimir is the Berry–Keating value squared, plus one, over four.** -/
theorem casimir_eq_bbm_sq (z : ℂ) : casimir z = ((I * (2 * z - 1)) ^ 2 + 1) / 4 := by
  unfold casimir
  ring_nf
  rw [I_sq]
  ring

section Operator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Casimir operator built from `A`: `(A² + 1)/4`. -/
noncomputable def casimirOf (A : V →ₗ[ℂ] V) : V →ₗ[ℂ] V := (1 / 4 : ℂ) • (A * A + 1)

theorem casimirOf_apply (A : V →ₗ[ℂ] V) (v : V) :
    casimirOf A v = (1 / 4 : ℂ) • (A (A v) + v) := rfl

private theorem conj_quarter : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by
  rw [map_div₀, map_one, map_ofNat]

/-- **Symmetric in, symmetric out.** -/
theorem isSymmetric_casimirOf {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) :
    (casimirOf A).IsSymmetric := by
  intro x y
  rw [casimirOf_apply, casimirOf_apply, inner_smul_left, inner_smul_right, conj_quarter,
    inner_add_left, inner_add_right, hA (A x) y, hA x (A y)]

/-- **An eigenvalue `μ` of `A` gives the eigenvalue `(μ² + 1)/4` of the Casimir operator.** -/
theorem hasEigenvalue_casimirOf {A : V →ₗ[ℂ] V} {μ : ℂ} (h : Module.End.HasEigenvalue A μ) :
    Module.End.HasEigenvalue (casimirOf A) ((μ ^ 2 + 1) / 4) := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hAv : A v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨?_, hv.2⟩
  rw [Module.End.mem_eigenspace_iff, casimirOf_apply, hAv, map_smul, hAv, smul_smul,
    show (μ * μ) • v + v = (μ * μ + 1) • v by rw [add_smul, one_smul], smul_smul]
  congr 1
  ring

/-- **Positivity by construction.** `⟪Bv, v⟫ = ¼(‖Av‖² + ‖v‖²) ≥ ¼‖v‖²` for `B = (A² + 1)/4`. -/
theorem re_inner_casimirOf_eq {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (v : V) :
    RCLike.re ⟪casimirOf A v, v⟫_ℂ = (1 / 4 : ℝ) * (‖A v‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [casimirOf_apply, inner_smul_left, conj_quarter, inner_add_left, hA (A v) v]
  have h1 : RCLike.re ⟪A v, A v⟫_ℂ = ‖A v‖ ^ 2 := inner_self_eq_norm_sq (A v)
  have h2 : RCLike.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := inner_self_eq_norm_sq v
  have hre : RCLike.re ((1 / 4 : ℂ) * (⟪A v, A v⟫_ℂ + ⟪v, v⟫_ℂ)) =
      (1 / 4 : ℝ) * (RCLike.re ⟪A v, A v⟫_ℂ + RCLike.re ⟪v, v⟫_ℂ) := by
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.add_re, Complex.add_im]
    norm_num
  rw [hre, h1, h2]

theorem re_inner_casimirOf_ge {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (v : V) :
    (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ RCLike.re ⟪casimirOf A v, v⟫_ℂ := by
  rw [re_inner_casimirOf_eq hA v]
  nlinarith [sq_nonneg ‖A v‖]

/-- **Every eigenvalue of the Casimir operator is real and at least `¼`.** -/
theorem casimir_eigenvalue_ge_quarter {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) {μ : ℂ}
    (h : Module.End.HasEigenvalue (casimirOf A) μ) : μ.im = 0 ∧ 1 / 4 ≤ μ.re := by
  have hsym := isSymmetric_casimirOf hA
  have hreal : μ.im = 0 := Complex.conj_eq_iff_im.mp (hsym.conj_eigenvalue_eq_self h)
  refine ⟨hreal, ?_⟩
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hBv : casimirOf A v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hv0 : 0 < ‖v‖ ^ 2 := by
    have := norm_pos_iff.mpr hv.2
    positivity
  have hge := re_inner_casimirOf_ge hA v
  rw [hBv, inner_smul_left] at hge
  have hin : RCLike.re ((starRingEnd ℂ) μ * ⟪v, v⟫_ℂ) = μ.re * ‖v‖ ^ 2 := by
    have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self_ofReal_re v, inner_self_eq_norm_sq v]
      rfl
    rw [hvv, RCLike.re_eq_complex_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, hreal]
    ring
  rw [hin] at hge
  nlinarith

end Operator

/-- **The July hypothesis implies the Casimir form.** `B = (A² + 1)/4`. -/
theorem casimirTransport_of_transport (h : RiemannHypothesis.Transport.TransportHypothesis) :
    CasimirTransportHypothesis := by
  obtain ⟨V, i1, i2, A, hA, hEig⟩ := h
  refine ⟨V, i1, i2, casimirOf A, isSymmetric_casimirOf hA, fun z hz h0 h1 => ?_⟩
  rw [casimir_eq_bbm_sq]
  exact hasEigenvalue_casimirOf (hEig z hz h0 h1)

/-- **RH from the Casimir form.** A symmetric operator has real eigenvalues; a nontrivial zero's
Casimir is real exactly on the critical line (`GraphCasimir.casimir_im_eq_zero_iff`). -/
theorem rh_of_casimirTransport (h : CasimirTransportHypothesis) :
    RiemannHypothesis.RiemannHypothesis := by
  obtain ⟨V, _, _, B, hB, hEig⟩ := h
  intro s hs
  have hc := hB.conj_eigenvalue_eq_self (hEig s hs.1 hs.2.1 hs.2.2)
  exact (casimir_im_eq_zero_iff hs).mp (Complex.conj_eq_iff_im.mp hc)

/-- The July door, routed through the Casimir. -/
theorem rh_of_transport_via_casimir (h : RiemannHypothesis.Transport.TransportHypothesis) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_casimirTransport (casimirTransport_of_transport h)

end RHClose.CasimirTransport

#print axioms RHClose.CasimirTransport.casimir_eq_bbm_sq
#print axioms RHClose.CasimirTransport.isSymmetric_casimirOf
#print axioms RHClose.CasimirTransport.hasEigenvalue_casimirOf
#print axioms RHClose.CasimirTransport.re_inner_casimirOf_eq
#print axioms RHClose.CasimirTransport.re_inner_casimirOf_ge
#print axioms RHClose.CasimirTransport.casimir_eigenvalue_ge_quarter
#print axioms RHClose.CasimirTransport.casimirTransport_of_transport
#print axioms RHClose.CasimirTransport.rh_of_casimirTransport
#print axioms RHClose.CasimirTransport.rh_of_transport_via_casimir
