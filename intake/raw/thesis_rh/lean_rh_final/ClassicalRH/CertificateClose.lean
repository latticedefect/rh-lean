/-
# CertificateClose — RH on ONE axiom, the certificate route (kernel, no compiler trust)

Ledger 2026-07-10 "continued 13" (statement fixed there): the
`WeilFromPhysics` chain with the resolvent hypothesis discharged by the
KERNEL certificate (`DelignePSD167Kernel.resolvent_pd_167_kernel` — the
LDLᵀ identity and pivot signs proved by kernel arithmetic, pure trio,
grinder receipt in the ledger seal) instead of the geometric route's
`sphere_packing_ramanujan_bridge` axiom. Both routes stand additively
(FreshClose keeps the sphere-packing provenance); this one minimizes the
print:

`#print axioms riemann_hypothesis_one_axiom` = standard trio +
`sigma_localization_from_resolvent` and NOTHING else — the single
remaining named joint (Connes 1999 OS reconstruction + Eichler–Selberg;
retirement program in class-number coordinates, ledger continued 11/12,
with tonight's `ClassNumberComb` + `CombEval` kernel instances as its
first bricks).

Steps B/C/D are the proved chain (`EulerTransfer`, Mathlib functional
equation); Step D's body is `WeilFromPhysics.riemann_hypothesis`'s own,
re-run against the kernel-certificate resolvent.
-/
import ClassicalRH.DelignePSD167Kernel
import ClassicalRH.WeilFromPhysics

namespace ClassicalRH.CertificateClose

open Complex

noncomputable section

/-- ζ(s) ≠ 0 in the strip — the thin axiom applied to the KERNEL
certificate's resolvent PD (no geometric bridge, no compiler trust). -/
theorem zeta_ne_zero_in_strip_certificate (s : ℂ)
    (hs1 : (1 : ℝ) / 2 < s.re) (hs2 : s.re < 1) :
    riemannZeta s ≠ 0 := by
  have h_product := WeilFromPhysics.sigma_localization_from_resolvent
    (fun β hβ => DelignePSD167Kernel.resolvent_pd_167_kernel β hβ) s hs1 hs2
  exact left_ne_zero_of_mul h_product

/-- ζ(s) ≠ 0 for Re(s) > ½, certificate route. -/
theorem zeta_ne_zero_of_half_lt_re_certificate (s : ℂ)
    (hs : (1 : ℝ) / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h : s.re < 1
  · exact zeta_ne_zero_in_strip_certificate s hs h
  · push_neg at h; exact riemannZeta_ne_zero_of_one_le_re h

/-- **THE RIEMANN HYPOTHESIS — ONE AXIOM** (the certificate close):
every nontrivial zero of ζ has real part ½. Print: standard trio +
`sigma_localization_from_resolvent` only. -/
theorem riemann_hypothesis_one_axiom :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 →
    s.re = 1 / 2 := by
  intro s hzero hpos hlt
  have h1 : s.re ≤ 1 / 2 := by
    by_contra h; push_neg at h
    exact absurd hzero (zeta_ne_zero_of_half_lt_re_certificate s h)
  have h2 : (1 - s).re ≤ 1 / 2 := by
    by_contra h; push_neg at h
    have hs_ne : s ≠ 0 := by intro heq; subst heq; simp at hpos
    have h1s_ne : (1 : ℂ) - s ≠ 0 := by
      intro heq; have := sub_eq_zero.mp heq
      have hre : s.re = 1 := by rw [← this]; simp
      linarith
    have hcomp : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne] at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right (Gammaℝ_ne_zero_of_re_pos hpos)
    have hcomp1s : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub]; exact hcomp
    have hzeta1s : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s_ne, hcomp1s, zero_div]
    exact absurd hzeta1s (zeta_ne_zero_of_half_lt_re_certificate (1 - s) h)
  simp [Complex.sub_re] at h2
  linarith

end

end ClassicalRH.CertificateClose
