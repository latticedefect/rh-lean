import RiemannHypothesis.PolyaKernelSchwartz
import RiemannHypothesis.Oscillator

/-!
# PolyaCasimir — Pólya's Φ is the Casimir of the theta kernel

**Statement.** With the theta kernel on the log scale
`K(u) = 2·e^{u/2}·ψ(e^{2u})`, `ψ(t) = Σ_{n≥1} e^{−πn²t}` (so `K > 0` everywhere), and the
oscillator `A†A = −∂² + ¼` of `RiemannHypothesis/Oscillator.lean`,

    2·Φ = −½·(−∂² + ¼)·K        exactly, for every real `u`.

Sage receipt: script 270 (2026-09-02q), relative deviation 2e-31 at six points. This file makes
it a kernel theorem.

**Why it matters for the close (blueprint `thm:casimir`).** `polyaTransform_holds` gives
`M_Φ(ρ) = ½·ξ(ρ)`; the Casimir identity then says `Ξ(t) = −½(t² + ¼)·K̂(t)` once the Mellin
transform is pushed through the two derivatives (that is the next brick; it needs
`Re ρ > 1` for the boundary terms since `K(u) ~ e^{−u/2}` as `u → −∞`). Hence the zeros of `Ξ`
are the zeros of the transform of a POSITIVE kernel off the pole factor — the shape a
ferromagnet approximates (Lee–Yang), and the object the plan's Phase 2 writes the candidate
against.

**What this file stands on** (all read whole): `RiemannHypothesis/PolyaKernelSchwartz.lean` for
`psi`, `psiD1`, `psiD2`, `hasDerivAt_psi`, `hasDerivAt_psiD1` (term-by-term differentiation on
`t > 0`) and the algebraic bridge `phi_eq_psiD : Φ(u) = 3t^{5/4}ψ'(t) + 2t^{9/4}ψ''(t)`,
`t = e^{2u}`; `RiemannHypothesis/Oscillator.lean` for `annA`, `creA`, `creA_annA`
(`A†(A f) = −f'' + ¼f`). Nothing new is defined about Φ; the whole content is two chain-rule
derivatives of `K` and one `ring`.

The calculus, for the reader: with `w = e^{u/2}`, `t = e^{2u} = w⁴`,
`K = 2wψ`, `K' = wψ + 4wtψ'`, `K'' = ½wψ + 12wtψ' + 8wt²ψ''`, so
`K'' − ¼K = 12wtψ' + 8wt²ψ'' = 4·(3wtψ' + 2wt²ψ'') = 4Φ`.

Tier: theorem-grade (pure trio, no sorry).
-/

namespace RHClose

open RiemannHypothesis RiemannHypothesis.PolyaKernel

/-- The theta kernel on the log scale: `K(u) = 2·e^{u/2}·ψ(e^{2u})`. -/
noncomputable def thetaKernel (u : ℝ) : ℝ := 2 * Real.exp (u / 2) * psi (Real.exp (2 * u))

/-- `K'` in closed form. -/
noncomputable def thetaKernelD1 (u : ℝ) : ℝ :=
  Real.exp (u / 2) * psi (Real.exp (2 * u))
    + 4 * Real.exp (u / 2) * Real.exp (2 * u) * psiD1 (Real.exp (2 * u))

/-- `K''` in closed form. -/
noncomputable def thetaKernelD2 (u : ℝ) : ℝ :=
  (1 / 2) * Real.exp (u / 2) * psi (Real.exp (2 * u))
    + 12 * Real.exp (u / 2) * Real.exp (2 * u) * psiD1 (Real.exp (2 * u))
    + 8 * Real.exp (u / 2) * Real.exp (2 * u) ^ 2 * psiD2 (Real.exp (2 * u))

private theorem hasDerivAt_exp_half (u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.exp (v / 2)) (Real.exp (u / 2) * (1 / 2)) u := by
  have h := ((hasDerivAt_id u).div_const 2).exp
  simpa using h

private theorem hasDerivAt_exp_two (u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.exp (2 * v)) (Real.exp (2 * u) * 2) u := by
  have h := ((hasDerivAt_id u).const_mul 2).exp
  simpa using h

private theorem hasDerivAt_psi_exp (u : ℝ) :
    HasDerivAt (fun v : ℝ => psi (Real.exp (2 * v)))
      (psiD1 (Real.exp (2 * u)) * (Real.exp (2 * u) * 2)) u := by
  have h1 : HasDerivAt psi (psiD1 (Real.exp (2 * u))) (Real.exp (2 * u)) :=
    hasDerivAt_psi _ (Real.exp_pos _)
  exact h1.comp u (hasDerivAt_exp_two u)

private theorem hasDerivAt_psiD1_exp (u : ℝ) :
    HasDerivAt (fun v : ℝ => psiD1 (Real.exp (2 * v)))
      (psiD2 (Real.exp (2 * u)) * (Real.exp (2 * u) * 2)) u := by
  have h1 : HasDerivAt psiD1 (psiD2 (Real.exp (2 * u))) (Real.exp (2 * u)) :=
    hasDerivAt_psiD1 _ (Real.exp_pos _)
  exact h1.comp u (hasDerivAt_exp_two u)

/-- `K` has derivative `K'` everywhere. -/
theorem hasDerivAt_thetaKernel (u : ℝ) : HasDerivAt thetaKernel (thetaKernelD1 u) u := by
  have h := ((hasDerivAt_exp_half u).mul (hasDerivAt_psi_exp u)).const_mul 2
  convert h using 1
  · funext v; simp only [thetaKernel, Pi.mul_apply]; ring
  · simp only [thetaKernelD1]; ring

/-- `K'` has derivative `K''` everywhere. -/
theorem hasDerivAt_thetaKernelD1 (u : ℝ) : HasDerivAt thetaKernelD1 (thetaKernelD2 u) u := by
  have hA := (hasDerivAt_exp_half u).mul (hasDerivAt_psi_exp u)
  have hB := (((hasDerivAt_exp_half u).mul (hasDerivAt_exp_two u)).mul
    (hasDerivAt_psiD1_exp u)).const_mul 4
  have h := hA.add hB
  convert h using 1
  · funext v; simp only [thetaKernelD1, Pi.mul_apply, Pi.add_apply]; ring
  · simp only [thetaKernelD2, Pi.mul_apply]; ring

theorem deriv_thetaKernel : deriv thetaKernel = thetaKernelD1 :=
  funext fun u => (hasDerivAt_thetaKernel u).deriv

theorem deriv_deriv_thetaKernel : deriv (deriv thetaKernel) = thetaKernelD2 := by
  rw [deriv_thetaKernel]
  exact funext fun u => (hasDerivAt_thetaKernelD1 u).deriv

/-- The algebraic core: `K'' − ¼K = 4Φ`, from `phi_eq_psiD`. -/
theorem casimir_thetaKernel (u : ℝ) :
    thetaKernelD2 u - (1 / 4) * thetaKernel u = 4 * Phi u := by
  rw [phi_eq_psiD u]
  have e54 : Real.exp (2 * u) ^ (5 / 4 : ℝ) = Real.exp (u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have e94 : Real.exp (2 * u) ^ (9 / 4 : ℝ) = Real.exp (u / 2) * Real.exp (2 * u) ^ 2 := by
    rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e54, e94]
  simp only [thetaKernelD2, thetaKernel]
  ring

/-- **The Casimir identity**: `2Φ = −½·(−∂² + ¼)K`, pointwise on `ℝ`. -/
theorem two_polya_eq_casimir_theta (u : ℝ) :
    2 * Phi u = -(1 / 2) * (-(deriv (deriv thetaKernel)) u + (1 / 4) * thetaKernel u) := by
  rw [deriv_deriv_thetaKernel]
  have h := casimir_thetaKernel u
  linarith

/-- The same identity in the oscillator's own terms: `2Φ = −½·A†(A K)`. -/
theorem two_polya_eq_neg_half_creA_annA (u : ℝ) :
    2 * Phi u = -(1 / 2) * Oscillator.creA (Oscillator.annA thetaKernel) u := by
  rw [Oscillator.creA_annA thetaKernel (fun v => (hasDerivAt_thetaKernel v).differentiableAt)
    (by rw [deriv_thetaKernel]; exact fun v => (hasDerivAt_thetaKernelD1 v).differentiableAt)]
  exact two_polya_eq_casimir_theta u

/-- `ψ(t) > 0` for `t > 0`: a convergent series of positive terms. -/
theorem psi_pos {t : ℝ} (ht : 0 < t) : 0 < psi t := by
  unfold psi
  have hr : Real.exp (-(Real.pi * t)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hsum : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos Real.pi_pos ht, sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- The theta kernel is strictly positive. -/
theorem thetaKernel_pos (u : ℝ) : 0 < thetaKernel u := by
  unfold thetaKernel
  exact mul_pos (mul_pos two_pos (Real.exp_pos _)) (psi_pos (Real.exp_pos _))

end RHClose
