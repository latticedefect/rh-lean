-- VENDORED from intake/raw/plans_2026-11-01/thesis_xi/XiConj.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/XiConj.lean @ new-physics d2df593fa; namespaces renamed): the module laid out at Gate A as Plans.Nov01.XiConj, minus the
-- declarations frozen in [], namespaces {'RiemannHypothesis': 'RH.Thesis', 'RHClose': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit24. Do not edit; regenerate.
import Vendor.Nov01.Xi
import Definitions.Def_RH_Thesis_Xi

/-!
# Conjugate symmetry of ζ, Λ₀, and ξ — the mirror-band brick

The knife's near-band argument (`KnifeT34.lean`) is blocked at the MIRROR band: zeros of
ξ near height `−γ₀`. Mathematically zeros come in conjugate pairs (ξ is real on the
reals, by Schwarz reflection), but no lemma in the tree said so before this file.

Route taken (definition-chasing, no identity theorem / analytic continuation needed):
Mathlib builds the ENTIRE function `completedRiemannZeta₀` as a two-sided Mellin
transform (`WeakFEPair.Λ₀ = mellin f_modif`, valid at every `s`, not just `re s > 1`)
of `f_modif`, which is built from `HurwitzZeta.evenKernel 0` — a REAL-valued kernel —
plus real constants `f₀ = g₀ = ε = 1`. Conjugation commutes with a Mellin transform of a
pointwise-real integrand termwise (`t^(s-1)` conjugates via `Complex.cpow_conj` since
`t > 0` has `arg = 0 ≠ π`; the integral itself conjugates via the unconditional
`integral_conj`). This gives `completedRiemannZeta₀_conj` directly, with NO case split
and NO poles to dodge. From there: `completedRiemannZeta_conj_vendored` follows from the global
(unconditional, all `s`) identity `completedRiemannZeta_eq`; `Gammaℝ_conj` follows from
`Complex.Gamma_conj` plus the same real-cpow trick applied to the constant `π`;
`riemannZeta_conj_vendored` follows from `riemannZeta_def_of_ne_zero` (case `s ≠ 0`) plus
`riemannZeta_zero = -1/2` (real, case `s = 0`); `xi_conj_vendored` is then push_cast/ring from
`completedRiemannZeta₀_conj` through `xi`'s own definition (`Xi.xi`, no case split needed
since `completedRiemannZeta₀_conj` already holds everywhere).
-/

namespace RH.Thesis.Xi

open Complex MeasureTheory Set

/-- **Real-base cpow conjugates by negating the exponent's imaginary part alone**: for a
nonnegative real `r`, `conj (r^w) = r^(conj w)`. The branch-cut hypothesis of
`Complex.cpow_conj` (`arg ≠ π`) is automatic for a nonnegative real base
(`Complex.arg_ofReal_of_nonneg` gives `arg = 0 ≠ π`). Used twice below: for the Mellin
variable `t > 0` and for the constant `π`. -/
theorem ofReal_cpow_conj {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    starRingEnd ℂ ((r : ℂ) ^ w) = (r : ℂ) ^ (starRingEnd ℂ w) := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr]; exact Real.pi_pos.ne
  have h := Complex.cpow_conj (r : ℂ) w harg
  rw [Complex.conj_ofReal] at h
  exact h.symm

/-- **Mellin transform of a pointwise-real integrand commutes with conjugation.**
Unconditional: `MeasureTheory.integral_conj` is unconditional (a non-integrable Bochner
integral is junk-0, and `conj 0 = 0`), and the `t^(s-1)` factor conjugates termwise via
`ofReal_cpow_conj` since `t ∈ Ioi 0` has nonnegative real part. This is the Route-B
engine: no analytic continuation is used anywhere, since `mellin f` (unlike a Dirichlet
series) is already defined at every `s`. -/
theorem mellin_conj_of_real {f : ℝ → ℂ} (hf : ∀ t : ℝ, 0 < t → starRingEnd ℂ (f t) = f t)
    (s : ℂ) : starRingEnd ℂ (mellin f s) = mellin f (starRingEnd ℂ s) := by
  unfold mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [Set.mem_Ioi] at ht
  have hcp : starRingEnd ℂ ((t : ℂ) ^ (s - 1)) = (t : ℂ) ^ (starRingEnd ℂ s - 1) := by
    rw [ofReal_cpow_conj ht.le, map_sub, map_one]
  simp only [smul_eq_mul, map_mul, hf t ht, hcp]

/-- **Λ₀ is conjugate-symmetric on the nose** — `completedRiemannZeta₀ (conj s)
= conj (completedRiemannZeta₀ s)` for EVERY `s`, no exceptional points. Definition-chase:
`completedRiemannZeta₀ w = mellin P.f_modif (w/2) / 2` where `P = hurwitzEvenFEPair 0`
(`completedRiemannZeta₀ = completedHurwitzZetaEven₀ 0`, itself `(hurwitzEvenFEPair
0).Λ₀ (·/2) / 2`, `Λ₀ := mellin f_modif` — all `rfl`-transparent, matching the local
unfolding already used in `Xi.completedRiemannZeta₀_growth_on_strip`); `P.f_modif` is
built from `P.f = ofReal ∘ evenKernel 0`, `P.f₀ = if (0:UnitAddCircle) = 0 then 1 else 0
= 1`, `P.ε = 1`, `P.g₀ = 1` — an indicator-glued combination of real casts, hence
pointwise fixed by `conj`. -/
theorem completedRiemannZeta₀_conj (s : ℂ) :
    completedRiemannZeta₀ (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta₀ s) := by
  set P : WeakFEPair ℂ := HurwitzZeta.hurwitzEvenFEPair (0 : UnitAddCircle) with hPdef
  have hPf : ∀ t : ℝ, P.f t = (HurwitzZeta.evenKernel (0 : UnitAddCircle) t : ℂ) := by
    intro t; rw [hPdef]; rfl
  have hPf0 : P.f₀ = (1 : ℂ) := by rw [hPdef]; exact if_pos rfl
  have hPg0 : P.g₀ = (1 : ℂ) := by rw [hPdef]; rfl
  have hPeps : P.ε = (1 : ℂ) := by rw [hPdef]; rfl
  have hreal : ∀ t : ℝ, starRingEnd ℂ (P.f_modif t) = P.f_modif t := by
    intro t
    unfold WeakFEPair.f_modif
    simp only [Pi.add_apply, map_add, Set.indicator_apply, apply_ite (starRingEnd ℂ), map_zero]
    split_ifs with h1 h2 <;>
      simp [hPf, hPf0, hPeps, hPg0, smul_eq_mul, Complex.conj_ofReal]
  have hval : ∀ w : ℂ, completedRiemannZeta₀ w = mellin P.f_modif (w / 2) / 2 := by
    intro w; rw [hPdef]; rfl
  have hmc := mellin_conj_of_real (fun t (_ : 0 < t) => hreal t) (s / 2)
  have hs2 : starRingEnd ℂ (s / 2) = starRingEnd ℂ s / 2 := by
    rw [map_div₀, map_ofNat]
  rw [hval, hval, map_div₀, ← hs2, ← hmc, map_ofNat]

/-- **Λ conjugates too**, unconditionally on all `s` (the pole-correction terms
`1/s`, `1/(1-s)` conjugate by field-hom algebra alone — Lean's junk convention `1/0 = 0`
makes this hold even at the "poles" `s = 0, 1`, so there is no case split). -/
theorem completedRiemannZeta_conj_vendored (s : ℂ) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by
  simp only [completedRiemannZeta_eq, completedRiemannZeta₀_conj, map_sub, map_div₀, map_one]

/-- **Gammaℝ conjugates**, unconditionally: `Gammaℝ s = π^(-s/2) · Γ(s/2)`, and both
factors conjugate termwise (`ofReal_cpow_conj` for the real constant `π`,
`Complex.Gamma_conj` for the archimedean Gamma factor). -/
theorem Gammaℝ_conj (s : ℂ) :
    Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  have hpi : starRingEnd ℂ ((Real.pi : ℂ) ^ (-s / 2)) = (Real.pi : ℂ) ^ (-(starRingEnd ℂ s) / 2) := by
    rw [ofReal_cpow_conj Real.pi_pos.le]
    congr 1
    rw [map_div₀, map_neg, map_ofNat]
  rw [hpi]
  congr 2
  rw [map_div₀, map_ofNat]

/-- **`riemannZeta` is conjugate-symmetric — the mirror-band brick.** ζ(conj s) =
conj(ζ(s)) for EVERY `s : ℂ`. Two cases: `s ≠ 0` reduces to `completedRiemannZeta_conj_vendored`
and `Gammaℝ_conj` via `riemannZeta_def_of_ne_zero`; `s = 0` is `riemannZeta_zero = -1/2`,
a real value fixed by `conj`, matching `conj 0 = 0`. -/
theorem riemannZeta_conj_vendored (s : ℂ) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [map_zero, riemannZeta_zero, map_div₀, map_neg, map_one, map_ofNat]
  · have hcs : starRingEnd ℂ s ≠ 0 := fun h => hs (by simpa using congrArg (starRingEnd ℂ) h)
    rw [riemannZeta_def_of_ne_zero hcs, riemannZeta_def_of_ne_zero hs,
        completedRiemannZeta_conj_vendored, Gammaℝ_conj, map_div₀]

/-- **ξ is conjugate-symmetric — the mirror-band brick, promoted to ξ.** Direct from
`xi`'s own definition (`s(s−1)/2 · Λ₀(s) + ½`, `Xi.xi` line 38) and
`completedRiemannZeta₀_conj`: every factor is either a ring-hom-transparent polynomial in
`s` or `completedRiemannZeta₀ s`, and `½` is real. No case split on `s = 0, 1` is needed
(unlike `xi_eq_completed_vendored`) because `completedRiemannZeta₀_conj` already holds
everywhere. -/
theorem xi_conj_vendored (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  unfold xi
  simp only [map_add, map_mul, map_div₀, map_sub, map_one, map_ofNat, completedRiemannZeta₀_conj]

/-- **Every zero of ξ has a conjugate zero** — the mirror-band's raison d'être: if `ρ` is
a nontrivial zero, so is `conj ρ`. One line from `xi_conj_vendored`. -/
theorem xi_zero_conj_vendored {ρ : ℂ} (h : xi ρ = 0) : xi (starRingEnd ℂ ρ) = 0 := by
  rw [xi_conj_vendored, h, map_zero]

end RH.Thesis.Xi
