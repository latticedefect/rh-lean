/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Vendor.Nov01.Xi
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import HurwitzZeros
import Theorems.Thm_RH_Ruelle_Brandt167_isingZ_diag_eq_sum
import Theorems.Thm_RH_Ruelle_Brandt167_isingZ_diag_self_inversive
import Theorems.Thm_RH_Ruelle_NSpinFull_ruelle_core
import Theorems.Thm_RH_Ruelle_Proof_zeros_on_unit_circle

/-!
# LeeYangBridge — Lee-Yang representations of Ξ imply the Riemann Hypothesis

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on:**
- `RiemannHypothesis/Xi.lean` (whole; the definitional core read in full, the Hadamard-growth
  proof bodies — `xi_growth`/`completedRiemannZeta₀_growth_on_strip`/`xi_zeroCount*` — skimmed
  by declaration signature since none of that machinery is used here) for `Xi.xi`,
  `Xi.xi_differentiable`, `Xi.xi_zero_iff`, `Xi.xi_zero`.
- `RiemannHypothesis/Zeros.lean` (whole) for `IsNontrivialZero`, `RiemannHypothesis`.
- `RiemannHypothesis/XiConj.lean` (whole) for the conjugate-symmetry brick; not consumed
  directly below (Route B below needs no reflection argument — see the `approximant_zeros_real`
  docstring), read as instructed.
- `RiemannHypothesis/RealZeros.lean` (whole) for the reality picture around `Xi.xi`'s zeros
  (`xiZero_im_ne_zero`: ξ has no REAL zero — the complementary fact to this file's target,
  which is that every zero of `Xi_line` — ξ read along the critical line — has real
  *parameter*); not consumed directly, read as instructed.
- `ClassicalRH/WeilExplicit.lean` line 105 `critical_circle_iff_critical_line` — read as the
  named precedent for a "critical circle ↔ critical line" substitution lemma in this corpus;
  it is a DIFFERENT substitution (Ihara/Euler `u = q^{-s}`, not the Lee-Yang fugacity
  `z = e^{i s t}` used here) so it is not imported or applied, only stood on as the pattern
  precedent the rule asks to name.
- `RiemannHypothesis/ConnesChainA.lean` line 65 `HurwitzOnLine` (the named target Prop) and
  `RiemannHypothesis/HurwitzZeros.lean` (whole) `im_eq_zero_of_limit` / `hurwitzOnLine_holds` —
  Hurwitz's zeros-of-limits theorem, PROVED there (pure trio) via the minimum-modulus route
  (per the coordinator's message: stand on it directly, do not restate it as a hypothesis).
- `ClassicalRH/LeeYang/Brandt167.lean` (whole, this session's own Step 3) for `isingZ_diag`,
  `isingZ_diag_eq_sum`, `isingZ_diag_self_inversive` (proved GENERALLY over `n, J`, not
  Brandt-167-specific — reused verbatim here for an arbitrary `(n k, J k)`).
- `ClassicalRH/LeeYang/NSpinFull.lean` (this session's Step 2) for `isingZ`, `ruelle_core`
  (carries the one `sorry` from Step 2; every theorem below that touches `ruelle_core` inherits
  it, reported honestly in the axiom prints) and `ClassicalRH/LeeYang/Proof.lean` for
  `zeros_on_unit_circle`.

**Search for an existing Lee-Yang-representation-of-ξ / Pólya-Jensen-type bridge to RH**:
`grep -rniE "leeyang|lee.?yang|polya|jensen.*rh|xi_line|hurwitzonline" ClassicalRH
RiemannHypothesis PrimeNumberTheoremAnd SpherePacking` (excluding this file and Step 2/3's own
new files) — no hits beyond the Lee-Yang library ported in Steps 2-3 and the Jensen-formula
IMPORT already used by `Xi.lean`'s (unrelated) Hadamard zero-counting machinery. No existing
"Lee-Yang representation ⟹ RH" bridge exists anywhere in the corpus — confirmed absence.

## A correction to the dictated `LeeYangRepresentation` shape

The task brief's literal `LeeYangRepresentation` Prop omits any sign/nonvanishing hypothesis on
the sequence `s : ℕ → ℝ` of fugacity-phase parameters. This is unsound as written: at any `k`
with `s k = 0`, every fugacity `exp(I · s k · t) = 1` is the CONSTANT `1`, independent of `t`, so
`f k` would be a constant function of `t` — either nonvanishing everywhere (vacuously fine) or
identically `c k * isingZ (n k) (J k) (β k) (fun _ => 1)`, which if `0` would violate "eventually
every zero of `f k` is real" (a constant-zero function has EVERY `t` as a zero, including
non-real `t`). The narrative in the task brief itself already assumes `s_k > 0` ("for `s_k > 0`,
`Im t > 0` ⟹ `|e^{i s_k t}| < 1`"), so this file adds `(∀ k, 0 < s k)` to the definition — the
same kind of explicit, documented correction Step 2 made to `isingZ`'s sign.

## The route taken (simpler than the task brief's sketch)

The brief sketches a two-case argument (`Im t > 0` directly from `ruelle_core`, `Im t < 0` by a
separate reflection). This file uses ONE cleaner route instead: `Proof.zeros_on_unit_circle`
already combines "no zeros inside" (from `ruelle_core`) with self-inversivity
(`Brandt167.isingZ_diag_self_inversive`, valid for any real symmetric `J`) into "every zero lies
on `‖z‖ = 1`" in a single theorem — covering BOTH signs of `Im t` at once, with no case split.
Converting `‖e^{i s t}‖ = 1` to `t.im = 0` then only needs `s ≠ 0` (not `s > 0`); `s k > 0` is
kept only because the task brief's own hypothesis list names it and it costs nothing.
-/

namespace RH.Thesis.LeeYangBridge

open Complex RH.Ruelle.NSpinFull RH.Ruelle.Proof RH.Ruelle.Brandt167

noncomputable section

/-! ## `Ξ` read along the critical line -/

/-- **`Ξ` on the critical line**: `Xi_line t = ξ(½ + it)`. A zero of `Xi_line` at `t` is a zero
of `ξ` at `½ + it`; `RiemannHypothesis` (every nontrivial ζ-zero has `Re = ½`) is exactly the
statement that every zero of `Xi_line` has `t` real (`t.im = 0`). -/
def Xi_line (t : ℂ) : ℂ := Xi.xi (1 / 2 + t * I)

/-- `Xi_line` is entire: composition of `Xi.xi_differentiable` with the affine map `t ↦ ½+tI`. -/
theorem Xi_line_differentiable : Differentiable ℂ Xi_line :=
  Xi.xi_differentiable.comp
    ((differentiable_const (1 / 2 : ℂ)).add (differentiable_id.mul (differentiable_const I)))

/-- The point `t = I/2` sends `½ + tI` to `0`, so `Xi_line (I/2) = ξ(0) = ½`. -/
theorem Xi_line_at_I_div_two : Xi_line (I / 2) = 1 / 2 := by
  have hII : I * I = -1 := Complex.I_mul_I
  have harg : (1 : ℂ) / 2 + I / 2 * I = 0 := by
    have h : I / 2 * I = -(1 / 2 : ℂ) := by
      rw [div_mul_eq_mul_div, hII]; norm_num
    rw [h]; ring
  unfold Xi_line
  rw [harg, Xi.xi_zero]

/-- **`Xi_line` is not identically zero.** Witnessed at `t = I/2`, where it equals `½ ≠ 0`. -/
theorem Xi_line_ne_zero : Xi_line ≠ 0 := by
  intro h
  have h2 : Xi_line (I / 2) = 0 := by rw [h]; rfl
  rw [Xi_line_at_I_div_two] at h2
  norm_num at h2

/-- The affine substitution inverse to `Xi_line`'s: `½ + (-I·(ρ-½))·I = ρ`, for any `ρ`. -/
theorem affine_inverse (ρ : ℂ) : (1 : ℂ) / 2 + (-I * (ρ - 1 / 2)) * I = ρ := by
  have hII : I * I = -1 := Complex.I_mul_I
  have h : (-I * (ρ - 1 / 2)) * I = -(I * I) * (ρ - 1 / 2) := by ring
  rw [h, hII]; ring

/-- The imaginary part of the substitution point: `(-I·(ρ-½)).im = ½ - ρ.re`. -/
theorem affine_inverse_im (ρ : ℂ) : (-I * (ρ - 1 / 2)).im = 1 / 2 - ρ.re := by
  simp [Complex.mul_im, Complex.sub_im, Complex.sub_re]

/-! ## The finite, unconditional fact: every approximant's zeros are real-parameter -/

/-- **Every zero of a finite ferromagnetic Lee-Yang approximant, in the fugacity-phase
parametrization `z = e^{ist}` (`s > 0`), has real parameter `t`.** This is the "finite fact"
the task brief names — unconditional in the sense that it is a per-`k`, purely algebraic
consequence of `ruelle_core` + self-inversivity (`Proof.zeros_on_unit_circle`, `Brandt167.
isingZ_diag_self_inversive`), with no limit or Hurwitz argument anywhere. It inherits
`ruelle_core`'s `sorry` (see `NSpinFull.lean`), reported honestly in the axiom print. -/
theorem approximant_zeros_real (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ) (c : ℂ)
    (hβ : 0 < β) (hs : 0 < s) (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (hc : c ≠ 0) :
    ∀ t : ℂ, c * isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t)) = 0 → t.im = 0 := by
  intro t ht
  have hzero : isingZ_diag n J β (Complex.exp (I * (s : ℂ) * t)) = 0 :=
    (mul_eq_zero.mp ht).resolve_left hc
  have hnv : ∀ z : ℂ, ‖z‖ < 1 → isingZ_diag n J β z ≠ 0 := fun z hz =>
    ruelle_core n J β hβ hJnn hJsymm (fun _ => z) (fun _ => hz)
  have hcircle : ‖Complex.exp (I * (s : ℂ) * t)‖ = 1 :=
    zeros_on_unit_circle (isingZ_diag_self_inversive n J hJsymm β) hnv _ hzero
  have hnorm_eq : ‖Complex.exp (I * (s : ℂ) * t)‖ = Real.exp (-(s * t.im)) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hnorm_eq] at hcircle
  have hexp0 : -(s * t.im) = 0 := (Real.exp_eq_one_iff (-(s * t.im))).mp hcircle
  have hst : s * t.im = 0 := by linarith
  rcases mul_eq_zero.mp hst with hs0 | ht0
  · exact absurd hs0 hs.ne'
  · exact ht0

/-! ## The finite ferromagnetic approximant is entire -/

/-- `isingZ_diag n J β` is entire: `isingZ_diag_eq_sum` writes it as a finite sum of monomials
`z ^ S.card` with real-constant coefficients. -/
theorem isingZ_diag_differentiable (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) :
    Differentiable ℂ (isingZ_diag n J β) := by
  have heq : isingZ_diag n J β = fun z : ℂ => (Finset.univ : Finset (Finset (Fin n))).sum
      fun S => z ^ S.card * (RH.Ruelle.Brandt167.isingWeight n J β S : ℂ) := by
    funext z; exact isingZ_diag_eq_sum n J β z
  rw [heq]
  exact Differentiable.fun_sum fun S _ => (differentiable_id.fun_pow S.card).mul_const _

/-- Each finite approximant `f k` is entire: composition of `isingZ_diag_differentiable` with
the entire fugacity map `t ↦ e^{i s t}`. -/
theorem approximant_differentiable (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ) (c : ℂ) :
    Differentiable ℂ
      (fun t : ℂ => c * isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t))) := by
  have hexp : Differentiable ℂ (fun t : ℂ => Complex.exp (I * (s : ℂ) * t)) :=
    Complex.differentiable_exp.comp ((differentiable_const (I * (s : ℂ))).mul differentiable_id)
  have hcomp : Differentiable ℂ
      (fun t : ℂ => isingZ_diag n J β (Complex.exp (I * (s : ℂ) * t))) :=
    (isingZ_diag_differentiable n J β).comp hexp
  exact hcomp.const_mul c

/-! ## The Lee-Yang representation of `Ξ` -/

/-- **A finite-ferromagnet Lee-Yang representation of `Ξ` along the critical line.**
`n k` finite ferromagnets with real symmetric nonnegative couplings `J k`, positive
temperatures `β k`, positive fugacity-phase parameters `s k` (see the module docstring's
correction), normalizations `c k ≠ 0`, whose diagonal partition functions in the fugacity
`e^{i s_k t}`, rescaled by `c k`, converge locally uniformly to `Xi_line`. -/
def LeeYangRepresentation : Prop :=
  ∃ (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ) (s : ℕ → ℝ) (c : ℕ → ℂ),
    (∀ k, 0 < β k) ∧ (∀ k, 0 < s k) ∧ (∀ k i j, 0 ≤ J k i j) ∧ (∀ k i j, J k i j = J k j i) ∧
    (∀ k, c k ≠ 0) ∧
    TendstoLocallyUniformly
      (fun k t => c k * isingZ (n k) (J k) (β k) (fun _ => Complex.exp (I * (s k : ℂ) * t)))
      Xi_line Filter.atTop

/-- **The bridge: a Lee-Yang representation of `Ξ` implies the Riemann Hypothesis.**
Every approximant is entire (`approximant_differentiable`) with only real-parameter zeros
(`approximant_zeros_real`, unconditionally at every `k`, hence eventually); `Xi_line` is entire
and not identically zero (`Xi_line_differentiable`, `Xi_line_ne_zero`). Hurwitz's zeros-of-limits
theorem (`HurwitzZeros.im_eq_zero_of_limit`, proved pure trio, stood on directly per the
coordinator's note) then gives every zero of `Xi_line` a real parameter; unwinding the affine
substitution `t = -I·(ρ - ½)` turns "`t.im = 0`" into "`ρ.re = ½`" for every nontrivial zero `ρ`
of `ζ` (via `Xi.xi_zero_iff`). Inherits `ruelle_core`'s `sorry` through
`approximant_zeros_real`. -/
theorem rh_of_leeYangRepresentation (hrep : LeeYangRepresentation) : RiemannHypothesis := by
  obtain ⟨n, J, β, s, c, hβ, hs, hJnn, hJsymm, hcne, hconv⟩ := hrep
  have hfdiff : ∀ k, Differentiable ℂ
      (fun t => c k * isingZ (n k) (J k) (β k) (fun _ => Complex.exp (I * (s k : ℂ) * t))) :=
    fun k => approximant_differentiable (n k) (J k) (β k) (s k) (c k)
  have hreal : ∀ᶠ k in Filter.atTop,
      ∀ z : ℂ, c k * isingZ (n k) (J k) (β k) (fun _ => Complex.exp (I * (s k : ℂ) * z)) = 0 →
        z.im = 0 :=
    Filter.Eventually.of_forall fun k =>
      approximant_zeros_real (n k) (J k) (β k) (s k) (c k) (hβ k) (hs k) (hJnn k) (hJsymm k)
        (hcne k)
  intro ρ hρ
  obtain ⟨hζ, hre0, hre1⟩ := hρ
  have hξ : Xi.xi ρ = 0 := (Xi.xi_zero_iff ρ).mpr ⟨hζ, hre0, hre1⟩
  have hXiline : Xi_line (-I * (ρ - 1 / 2)) = 0 := by
    unfold Xi_line
    rw [affine_inverse]
    exact hξ
  have htim := HurwitzZeros.im_eq_zero_of_limit hfdiff Xi_line_differentiable hreal hconv
    Xi_line_ne_zero hXiline
  rw [affine_inverse_im] at htim
  linarith

end

end RH.Thesis.LeeYangBridge
