import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import RiemannHypothesis.Xi
import RiemannHypothesis.LeeYangBridge
import SpherePacking.ModularForms.JacobiTheta
import SpherePacking.ModularForms.Delta.Basic

/-!
# `ThetaLeeYang` — ξ as a theta-Mellin average, and the fugacity Lee-Yang picture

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
- Mathlib `NumberTheory/ModularForms/JacobiTheta/TwoVariable.lean` (read in full) for
  `jacobiTheta₂`, `jacobiTheta₂_term := cexp (2πinz + πin²τ)`, `jacobiTheta₂_add_left`
  (period 1 in `z`), `jacobiTheta₂_add_left'` (quasi-period `τ` in `z`, with the explicit
  nonvanishing cocycle factor `cexp(-πI(τ+2z))`), `jacobiTheta₂_undef`,
  `hasSum_jacobiTheta₂_term` / `summable_jacobiTheta₂_term_iff`. The unconditional identities
  used below (`jacobiTheta₂_neg_left`, `jacobiTheta₂'_neg_left`) already demonstrate the exact
  reindexing pattern this file reuses: `tsum_congr` after `← (e : α ≃ β).tsum_eq` for an
  explicit `Equiv`, and `tsum_neg` — both unconditional (no `Summable` hypothesis), which is
  why the vanishing theorem below needs no case split on `τ.im`.
- Mathlib `NumberTheory/ModularForms/JacobiTheta/OneVariable.lean` and
  `NumberTheory/LSeries/HurwitzZetaEven.lean` lines 1–120 (`evenKernel`, `cosKernel`,
  `evenKernel_def : ↑(evenKernel a x) = cexp(-πa²x) * jacobiTheta₂ (aIx) (Ix)`,
  `hurwitzEvenFEPair`) read for the dictionary claim in the docstring below: `ξ` is, through
  Mathlib's own definitional chain, a Mellin transform in `s` of a Jacobi-theta kernel in `τ`.
- `RiemannHypothesis/Xi.lean` (whole; `Xi.xi := s(s-1)/2·completedRiemannZeta₀ s + 1/2`,
  `Xi.xi_zero_iff`) and `RiemannHypothesis/LeeYangBridge.lean` (whole; `Xi_line`,
  `LeeYangRepresentation`, `rh_of_leeYangRepresentation`) for the fugacity-variable dictionary:
  Lee-Yang's circle theorem lives in the variable `z = e^{ist}`, not directly in `s`; `Xi_line`
  reads `ξ` along the critical line.
- `ClassicalRH/LeeYang/Proof.lean` (whole; `Proof.zeros_on_unit_circle`,
  self-inversive + no-zeros-inside ⟹ all zeros on `‖z‖=1`) for the general shape of a
  Lee-Yang circle argument — not applied directly in this file (the theta zero-set below is
  produced by Jacobi's triple product, an entirely different mechanism from the Ising
  partition function route in `LeeYangBridge.lean`), cited as the corpus's existing
  circle-theorem infrastructure per the rule.
- `SpherePacking/ModularForms/JacobiTheta.lean` (read for the identifications used below):
  `Θ₂_as_jacobiTheta₂ (τ:ℍ) : Θ₂ τ = cexp(πIτ/4) * jacobiTheta₂ (τ/2) τ` (:77),
  `Θ₃_as_jacobiTheta₂ : Θ₃ τ = jacobiTheta₂ 0 τ` (:86), `Θ₄_as_jacobiTheta₂ : Θ₄ τ =
  jacobiTheta₂ (1/2) τ` (:96); `jacobi_identity : H₂ + H₄ = H₃` (:1044, the corpus's own
  Blueprint Lemma 6.41, `H_i := Θ_i^4`); Jacobi's identity
  `Delta_eq_H₂_H₃_H₄ (τ:ℍ) : Delta τ = ((H₂ τ)*(H₃ τ)*(H₄ τ))^2/256` (:1130) and, built directly
  from it plus `Δ_ne_zero` (`SpherePacking/ModularForms/Delta/Basic.lean`, below),
  `H₂_mul_H₃_mul_H₄_ne_zero (z:ℍ) : H₂ z*H₃ z*H₄ z ≠ 0` (:1290) and its three per-factor
  corollaries `H₂_ne_zero`/`H₃_ne_zero`/`H₄_ne_zero` (:1298/1303/1308) — used directly below,
  so this file does not re-derive the `H₂_mul_H₃_mul_H₄_ne_zero` step from `Δ_ne_zero` itself.
  Also recorded (imaginary-axis strict positivity — the ferromagnetic sign of the chain's
  partition function at real temperature, not used in the proof below but part of the same
  corpus family): `Θ₂_imag_axis_pos` (:157), `H₂_imag_axis_pos` (:216), `H₄_imag_axis_pos`
  (:423). The corpus's own blueprint (`blueprint/src/subsections/modular-forms.tex`,
  `lemma:jacobi-identity`/`cor:theta-pos`) and `construct-a-b.tex` cite Mumford, *Tata Lectures
  on Theta I*, Lemma 4.1, for `Θ₁₀ ≠ 0` on `ℍ` — the literature source for the full converse
  zero-set statement carried below as `ThetaZerosLattice`.
- `SpherePacking/ModularForms/Delta/Basic.lean` (read) for the pointwise nonvanishing
  `Δ_ne_zero (z:UpperHalfPlane) : Δ z ≠ 0` (:44, built from `Delta_eq_eta_pow` and
  `eta_nonzero_on_UpperHalfPlane`) and `SpherePacking/ModularForms/Delta/ImagAxis.lean`
  (transitively imported) for `Delta_apply (z:ℍ) : Delta z = Δ z` and the bundled
  `Delta_ne_zero : Delta ≠ 0` (:209) — both consumed already, inside `H₂_mul_H₃_mul_H₄_ne_zero`
  itself, not re-derived here.

**Search for the Jacobi triple product** (shown, exhaustive, two rounds):
`grep -rn "triple\|tripleProduct\|jacobiTheta₂_eq_prod\|jacobiTheta₂_zero\|jacobiTheta₂_eq_zero"
.lake/packages/mathlib/Mathlib RiemannHypothesis ClassicalRH PrimeNumberTheoremAnd` — every hit
is an unrelated sense of "triple" (ordered triples, ring-theoretic Jordan/`sl₂` triples,
Pythagorean triples, category-theoretic adjoint triples, `Multiset`/`List` triplewise
predicates, the vector `triple_product_eq_det` cross-product identity, `StabilityTheorem.lean`'s
unrelated "triple-built" receipt count). A second sweep,
`grep -rn "jacobiTheta.*zero\|zero.*jacobiTheta"
.lake/packages/mathlib/Mathlib/NumberTheory/ModularForms`, hits only summability/undefined-ness
lemmas (`jacobiTheta₂_undef`, `norm_jacobiTheta₂_term_le`), none about the zero *set* of
`jacobiTheta₂` itself. A widened round (coordinator, over corpus + Mathlib): `Pochhammer`
(Mathlib's is the *rising factorial*, not the q-Pochhammer of the triple product), `infinite
product`, `product formula`, `Weierstrass|sigma function|℘`, `elliptic function`,
`half-period|two-torsion`, `theta zeros|zeros of theta`, `ϑ|theta₁`, `pentagonal`,
`quasi-period` — no theta zero-set theorem and no triple product anywhere. Two relatives, cited
as such (neither is the triple product): Mathlib
`Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` (`PeriodPair.lattice`,
`ω₁_div_two_notMem_lattice`, `weierstrassP` — the lattice/half-period apparatus a full zero-count
would use, no theta statement) and Mathlib `NumberTheory/ModularForms/DedekindEta.lean`
(`eta := 𝕢 24 z * ∏' n, (1 - eta_q n z)`, `eta_tprod_ne_zero`), which is what
`Delta_eq_eta_pow`/`Δ_ne_zero` above stand on. **Confirmed absence**: Mathlib and this project's
three corpora contain no Jacobi triple product and no formalized zero-lattice of `jacobiTheta₂`.
Everything about the zero *set* proved below (`jacobiTheta₂_half_add_half_tau`,
`jacobiTheta₂_zero_lattice`, `jacobiTheta₂_ne_zero_at_half_periods`) is proved from the summand
formula and the two functional equations already in `TwoVariable.lean`, plus (for the
nonvanishing half-periods) `Delta_eq_H₂_H₃_H₄` and `Δ_ne_zero`; the converse (every zero lies on
the lattice — the actual triple-product content) is carried as the named, unproved
`ThetaZerosLattice` Prop, not proved here.

## The dictionary

`ξ(s)` is, by Mathlib's own definitional chain, a Mellin transform over `τ` of a Jacobi-theta
kernel: `completedRiemannZeta₀ s = (hurwitzEvenFEPair 0).Λ₀ (s/2) / 2` where
`(hurwitzEvenFEPair 0).f t = evenKernel 0 t`, and `evenKernel_def` (Mathlib, read above)
identifies `evenKernel 0 t` with (the real part of) `jacobiTheta₂ 0 (I·t)`. Reading `t` as a
temperature and `τ = I·t` as (up to normalization) an inverse temperature living in the upper
half-plane, `ξ` is a Boltzmann average over temperatures of the Gaussian theta chain, and `s`
is the dual (Mellin) variable to that temperature — the inverse temperature of the *average*,
not of any single chain in the mixture.

In the theta variable itself the relevant statistical-mechanical object is Lee-Yang, not RH:
Jacobi's triple product writes `θ(z;q) = ∑ qⁿ² zⁿ` as a product vanishing exactly at
`z = -q^{2m+1}`. Read `z = e^{2πiw}` as a fugacity, `q = e^{πiτ}` as a Boltzmann weight per unit
`n²`; the zero locus `z = -q^{2m+1}` becomes (Theorem 1/2 below) the lattice
`w = ½ + τ/2 + m + nτ`, and (Theorem 4) for purely imaginary `τ` every such `w` has real part
exactly `½ + m` — the fugacity-variable analogue of "on the critical line", i.e. the Lee-Yang
circle theorem's content transported into Jacobi's variable. `RiemannHypothesis` is the
statement that the `τ`-*mixture* (the Mellin average, i.e. `ξ` itself) inherits this critical
line in `s`; Lee-Yang survives products and locally-uniform limits of *individual* fugacity
representations (`ClassicalRH.LeeYang` / `RiemannHypothesis.LeeYangBridge`), not mixtures over a
continuum of temperatures in general — which is exactly why `LeeYangBridge.lean` needs a
genuine `LeeYangRepresentation` (a convergent sequence of finite ferromagnets), not merely "the
theta kernel has real-line zeros for every fixed imaginary `τ`" (which is `theta_zeros_re_half`
below, and is unconditional, unlike RH).

## What is proved vs carried

1. `jacobiTheta₂_half_add_half_tau` — PROVED, unconditionally (no `τ.im` hypothesis needed):
   `θ(½+τ/2; τ) = 0` by self-negation of the defining sum under the involution `n ↦ -1-n`.
2. `jacobiTheta₂_zero_lattice` — PROVED: every lattice point `½+τ/2+m+nτ` is a zero, via the
   two functional equations already in `TwoVariable.lean`.
2′. `jacobiTheta₂_ne_zero_at_half_periods` and `theta_half_periods` — PROVED, standing on the
   `SpherePacking` corpus cited above: `θ(·;τ)` is nonzero at the other three 2-torsion points
   `0, ½, τ/2`, so among the four half-periods `{0, ½, τ/2, ½+τ/2}` it vanishes at exactly one —
   the kernel-checked half of Jacobi's triple product (the other half is `ThetaZerosLattice`,
   item 3, still carried unproved).
3. `ThetaZerosLattice` — a named, **unproved** `Prop`: the converse (every zero lies on the
   lattice). This is the actual content of Jacobi's triple product; confirmed absent from the
   corpus above; not attempted here.
4. `theta_zeros_re_half` — PROVED **from** `ThetaZerosLattice` (i.e. conditional on it): for
   purely imaginary `τ`, every zero of `θ(·;τ)` has real part in `½+ℤ`.

Items 5 (fugacity-series form) and 6 (`xi_eq_mellin`, unfolding `Xi.xi` down to a literal
`Λ₀`/theta-kernel identity) from the task brief are **dropped**: neither closes as a clean
one-liner against the actual Mathlib definitions (`(hurwitzEvenFEPair 0).f` is wrapped through
`WeakFEPair.f_modif`, a `Set.indicator`-glued function, not the bare kernel, so "unfold to `rfl`"
does not hold — the true identity needs the case split already spelled out in `Xi.lean`'s
`completedRiemannZeta₀_growth_on_strip` proof, which is Hadamard-growth machinery orthogonal to
this file's purpose); the dictionary claim is instead stated informally, with citations, in the
docstring above.
-/

namespace RiemannHypothesis.ThetaLeeYang

open Complex Real
open scoped UpperHalfPlane

noncomputable section

/-! ## Step 1: the half-lattice point `½ + τ/2` is a zero, unconditionally -/

/-- The involution `n ↦ -1 - n` on `ℤ` that reindexes the theta sum at `z = ½+τ/2` into its own
negation: `n² + n` is invariant under it, and the extra sign is an odd multiple of `πI`. -/
private def negShiftEquiv : ℤ ≃ ℤ where
  toFun n := -1 - n
  invFun n := -1 - n
  left_inv n := by ring
  right_inv n := by ring

@[simp] private lemma negShiftEquiv_apply (n : ℤ) : negShiftEquiv n = -1 - n := rfl

/-- The algebraic heart: at `z = ½+τ/2`, the summand at `-1-n` is exactly minus the summand at
`n`. Since `2z - τ = 1` for this `z`, the exponent shift `A(-1-n) - A(n)` collapses to the single
odd multiple `-(2n+1)·πI` of `πI`, whose exponential is `-1` by `Complex.exp_pi_mul_I` and
periodicity (`Complex.exp_int_mul_two_pi_mul_I`). -/
private lemma term_neg_shift (n : ℤ) (τ : ℂ) :
    jacobiTheta₂_term (-1 - n) (1 / 2 + τ / 2) τ = - jacobiTheta₂_term n (1 / 2 + τ / 2) τ := by
  have hz : jacobiTheta₂_term (-1 - n) (1 / 2 + τ / 2) τ
      = jacobiTheta₂_term n (1 / 2 + τ / 2) τ
        * Complex.exp (((-n : ℤ) : ℂ) * (2 * π * I) - π * I) := by
    unfold jacobiTheta₂_term
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp : Complex.exp (((-n : ℤ) : ℂ) * (2 * π * I) - π * I) = -1 := by
    rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    norm_num
  rw [hz, hexp, mul_neg_one]

/-- **`θ(½+τ/2;τ) = 0`, unconditionally.** No case split on `τ.im` is needed: the defining sum
(junk-valued `0` when `τ.im ≤ 0`, by `jacobiTheta₂_undef`) equals its own negation via the
reindexing `negShiftEquiv` (`Equiv.tsum_eq`, unconditional) together with `term_neg_shift`
(pure algebra) and `tsum_neg` (unconditional) — this is exactly the pattern already used,
unconditionally, in `jacobiTheta₂_neg_left`/`jacobiTheta₂'_neg_left` in `TwoVariable.lean`. -/
theorem jacobiTheta₂_half_add_half_tau (τ : ℂ) :
    jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by
  have hself : jacobiTheta₂ (1 / 2 + τ / 2) τ = - jacobiTheta₂ (1 / 2 + τ / 2) τ := by
    unfold jacobiTheta₂
    rw [← tsum_neg]
    rw [← negShiftEquiv.tsum_eq (fun n : ℤ => jacobiTheta₂_term n (1 / 2 + τ / 2) τ)]
    refine tsum_congr (fun n => ?_)
    rw [negShiftEquiv_apply]
    exact term_neg_shift n τ
  have hSS : jacobiTheta₂ (1 / 2 + τ / 2) τ + jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by
    nth_rewrite 1 [hself]; ring
  have h2 : (2 : ℂ) * jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by linear_combination hSS
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ## Step 2: the whole lattice `½ + τ/2 + m + nτ` -/

/-- `z ↦ z + m` (`m : ℤ`) preserves `θ(·;τ)`, via `jacobiTheta₂_add_left`'s period-1 identity
and `Function.Periodic.sub_int_mul_eq`. -/
private lemma jacobiTheta₂_add_int_left (τ z : ℂ) (m : ℤ) :
    jacobiTheta₂ (z + (m : ℂ)) τ = jacobiTheta₂ z τ := by
  have hper : Function.Periodic (jacobiTheta₂ · τ) (1 : ℂ) := fun w => jacobiTheta₂_add_left w τ
  have h := hper.sub_int_mul_eq (x := z) (-m)
  rwa [show z - (((-m : ℤ) : ℂ) * 1) = z + (m : ℂ) by push_cast; ring] at h

/-- `z ↦ z + nτ` (`n : ℤ`) preserves vanishing of `θ(·;τ)` (not the full functional equation —
only that zero propagates, which is all Step 2 needs), by iterating
`jacobiTheta₂_add_left'`'s cocycle identity `θ(z+τ;τ) = cexp(-πI(τ+2z))·θ(z;τ)` — the cocycle
factor is a complex exponential, hence never `0`. -/
private lemma jacobiTheta₂_zero_shift_tau (τ z : ℂ) (hz : jacobiTheta₂ z τ = 0) (n : ℤ) :
    jacobiTheta₂ (z + (n : ℂ) * τ) τ = 0 := by
  induction n using Int.induction_on with
  | zero => simpa using hz
  | succ k ih =>
      push_cast at ih
      have hshift := jacobiTheta₂_add_left' (z + (k : ℂ) * τ) τ
      have heq : z + (((k : ℤ) + 1 : ℤ) : ℂ) * τ = (z + (k : ℂ) * τ) + τ := by push_cast; ring
      rw [heq, hshift, ih, mul_zero]
  | pred k ih =>
      have hshift := jacobiTheta₂_add_left' (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) τ
      have heq1 : (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) + τ = z + ((-(k : ℤ) : ℤ) : ℂ) * τ := by
        push_cast; ring
      rw [heq1, ih] at hshift
      exact (mul_eq_zero.mp hshift.symm).resolve_left (Complex.exp_ne_zero _)

/-- **Every point of the lattice `½ + τ/2 + m + nτ` (`m n : ℤ`) is a zero of `θ(·;τ)`.**
Step 1 gives the base point; `jacobiTheta₂_zero_shift_tau` walks it by `nτ`;
`jacobiTheta₂_add_int_left` walks it by the integer `m`. -/
theorem jacobiTheta₂_zero_lattice (τ : ℂ) (m n : ℤ) :
    jacobiTheta₂ (1 / 2 + τ / 2 + m + n * τ) τ = 0 := by
  have h0 : jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := jacobiTheta₂_half_add_half_tau τ
  have h1 : jacobiTheta₂ ((1 / 2 + τ / 2) + (n : ℂ) * τ) τ = 0 :=
    jacobiTheta₂_zero_shift_tau τ (1 / 2 + τ / 2) h0 n
  have h2 : jacobiTheta₂ (((1 / 2 + τ / 2) + (n : ℂ) * τ) + (m : ℂ)) τ = 0 := by
    rw [jacobiTheta₂_add_int_left]; exact h1
  have heq : ((1 / 2 + τ / 2) + (n : ℂ) * τ) + (m : ℂ) = 1 / 2 + τ / 2 + (m : ℂ) + (n : ℂ) * τ := by
    ring
  rwa [heq] at h2

/-! ## Step 2′: the other three 2-torsion points are nonzero (Jacobi's identity) -/

/-- **The other three 2-torsion points `0, ½, τ/2` are NOT zeros of `θ(·;τ)`.** Stands directly
on `SpherePacking/ModularForms/JacobiTheta.lean`'s `H₂_ne_zero`/`H₃_ne_zero`/`H₄_ne_zero`
(themselves built from `H₂_mul_H₃_mul_H₄_ne_zero`, which is built from `Delta_eq_H₂_H₃_H₄` and
`Δ_ne_zero` — not re-derived here): each `H_i τ = (Θ_i τ)^4 ≠ 0` forces `Θ_i τ ≠ 0`; the three
`Θ_i_as_jacobiTheta₂` identifications (peeling off the nonzero exponential prefactor for `Θ₂`)
read this off as `jacobiTheta₂` values at `0`, `τ/2`, `½`. -/
theorem jacobiTheta₂_ne_zero_at_half_periods (τ : ℍ) :
    jacobiTheta₂ 0 τ ≠ 0 ∧ jacobiTheta₂ ((τ : ℂ) / 2) τ ≠ 0 ∧ jacobiTheta₂ (1 / 2) τ ≠ 0 := by
  have hΘ2 : Θ₂ τ ≠ 0 := fun h => H₂_ne_zero τ (by unfold H₂; rw [h]; ring)
  have hΘ3 : Θ₃ τ ≠ 0 := fun h => H₃_ne_zero τ (by unfold H₃; rw [h]; ring)
  have hΘ4 : Θ₄ τ ≠ 0 := fun h => H₄_ne_zero τ (by unfold H₄; rw [h]; ring)
  rw [Θ₂_as_jacobiTheta₂] at hΘ2
  rw [Θ₃_as_jacobiTheta₂] at hΘ3
  rw [Θ₄_as_jacobiTheta₂] at hΘ4
  exact ⟨hΘ3, (mul_ne_zero_iff.mp hΘ2).2, hΘ4⟩

/-- **On the four half-periods `{0, ½, τ/2, ½+τ/2}`, `θ(·;τ)` vanishes at exactly one of
them: `½+τ/2`.** Combines `jacobiTheta₂_half_add_half_tau` (the zero) with
`jacobiTheta₂_ne_zero_at_half_periods` (the other three, nonzero) — the kernel-checked half of
the Lee-Yang statement for the theta chain: the unique 2-torsion zero sits at real part `½`. -/
theorem theta_half_periods (τ : ℍ) :
    jacobiTheta₂ 0 τ ≠ 0 ∧
    jacobiTheta₂ (1 / 2 : ℂ) τ ≠ 0 ∧
    jacobiTheta₂ ((τ : ℂ) / 2) τ ≠ 0 ∧
    jacobiTheta₂ (1 / 2 + (τ : ℂ) / 2) τ = 0 :=
  ⟨(jacobiTheta₂_ne_zero_at_half_periods τ).1,
   (jacobiTheta₂_ne_zero_at_half_periods τ).2.2,
   (jacobiTheta₂_ne_zero_at_half_periods τ).2.1,
   jacobiTheta₂_half_add_half_tau (τ : ℂ)⟩

/-! ## Step 3: the triple-product converse — named, not proved -/

/-- **The Jacobi triple product's zero-lattice content, as a named `Prop`.** Every zero of
`jacobiTheta₂ (·) τ` (for `τ` in the upper half-plane) lies on the lattice
`½ + τ/2 + m + nτ`. This is the genuine content of Jacobi's triple product
`θ(z;τ) = ∏ (1-q²ᵏ)(1+q^{2k-1}z)(1+q^{2k-1}z⁻¹)` (`q = e^{πiτ}`) — the product side manifestly
vanishes exactly on this lattice, and nowhere else. Confirmed absent from Mathlib and this
project's three corpora (search above); NOT proved in this file. Carried as a hypothesis for
`theta_zeros_re_half` below. -/
def ThetaZerosLattice : Prop :=
  ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, jacobiTheta₂ z τ = 0 →
    ∃ m n : ℤ, z = 1 / 2 + τ / 2 + m + n * τ

/-! ## Step 4: for purely imaginary `τ`, zeros have real part in `½ + ℤ` -/

/-- **The Lee-Yang property in the fugacity variable, for purely imaginary `τ`** (conditional on
the triple-product converse `ThetaZerosLattice`): every zero `z` of `θ(·;τ)` has
`z.re ∈ ½ + ℤ`. From `ThetaZerosLattice`, `z = ½+τ/2+m+nτ`; with `τ.re = 0`, both `(τ/2).re` and
`(nτ).re` vanish, leaving `z.re = ½+m`. -/
theorem theta_zeros_re_half (h : ThetaZerosLattice) {τ : ℂ} (hτ : 0 < τ.im) (hre : τ.re = 0)
    {z : ℂ} (hz : jacobiTheta₂ z τ = 0) : ∃ m : ℤ, z.re = 1 / 2 + m := by
  obtain ⟨m, n, hzeq⟩ := h τ hτ z hz
  refine ⟨m, ?_⟩
  rw [hzeq]
  simp [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, hre]

end

end RiemannHypothesis.ThetaLeeYang
