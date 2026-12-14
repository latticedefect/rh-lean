import Vendor.Whole.Dec14.Exchange167.Exchange167
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy
import Mathlib.NumberTheory.Modular
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two CM corners: `j = 1728` and `j = 0` in the billiard, in Turok's family, in every Brandt trace

Tom, 2026-12-14: "Yes, build both". Two curves have extra automorphisms, `j = 1728` (`Z[i]`, `|Aut| = 4`) and `j = 0`
(`Z[ρ]`, `|Aut| = 6`). They are the two corners of Hartnoll–Yang's billiard (the fundamental domain of `Γ(1)`), the two
special members of Turok's family, the two classes of weight `w > 1` in every supersingular genus at `p ≡ 11 (mod 12)`,
and the `n = 1` elliptic terms of Eichler's trace formula for the Brandt matrices. This module proves what of that is
algebra and states the rest as cited.

## 1. The corners are the elliptic points (Mathlib's `ModularGroup`)

* `S_smul_I`, `ST_smul_ρ`, `S_order_two`, `ST_order_three`: `S i = i` and `S² = −1`, `S ≠ ±1` (order 2 in `PSL₂(ℤ)`);
  `(ST)ρ = ρ` and `(ST)³ = −1`, `ST, (ST)² ≠ ±1` (order 3). Mathlib's `ρ` is `e^{2πi/3}`; the thesis's `e^{iπ/3}` is
  `1 + ρ = Tρ` (`T_smul_ρ`), the same point of `X(1)`.
* `mem_stabI`, `mem_stabρ`, `stabI_card`, `stabρ_card`: the stabilizers in `SL₂(ℤ)` are `{±1, ±S}` and
  `{±1, ±ST, ±T⁻¹S}` (Mathlib's `stabilizer_I`, `stabilizer_ρ`), of orders 4 and 6: cone angles `π`, `2π/3`.
* `fd_fixed_point`, `elliptic_points`: in the closed fundamental domain only `i`, `ρ`, `1 + ρ` have a stabilizer bigger
  than `±1` (Mathlib's `stabilizer_of_ne`), so **every elliptic point of `PSL₂(ℤ)` is equivalent to `i` or `ρ`**;
  `smul_ρ_ne_I`: the two are not equivalent. So there are exactly two corners. *[proved]*
* `corner_weights`: `2w = |Stab|` at the tree's classes 0 (`w = 2`) and 11 (`w = 3`) of `RH.Exchange167`. That the
  supersingular `E` with `j = 1728` has `End ⊇ Z[i]` with `Aut = Z[i]^×` (and `j = 0`, `Z[ρ]^×`), so that the class
  weight is the corner's stabilizer order in `PSL₂(ℤ)`, is Deuring's, cited.
* `attractor_I`, `attractor_ρ`, `attractor_one_add_ρ`: the three corners are `RH.FabricEntropy.attractor (A, q)` at
  `(0, 1)`, `(−1, 1)`, `(1, 1)`, the attractors of the `n = 1` terms of Eichler's sum (§4).

## 2. Every supersingular genus at `p ≡ 11 (mod 12)` has both corners

* `card_eq_mass_add`: for weights in `{1, 2, 3}`, `h = Σ 1/w + ½#{w = 2} + ⅔#{w = 3}`.
* `class_number_formula`: with the Eichler mass `Σ 1/w = (p − 1)/12` and the census `(#{w = 2}, #{w = 3}) = (0, 0),
  (0, 1), (1, 0), (1, 1)` at `p ≡ 1, 5, 7, 11 (mod 12)` as **hypotheses**,
  `h = (p − 1)/12 + ¼(1 − (−4/p)) + ⅓(1 − (−3/p))` (Mathlib's Jacobi symbol, evaluated by `jacobi_neg_four_eq`,
  `jacobi_neg_three`); `class_number_closed`: `12h = p − 1, p + 7, p + 5, p + 13`; `class_number_eleven`: `12h = p + 13`.
  The ½ and ⅓ are the corners' orbifold weights `1/|Stab_{PSL₂(ℤ)}|`.
* `class_number_167`: at 167 the hypotheses are the tree's (`RH.Exchange167.eichler_mass_eq`, `w_census`): `h = 15`.
* Cited, not proved: the mass formula (Eichler), and the census (Deuring: `j = 1728` is supersingular iff
  `p ≡ 3 (mod 4)`, `j = 0` iff `p ≡ 2 (mod 3)`, these carry `w = 2, 3`, every other class `w = 1`). The receipt checks the
  formula and the census at all 428 primes `5 ≤ p < 3000`. That `p ≡ 11 (mod 12)` is also `ν₂ = ν₃ = 0` for `Γ₀(p)`
  (thesis l. 1205–1248) is cited.

## 3. The billiard and Turok's family

The thesis (Ch 4 l. 1275) says Turok's modulus equation `x = (1 + m)²/m`, `x = (3κ)²/(λr)`, gives
`j(x) = 256(x − 3)³/(x − 4)`, real for real `x`, and that the real family lies on the billiard's walls.

* `jLegendre_eq_jTurok`: Legendre's `j(λ) = 256(λ² − λ + 1)³/(λ²(λ − 1)²)` at `λ = m` **is** `256(x − 3)³/(x − 4)`;
  `legendreCurve_j`: it is Mathlib's `WeierstrassCurve.j` of `y² = x(x − 1)(x − m)` (`legendreCurve_isElliptic`).
* `turokX_neg_one`, `turokX_eq_three`, `turokX_one_add_ρ`, `turokX_eq_nine_halves`: `m = −1 ↦ x = 0`,
  `m = e^{±iπ/3} ↦ x = 3`, and `x = 9/2 ⟺ m ∈ {2, ½}`.
* `jTurok_values`, `jTurok_sub_1728` (`j − 1728 = 64x(2x − 9)²/(x − 4)`), `hasDerivAt_jTurok`
  (`dj/dx = 256(x − 3)²(2x − 9)/(x − 4)²`), and the walls: `wall_curvature` (`x < 0 ⇒ j > 1728`), `wall_arc`
  (`0 < x < 3 ⇒ 0 < j < 1728`), `wall_half` (`3 < x < 4 ⇒ j < 0`), `wall_far` (`x > 4 ⇒ j ≥ 1728`, equality only at
  `x = 9/2`), `jTurok_isMinOn` (the minimum 1728 on `x > 4` at `x = 9/2`), `jTurok_ofReal` (real for real `x`).
* **Cited, not proved** (Mathlib has no `j`-function on `ℍ`): that `j(τ)` is real exactly on the walls `Re τ = 0`,
  `|τ| = 1`, `Re τ = ½` of the billiard, taking `[1728, ∞)`, `[0, 1728]`, `(−∞, 0]` there, so the sign table above
  places each real `x` on a wall; and that `τ = iK'(m)/K(m)` has `λ(τ) = m`, so `j(τ) = jLegendre m`. The receipt
  checks both numerically (50 digits). Hartnoll–Yang's `β` variables (their eq. 3) are not formalised.
* **A convention, found here.** The thesis's formula is the `j` of the period ratio `τ = iK'/K`, the torus
  `ℂ/⟨2K, 2iK'⟩` on which `sn²` (so `a² = α² sn²`) lives. `sn` itself has periods `4K, 2iK'`; its torus is Turok's
  `y² = (1 − x²)(1 − mx²)`. In the chart `u = 1/x`, `v = y/x²` (`turok_chart`) that quartic is birational to `snCurve m`
  (`quartic_to_snCurve`, `snCurve_to_quartic`, `quartic_snCurve_inverse`), whose `j` is
  `16(m² + 14m + 1)³/(m(m − 1)⁴) = 16(x + 12)³/(x − 4)²` (`snCurve_j`, `jSn_turokX`); `(u, v) ↦ (u², uv)` maps it
  2-to-1 onto Legendre's curve (`quartic_to_legendre`). At `x = 0` both are 1728, but at `x = 3` `sn`'s torus has
  `j = 54000` (discriminant `−12`), not 0, and its `j = 0` point is `x = −12` (`jSn_values`, `jSn_sub_1728`). So
  "Turok's `x = 3` universe is the `j = 0` corner" holds for `τ = iK'/K`, not for the torus of `sn`.

## 4. The Brandt traces are class-number sums

Eichler's trace formula (Gross, *Heights and special values of L-series*, 1987, §1; Pizer, *An algorithm for computing
modular forms on Γ₀(N)*, 1980): `Tr B(n) = Σ_{s ∈ ℤ, s² ≤ 4n} H_p(4n − s²)`, `H_p(0) = (p − 1)/24`, and for `D > 0`
`H_p(D) = Σ_{−D = f²(−e)} h(−e)/u(−e) · (1 − {−e, p})/2` (`u = |O^×|/2`; weight 1 if `p` is inert in the order, ½ if
ramified, 0 if split or if `p` divides the order's conductor). Here: `hurwitz167`, `eichlerSum` (`traceRange` lists each
`s` with `s² ≤ 4n` once: `mem_traceRange`, `nodup_traceRange`), `legendre167` (= Mathlib's `legendreSym 167`,
`legendre167_eq`).

* `brandt_traces`, `eichler_sums`, `trace_formula`: `Tr B(n) = Σ_s H(4n − s²)` at 167 for `n = 1, 2, 3, 4, 6, 8, 9, 12`
  (`15, 4, 6, 20, 4, 18, 27, 30`), with `B(4) = B₂² − 2`, `B(6) = B₂B₃`, `B(8) = B₂³ − 4B₂`, `B(9) = B₃² − 3`,
  `B(12) = B₃B(4)` built from the tree's `B167`, `B3_167`; `eichler_sums` also gives `n = 5, 7, 10, 11`
  (`8, 14, 16, 12`, Sage's traces; the tree has no `B₅, B₇`).
* `hurwitz_values`, `split_167`, `eichler_two_terms`: `Tr B₂ = H(8) + 2H(7) + 2H(4) = 1 + 2 + 1`; the zero terms
  (`D = 15, 20, 23`) are where 167 splits.
* `eichler_one_corners`, `eichler_one_eq_class_number_formula`: **at `n = 1` the trace formula is the class-number
  formula**: `15 = 2H(0) + 2H(3) + H(4)`, `2H(0) = Σ 1/w = 83/6` (the identity term), `H(4) = 1/w₀ = ½` (`s = 0`,
  `j = 1728`), `H(3) = 1/w₁₁ = ⅓` (`s = ±1`, `j = 0`): Turok's two cosmologies are the two summands with extra
  automorphisms (thesis l. 1405).
* `eichler_term_attractor`: each term `(s, n)`, `s² < 4n`, is the CM point `RH.FabricEntropy.attractor s n`, the root in
  `ℍ` of `z² − sz + n`, of discriminant `−(4n − s²)`.
* **Cited**: the trace formula itself (proved here only as identities at 167); the class numbers `h(−e)`
  (`classNumber`, Sage, receipt); the Hecke recursions defining `B4 … B12` (Sage's `hecke_matrix(n)`, receipt).
* **The BPS reading is not proved.** The thesis (l. 1403) reads `H_p` through Moore's attractor count `N(D) = h(D)`
  ("every Brandt trace is a sum over BPS attractor configurations"). Moore's count holds for primitive charge lattices
  of a stated `K3 × T²` compactification, and Ch 4's own scope note (l. 4743–4869) says no charge vector, prepotential or
  Killing spinor has been constructed for a cell, and a supersingular `j` mod 167 is not by itself a complex CM modulus of
  a Moore attractor: the BPS language is "a disciplined comparison, not a derived identification". Here only the algebra
  is proved: each term is a class number of a CM order, and its CM point is `RH.FabricEntropy`'s attractor.

## 5. The Atkin–Lehner mirror (thesis §4.5.6, l. 9713–9745)

* `mirror`: `W167` (the permutation matrix of the tree's `frob167`) has `W² = 1`, `WB₂ = B₂W`, `WB₃ = B₃W`, `Tr W = 11`,
  so `15 = 13 (W = +1) + 2 (W = −1)`, the thesis's split, proved fresh (the thesis cites older Lean for `W² = I`). That
  `W167` is Sage's `hecke_matrix(167)`, Gross's `B(p)`, the Atkin–Lehner involution, is checked in the receipt (post hoc).
* **No theorem-level join with `RH.HorizonHecke`'s `s ↦ 1 − s`.** `hecke_exchange` swaps the two Satake roots at one
  prime `q ∤ 167` (`ρ ↦ 1/(qρ)` at fixed `λ`, the small and large hole); `W₁₆₇` is the sign at the level of the global
  functional equation `Λ(s) = ±Λ(2 − s)`. Both are "`s ↔ 1 − s`" signs, but they are different involutions, and no
  theorem here identifies them.

Sources: new-physics `thesis_final` Chapter 4 (`04_substrate/chapter.md`), l. 1133–1405 (the corners l. 1139–1150, the
elliptic table l. 1187–1200, the walls l. 1263–1310, the trace formula l. 1386–1406), l. 4743–4869 (the scope of the
BPS comparison), l. 9713–9745 (the black mirror). On `RH.Exchange167`, `RH.FabricEntropy`, the tree's `B167`, `B3_167`,
`frob167`, and Mathlib, rh-lean's pin. Receipt `compute/receipts/2026-12-14_cm_corners`.
-/

set_option autoImplicit false

namespace RH.CMCorners

open Matrix
open scoped MatrixGroups

/-! ## 1. The two corners of the fundamental domain -/

section Corners

open ModularGroup UpperHalfPlane
open scoped Modular

/-- `S` fixes `i`. -/
theorem S_smul_I : S • I = I := stabilizer_I.2 (by simp)

/-- `ST` fixes `ρ = e^{2πi/3}`. -/
theorem ST_smul_ρ : (S * T) • ρ = ρ := stabilizer_ρ.2 (by simp)

/-- **`S` has order 2 in `PSL₂(ℤ)`**: `S ≠ ±1`, `S² = −1`. -/
theorem S_order_two : S ≠ 1 ∧ S ≠ -1 ∧ S ^ 2 = -1 := by decide

/-- **`ST` has order 3 in `PSL₂(ℤ)`**: `ST, (ST)² ≠ ±1`, `(ST)³ = −1`. -/
theorem ST_order_three :
    S * T ≠ 1 ∧ S * T ≠ -1 ∧ (S * T) ^ 2 ≠ 1 ∧ (S * T) ^ 2 ≠ -1 ∧ (S * T) ^ 3 = -1 := by decide

/-- The stabilizer of `i` in `SL₂(ℤ)` (Mathlib's `ModularGroup.stabilizer_I`). -/
def stabI : Finset SL(2, ℤ) := {1, -1, S, -S}

/-- The stabilizer of `ρ` in `SL₂(ℤ)` (Mathlib's `ModularGroup.stabilizer_ρ`). -/
def stabρ : Finset SL(2, ℤ) := {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)}

theorem mem_stabI {g : SL(2, ℤ)} : g • I = I ↔ g ∈ stabI := stabilizer_I

theorem mem_stabρ {g : SL(2, ℤ)} : g • ρ = ρ ↔ g ∈ stabρ := stabilizer_ρ

/-- `|Stab(i)| = 4`: order 2 in `PSL₂(ℤ)`, the cone angle `π`. -/
theorem stabI_card : stabI.card = 4 := by decide

/-- `|Stab(ρ)| = 6`: order 3 in `PSL₂(ℤ)`, the cone angle `2π/3`. -/
theorem stabρ_card : stabρ.card = 6 := by decide

/-- **In the closed fundamental domain only `i`, `ρ` and `1 + ρ` have a stabilizer bigger than `±1`** (Mathlib's
`ModularGroup.stabilizer_of_ne`). -/
theorem fd_fixed_point {z : ℍ} {g : SL(2, ℤ)} (hz : z ∈ 𝒟) (hg : g • z = z) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    z = I ∨ z = ρ ∨ z = (1 : ℝ) +ᵥ ρ := by
  by_contra h
  push Not at h
  rcases stabilizer_of_ne hz hg h.1 h.2.1 h.2.2 with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- `1 + ρ = T ρ`: the two lower corners of `𝒟` are one point of `X(1)`. -/
theorem T_smul_ρ : T • ρ = (1 : ℝ) +ᵥ ρ := modular_T_smul ρ

/-- **Every elliptic point of `PSL₂(ℤ)` is equivalent to `i` or to `ρ`.** -/
theorem elliptic_points (z : ℍ) (g : SL(2, ℤ)) (hg : g • z = z) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ∃ γ : SL(2, ℤ), γ • z = I ∨ γ • z = ρ := by
  obtain ⟨γ, hγ⟩ := exists_smul_mem_fd z
  have hfix : (γ * g * γ⁻¹) • (γ • z) = γ • z := by
    rw [← smul_smul, ← smul_smul, inv_smul_smul, hg]
  have hne1 : γ * g * γ⁻¹ ≠ 1 := by
    intro h
    apply h1
    have h' := congrArg (fun x => γ⁻¹ * x * γ) h
    simpa [mul_assoc] using h'
  have hne2 : γ * g * γ⁻¹ ≠ -1 := by
    intro h
    apply h2
    have h' := congrArg (fun x => γ⁻¹ * x * γ) h
    simpa [mul_assoc] using h'
  rcases fd_fixed_point hγ hfix hne1 hne2 with h | h | h
  · exact ⟨γ, Or.inl h⟩
  · exact ⟨γ, Or.inr h⟩
  · refine ⟨T⁻¹ * γ, Or.inr ?_⟩
    rw [← smul_smul, h, ← T_smul_ρ, inv_smul_smul]

/-- **The two corners are different points of `X(1)`**: no `g` takes `ρ` to `i` (their stabilizers have orders 6 and 4,
and conjugation by `g` would embed the first in the second). -/
theorem smul_ρ_ne_I (g : SL(2, ℤ)) : g • ρ ≠ I := by
  intro h
  have hmaps : Set.MapsTo (fun x => g * x * g⁻¹) (stabρ : Set SL(2, ℤ)) (stabI : Set SL(2, ℤ)) := by
    intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    rw [← mem_stabI, ← smul_smul, ← smul_smul, ← h, inv_smul_smul, mem_stabρ.2 hx]
  have hinj : Set.InjOn (fun x => g * x * g⁻¹) (stabρ : Set SL(2, ℤ)) := by
    intro x _ y _ hxy
    simpa using hxy
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [stabρ_card, stabI_card] at hle
  omega

/-- **The corners' orbifold weights are the tree's class weights**: `2w = |Stab|` at `j = 1728` (class 0, `w = 2`) and
`j = 0` (class 11, `w = 3`) of `RH.Exchange167`. -/
theorem corner_weights :
    2 * RH.Exchange167.w 0 = (stabI.card : ℤ) ∧ 2 * RH.Exchange167.w 11 = (stabρ.card : ℤ) := by
  rw [stabI_card, stabρ_card]
  decide

/-! ### The corners are the attractor points of the `n = 1` terms (`RH.FabricEntropy.attractor`) -/

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The attractor of `(A, q) = (0, 1)` is `i`. -/
theorem attractor_I : RH.FabricEntropy.attractor 0 1 = (I : ℂ) := by
  apply Complex.ext <;> simp [RH.FabricEntropy.attractor, coe_I, sqrt_four]

/-- The attractor of `(A, q) = (−1, 1)` is `ρ`. -/
theorem attractor_ρ : RH.FabricEntropy.attractor (-1) 1 = (ρ : ℂ) := by
  apply Complex.ext <;> norm_num [RH.FabricEntropy.attractor, ρ]

/-- The attractor of `(A, q) = (1, 1)` is `1 + ρ`. -/
theorem attractor_one_add_ρ : RH.FabricEntropy.attractor 1 1 = (((1 : ℝ) +ᵥ ρ : ℍ) : ℂ) := by
  rw [coe_vadd]
  apply Complex.ext <;> norm_num [RH.FabricEntropy.attractor, ρ]

end Corners

/-! ## 2. Every supersingular genus at `p ≡ 11 (mod 12)` has both corners -/

section ClassNumber

/-- For weights in `{1, 2, 3}`: `h = Σ 1/w + ½ #{w = 2} + ⅔ #{w = 3}`. -/
theorem card_eq_mass_add {ι : Type*} [Fintype ι] (w : ι → ℤ) (hw : ∀ i, w i = 1 ∨ w i = 2 ∨ w i = 3) :
    (Fintype.card ι : ℚ) = ∑ i, (1 : ℚ) / w i + 1 / 2 * (Finset.univ.filter fun i => w i = 2).card +
      2 / 3 * (Finset.univ.filter fun i => w i = 3).card := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [show (Fintype.card ι : ℚ) = ∑ _i : ι, (1 : ℚ) by simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hw i with h | h | h <;> simp [h] <;> norm_num

/-- A prime `p > 3` is `1, 5, 7` or `11` mod 12. -/
theorem prime_mod_twelve {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h
    omega
  have h3' : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    omega
  omega

/-- `(−4/p) = (−1/p)` for odd `p`. -/
theorem jacobi_neg_four {p : ℕ} (hp : Odd p) : jacobiSym (-4) p = jacobiSym (-1) p := by
  rw [show (-4 : ℤ) = -1 * 2 ^ 2 by norm_num, jacobiSym.mul_left, jacobiSym.sq_one', mul_one]
  show Int.gcd ((2 : ℕ) : ℤ) (p : ℤ) = 1
  rw [Int.gcd_natCast_natCast]
  exact Nat.coprime_two_left.mpr hp

/-- `(−4/p)` by `p mod 4`. -/
theorem jacobi_neg_four_eq {p : ℕ} (hp : Odd p) : jacobiSym (-4) p = if p % 4 = 1 then 1 else -1 := by
  rw [jacobi_neg_four hp, jacobiSym.at_neg_one hp]
  have : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp with ⟨k, rfl⟩
    omega
  rcases this with h | h
  · rw [if_pos h, ZMod.χ₄_nat_one_mod_four h]
  · rw [if_neg (by omega), ZMod.χ₄_nat_three_mod_four h]

/-- `(−3/p)` depends only on `p mod 12`. -/
theorem jacobi_neg_three {p : ℕ} (hp : Odd p) : jacobiSym (-3) p = jacobiSym (-3) (p % 12) := by
  simpa using jacobiSym.mod_right (-3) hp

/-- The census of the weights in each residue class mod 12: `(#{w = 2}, #{w = 3})`. That it is the census of the
supersingular genus (one class of `w = 2` iff `j = 1728` is supersingular iff `p ≡ 3 (mod 4)`; one of `w = 3` iff `j = 0`
is supersingular iff `p ≡ 2 (mod 3)`) is Deuring's and Eichler's, cited. -/
def census (r : ℕ) : ℕ × ℕ := if r = 1 then (0, 0) else if r = 5 then (0, 1) else if r = 7 then (1, 0) else (1, 1)

/-- **The class-number formula**: from the Eichler mass `Σ 1/w = (p − 1)/12` and the census (both hypotheses),
`h = (p − 1)/12 + ¼(1 − (−4/p)) + ⅓(1 − (−3/p))`. -/
theorem class_number_formula {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (w : ι → ℤ)
    (hw : ∀ i, w i = 1 ∨ w i = 2 ∨ w i = 3) (hmass : ∑ i, (1 : ℚ) / w i = ((p : ℚ) - 1) / 12)
    (hcensus : ((Finset.univ.filter fun i => w i = 2).card, (Finset.univ.filter fun i => w i = 3).card) =
      census (p % 12)) :
    (Fintype.card ι : ℚ) = ((p : ℚ) - 1) / 12 + (1 - jacobiSym (-4) p) / 4 + (1 - jacobiSym (-3) p) / 3 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [card_eq_mass_add w hw, hmass, jacobi_neg_four_eq hodd, jacobi_neg_three hodd]
  rcases prime_mod_twelve hp h3 with h | h | h | h <;>
  · rw [h] at hcensus
    simp only [census, Prod.mk.injEq, ↓reduceIte, Nat.reduceEqDiff] at hcensus
    rw [hcensus.1, hcensus.2, h]
    split_ifs with h4 <;> first | omega | norm_num

/-- The shift `12h − p` in each residue class: `−1, 7, 5, 13` at `p ≡ 1, 5, 7, 11 (mod 12)`. -/
def censusShift (r : ℕ) : ℤ := if r = 1 then -1 else if r = 5 then 7 else if r = 7 then 5 else 13

/-- **The closed forms**: `h = (p − 1)/12, (p + 7)/12, (p + 5)/12, (p + 13)/12` at `p ≡ 1, 5, 7, 11 (mod 12)`. -/
theorem class_number_closed {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (w : ι → ℤ)
    (hw : ∀ i, w i = 1 ∨ w i = 2 ∨ w i = 3) (hmass : ∑ i, (1 : ℚ) / w i = ((p : ℚ) - 1) / 12)
    (hcensus : ((Finset.univ.filter fun i => w i = 2).card, (Finset.univ.filter fun i => w i = 3).card) =
      census (p % 12)) :
    (12 * Fintype.card ι : ℤ) = p + censusShift (p % 12) := by
  have h := class_number_formula hp h3 w hw hmass hcensus
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [jacobi_neg_four_eq hodd, jacobi_neg_three hodd] at h
  have hq : (12 * Fintype.card ι : ℚ) = p + censusShift (p % 12) := by
    rw [h]
    rcases prime_mod_twelve hp h3 with h12 | h12 | h12 | h12 <;>
    · simp only [h12, censusShift]
      split_ifs with h4 <;> first | omega | (norm_num; ring)
  exact_mod_cast hq

/-- **At `p ≡ 11 (mod 12)`: `h = (p + 13)/12`**, both corners present (one class of `w = 2`, one of `w = 3`). -/
theorem class_number_eleven {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime) (h11 : p % 12 = 11) (w : ι → ℤ)
    (hw : ∀ i, w i = 1 ∨ w i = 2 ∨ w i = 3) (hmass : ∑ i, (1 : ℚ) / w i = ((p : ℚ) - 1) / 12)
    (hcensus : ((Finset.univ.filter fun i => w i = 2).card, (Finset.univ.filter fun i => w i = 3).card) =
      census (p % 12)) :
    12 * Fintype.card ι = p + 13 := by
  have h := class_number_closed hp (by omega) w hw hmass hcensus
  rw [h11] at h
  have h' : (12 * Fintype.card ι : ℤ) = ((p + 13 : ℕ) : ℤ) := by rw [h]; simp [censusShift]
  exact_mod_cast h'

/-- **The formula at 167 from the tree's data**: `RH.Exchange167`'s weights, mass and census give
`15 = 83/6 + ½ + ⅔`. -/
theorem class_number_167 :
    (Fintype.card (Fin 15) : ℚ) = ((167 : ℚ) - 1) / 12 + (1 - jacobiSym (-4) 167) / 4 + (1 - jacobiSym (-3) 167) / 3 ∧
      12 * Fintype.card (Fin 15) = 167 + 13 := by
  have hw : ∀ i, RH.Exchange167.w i = 1 ∨ RH.Exchange167.w i = 2 ∨ RH.Exchange167.w i = 3 := by decide +kernel
  obtain ⟨-, -, -, h2, h3⟩ := RH.Exchange167.w_census
  refine ⟨class_number_formula (by norm_num) (by norm_num) _ hw ?_ ?_, by norm_num⟩
  · exact_mod_cast RH.Exchange167.eichler_mass_eq
  · rw [h2, h3]; rfl

theorem jacobi_values_167 : jacobiSym (-4) 167 = -1 ∧ jacobiSym (-3) 167 = -1 := by
  constructor <;> norm_num

end ClassNumber

/-! ## 3. Hartnoll–Yang's billiard and Turok's family -/

section Turok

variable {K : Type*} [Field K]

/-- Turok's modulus `x = (1 + m)²/m` (the thesis's `x = (3κ)²/(λr)`). -/
def turokX (m : K) : K := (1 + m) ^ 2 / m

/-- Legendre's `j`: `256(m² − m + 1)³/(m²(m − 1)²)`. -/
def jLegendre (m : K) : K := 256 * (m ^ 2 - m + 1) ^ 3 / (m ^ 2 * (m - 1) ^ 2)

/-- The thesis's map (Ch 4 l. 1263): `j(x) = 256(x − 3)³/(x − 4)`. -/
def jTurok (x : K) : K := 256 * (x - 3) ^ 3 / (x - 4)

theorem turokX_sub_three {m : K} (hm0 : m ≠ 0) : turokX m - 3 = (m ^ 2 - m + 1) / m := by
  unfold turokX
  field_simp
  ring

theorem turokX_sub_four {m : K} (hm0 : m ≠ 0) : turokX m - 4 = (m - 1) ^ 2 / m := by
  unfold turokX
  field_simp
  ring

/-- **The thesis's formula, re-derived**: Legendre's `j` of `λ = m` is `256(x − 3)³/(x − 4)` at `x = (1 + m)²/m`. -/
theorem jLegendre_eq_jTurok {m : K} (hm0 : m ≠ 0) (hm1 : m ≠ 1) : jLegendre m = jTurok (turokX m) := by
  have h1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  unfold jTurok
  rw [turokX_sub_three hm0, turokX_sub_four hm0]
  unfold jLegendre
  field_simp

/-- Legendre's curve `y² = x(x − 1)(x − m)`. -/
def legendreCurve (m : K) : WeierstrassCurve K := { a₁ := 0, a₂ := -(1 + m), a₃ := 0, a₄ := m, a₆ := 0 }

theorem legendreCurve_equation (m x y : K) :
    (legendreCurve m).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - m) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [legendreCurve]
  constructor <;> intro h <;> linear_combination h

theorem legendreCurve_Δ (m : K) : (legendreCurve m).Δ = 16 * m ^ 2 * (m - 1) ^ 2 := by
  simp only [legendreCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem legendreCurve_c₄ (m : K) : (legendreCurve m).c₄ = 16 * (m ^ 2 - m + 1) := by
  simp only [legendreCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- Legendre's curve is elliptic for `m ≠ 0, 1` away from characteristic 2. -/
theorem legendreCurve_isElliptic {m : K} (h2 : (2 : K) ≠ 0) (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    (legendreCurve m).IsElliptic := by
  refine ⟨?_⟩
  rw [legendreCurve_Δ]
  have h1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num]
    exact pow_ne_zero _ h2
  exact (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hm0)) (pow_ne_zero _ h1)).isUnit

/-- **Mathlib's `j` of Legendre's curve is `jLegendre`.** -/
theorem legendreCurve_j {m : K} [(legendreCurve m).IsElliptic] : (legendreCurve m).j = jLegendre m := by
  have hΔ : (legendreCurve m).Δ ≠ 0 := (WeierstrassCurve.isUnit_Δ (W := legendreCurve m)).ne_zero
  rw [legendreCurve_Δ] at hΔ
  have hm0 : m ≠ 0 := by rintro rfl; simp at hΔ
  have h1 : m - 1 ≠ 0 := by intro h; rw [h] at hΔ; simp at hΔ
  have h16 : (16 : K) ≠ 0 := by intro h; rw [h] at hΔ; simp at hΔ
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', legendreCurve_Δ, legendreCurve_c₄]
  unfold jLegendre
  field_simp
  ring

/-- `sn`'s own torus: the curve `Y² = X(X² + 2(1 + m)X + (1 − m)²)`. -/
def snCurve (m : K) : WeierstrassCurve K := { a₁ := 0, a₂ := 2 * (1 + m), a₃ := 0, a₄ := (1 - m) ^ 2, a₆ := 0 }

theorem snCurve_equation (m x y : K) :
    (snCurve m).toAffine.Equation x y ↔ y ^ 2 = x * (x ^ 2 + 2 * (1 + m) * x + (1 - m) ^ 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [snCurve]
  constructor <;> intro h <;> linear_combination h

theorem snCurve_Δ (m : K) : (snCurve m).Δ = 256 * m * (m - 1) ^ 4 := by
  simp only [snCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem snCurve_c₄ (m : K) : (snCurve m).c₄ = 16 * (m ^ 2 + 14 * m + 1) := by
  simp only [snCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- **Mathlib's `j` of `sn`'s torus**: `16(m² + 14m + 1)³/(m(m − 1)⁴)`. -/
theorem snCurve_j {m : K} [(snCurve m).IsElliptic] :
    (snCurve m).j = 16 * (m ^ 2 + 14 * m + 1) ^ 3 / (m * (m - 1) ^ 4) := by
  have hΔ : (snCurve m).Δ ≠ 0 := (WeierstrassCurve.isUnit_Δ (W := snCurve m)).ne_zero
  rw [snCurve_Δ] at hΔ
  have hm0 : m ≠ 0 := by rintro rfl; simp at hΔ
  have h1 : m - 1 ≠ 0 := by intro h; rw [h] at hΔ; simp at hΔ
  have h256 : (256 : K) ≠ 0 := by intro h; rw [h] at hΔ; simp at hΔ
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', snCurve_Δ, snCurve_c₄]
  field_simp
  ring

/-- Turok's `y² = (1 − x²)(1 − mx²)` in the chart `u = 1/x`, `v = y/x²`: `v² = (u² − 1)(u² − m)`. -/
theorem turok_chart {m x y : K} (hx : x ≠ 0) (h : y ^ 2 = (1 - x ^ 2) * (1 - m * x ^ 2)) :
    (y / x ^ 2) ^ 2 = ((1 / x) ^ 2 - 1) * ((1 / x) ^ 2 - m) := by
  field_simp
  linear_combination h

/-- **The quartic is `snCurve`**: `(u, v) ↦ (X, Y) = (2(u² + v) − (1 + m), 2uX)` maps `v² = (u² − 1)(u² − m)` to
`snCurve m`; `(X, Y) ↦ (Y/(2X), (X + 1 + m)/2 − (Y/(2X))²)` maps back, and the two maps are inverse (where `X ≠ 0`). -/
theorem quartic_to_snCurve {m u v : K} (h : v ^ 2 = (u ^ 2 - 1) * (u ^ 2 - m)) :
    (snCurve m).toAffine.Equation (2 * (u ^ 2 + v) - (1 + m)) (2 * u * (2 * (u ^ 2 + v) - (1 + m))) := by
  rw [snCurve_equation]
  linear_combination (4 + 4 * m - 8 * u ^ 2 - 8 * v) * h

theorem snCurve_to_quartic [CharZero K] {m X Y : K} (hX : X ≠ 0) (h : (snCurve m).toAffine.Equation X Y) :
    ((X + 1 + m) / 2 - (Y / (2 * X)) ^ 2) ^ 2 = ((Y / (2 * X)) ^ 2 - 1) * ((Y / (2 * X)) ^ 2 - m) := by
  rw [snCurve_equation] at h
  have hr : 4 * X * (Y / (2 * X)) ^ 2 = X ^ 2 + 2 * (1 + m) * X + (1 - m) ^ 2 := by
    have h' : 4 * X * (Y / (2 * X)) ^ 2 = Y ^ 2 / X := by field_simp; ring
    rw [h', h]
    field_simp
  linear_combination (-1 / 4 : K) * hr

theorem quartic_snCurve_inverse [CharZero K] {m u v X Y : K} :
    (X ≠ 0 → (2 * ((Y / (2 * X)) ^ 2 + ((X + 1 + m) / 2 - (Y / (2 * X)) ^ 2)) - (1 + m) = X ∧
      2 * (Y / (2 * X)) * (2 * ((Y / (2 * X)) ^ 2 + ((X + 1 + m) / 2 - (Y / (2 * X)) ^ 2)) - (1 + m)) = Y)) ∧
    (2 * (u ^ 2 + v) - (1 + m) ≠ 0 →
      2 * u * (2 * (u ^ 2 + v) - (1 + m)) / (2 * (2 * (u ^ 2 + v) - (1 + m))) = u ∧
      (2 * (u ^ 2 + v) - (1 + m) + 1 + m) / 2 -
        (2 * u * (2 * (u ^ 2 + v) - (1 + m)) / (2 * (2 * (u ^ 2 + v) - (1 + m)))) ^ 2 = v) := by
  refine ⟨fun hX => ⟨by field_simp; ring, by field_simp; ring⟩, fun hX => ?_⟩
  have hu : 2 * u * (2 * (u ^ 2 + v) - (1 + m)) / (2 * (2 * (u ^ 2 + v) - (1 + m))) = u := by
    field_simp
  refine ⟨hu, ?_⟩
  rw [hu]
  field_simp
  ring

/-- **`sn`'s torus covers Legendre's curve twice**: `(u, v) ↦ (u², uv)` maps the quartic to `legendreCurve m`, and
`(u, v)`, `(−u, −v)` (the half-period translation `z ↦ z + 2K` of `sn`, cited) have one image. -/
theorem quartic_to_legendre {m u v : K} (h : v ^ 2 = (u ^ 2 - 1) * (u ^ 2 - m)) :
    (legendreCurve m).toAffine.Equation (u ^ 2) (u * v) ∧ (-u) ^ 2 = u ^ 2 ∧ (-u) * (-v) = u * v := by
  refine ⟨?_, by ring, by ring⟩
  rw [legendreCurve_equation]
  linear_combination u ^ 2 * h

/-- The `j` of `sn`'s torus in Turok's `x`: `16(x + 12)³/(x − 4)²`. -/
def jSn (x : K) : K := 16 * (x + 12) ^ 3 / (x - 4) ^ 2

theorem jSn_turokX {m : K} (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    16 * (m ^ 2 + 14 * m + 1) ^ 3 / (m * (m - 1) ^ 4) = jSn (turokX m) := by
  have h1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have h12 : turokX m + 12 = (m ^ 2 + 14 * m + 1) / m := by unfold turokX; field_simp; ring
  unfold jSn
  rw [h12, turokX_sub_four hm0]
  field_simp

/-! ### The corners in `m` -/

/-- `m = −1` is `x = 0`. -/
theorem turokX_neg_one : turokX (-1 : K) = 0 := by simp [turokX]

/-- `m² − m + 1 = 0` (`m = e^{±iπ/3}`) is `x = 3`. -/
theorem turokX_eq_three {m : K} (hm0 : m ≠ 0) (h : m ^ 2 - m + 1 = 0) : turokX m = 3 := by
  have := turokX_sub_three hm0
  rw [h, zero_div, sub_eq_zero] at this
  exact this

/-- `m = 1 + ρ = e^{iπ/3}` is `x = 3`. -/
theorem turokX_one_add_ρ : turokX (1 + (UpperHalfPlane.ρ : ℂ)) = 3 := by
  apply turokX_eq_three
  · intro h
    have := congrArg Complex.re h
    simp [UpperHalfPlane.ρ] at this
    norm_num at this
  · linear_combination UpperHalfPlane.ρ_sq

/-- `x = 9/2` is `m = 2` or `m = 1/2` (the other two points of the `λ`-orbit of `−1`). -/
theorem turokX_eq_nine_halves {m : K} (h2 : (2 : K) ≠ 0) (hm0 : m ≠ 0) : turokX m = 9 / 2 ↔ m = 2 ∨ m = 1 / 2 := by
  unfold turokX
  rw [div_eq_div_iff hm0 h2]
  constructor
  · intro h
    have h' : (m - 2) * (2 * m - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact Or.inl (sub_eq_zero.1 h'')
    · right
      field_simp
      linear_combination h''
  · rintro (rfl | rfl)
    · ring
    · field_simp
      ring

/-! ### The walls, on the real line -/

theorem jTurok_values : jTurok (0 : ℝ) = 1728 ∧ jTurok (3 : ℝ) = 0 ∧ jTurok (9 / 2 : ℝ) = 1728 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [jTurok]

theorem jTurok_sub_1728 {x : ℝ} (hx : x ≠ 4) : jTurok x - 1728 = 64 * x * (2 * x - 9) ^ 2 / (x - 4) := by
  have h : x - 4 ≠ 0 := sub_ne_zero.mpr hx
  unfold jTurok
  field_simp
  ring

/-- **The derivative** (thesis l. 1291): `dj/dx = 256(x − 3)²(2x − 9)/(x − 4)²`. -/
theorem hasDerivAt_jTurok {x : ℝ} (hx : x ≠ 4) :
    HasDerivAt jTurok (256 * (x - 3) ^ 2 * (2 * x - 9) / (x - 4) ^ 2) x := by
  have h : x - 4 ≠ 0 := sub_ne_zero.mpr hx
  have hn : HasDerivAt (fun y : ℝ => 256 * (y - 3) ^ 3) (256 * (3 * (x - 3) ^ 2)) x := by
    have := ((hasDerivAt_id x).sub_const 3).pow 3
    simpa using this.const_mul 256
  have hd : HasDerivAt (fun y : ℝ => y - 4) 1 x := (hasDerivAt_id x).sub_const 4
  have := hn.div hd h
  have e : ((fun y : ℝ => 256 * (y - 3) ^ 3) / fun y : ℝ => y - 4) = jTurok := rfl
  rw [e] at this
  refine this.congr_deriv ?_
  ring

/-- **Re `τ = 0`, the curvature wall**: `x < 0` gives `j > 1728`. -/
theorem wall_curvature {x : ℝ} (hx : x < 0) : 1728 < jTurok x := by
  have h := jTurok_sub_1728 (show x ≠ 4 by linarith)
  have : 0 < 64 * x * (2 * x - 9) ^ 2 / (x - 4) := by
    apply div_pos_of_neg_of_neg _ (by linarith)
    have h9 : 2 * x - 9 < 0 := by linarith
    have : 0 < (2 * x - 9) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **`|τ| = 1`, the symmetry wall `β₂ = β₃`**: `0 < x < 3` gives `0 < j < 1728`. -/
theorem wall_arc {x : ℝ} (h0 : 0 < x) (h3 : x < 3) : 0 < jTurok x ∧ jTurok x < 1728 := by
  constructor
  · unfold jTurok
    apply div_pos_of_neg_of_neg _ (by linarith)
    have : (x - 3) ^ 3 < 0 := by
      have : x - 3 < 0 := by linarith
      nlinarith [sq_nonneg (x - 3), mul_pos (neg_pos.2 this) (sq_pos_of_neg this)]
    linarith
  · have h := jTurok_sub_1728 (show x ≠ 4 by linarith)
    have : 64 * x * (2 * x - 9) ^ 2 / (x - 4) < 0 := by
      apply div_neg_of_pos_of_neg _ (by linarith)
      have : 0 < (2 * x - 9) ^ 2 := by
        have : 2 * x - 9 ≠ 0 := by intro h; linarith
        positivity
      positivity
    linarith

/-- **Re `τ = ½`, the symmetry wall `β₁ = β₂`**: `3 < x < 4` gives `j < 0`. -/
theorem wall_half {x : ℝ} (h3 : 3 < x) (h4 : x < 4) : jTurok x < 0 := by
  unfold jTurok
  apply div_neg_of_pos_of_neg _ (by linarith)
  have : 0 < x - 3 := by linarith
  positivity

/-- **Re `τ = 0` again, `x > 4`**: `j ≥ 1728`, with equality only at `x = 9/2`, the second `D = −4` point. -/
theorem wall_far {x : ℝ} (h4 : 4 < x) : 1728 ≤ jTurok x ∧ (jTurok x = 1728 ↔ x = 9 / 2) := by
  have h := jTurok_sub_1728 (show x ≠ 4 by linarith)
  have hpos : 0 < x - 4 := by linarith
  constructor
  · have : 0 ≤ 64 * x * (2 * x - 9) ^ 2 / (x - 4) := by
      apply div_nonneg _ hpos.le
      have : 0 < x := by linarith
      positivity
    linarith
  · constructor
    · intro he
      have h0 : 64 * x * (2 * x - 9) ^ 2 / (x - 4) = 0 := by linarith
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · have hx : x ≠ 0 := by linarith
        have : (2 * x - 9) ^ 2 = 0 := by
          rcases mul_eq_zero.1 h0 with h1 | h1
          · exact absurd h1 (by positivity)
          · exact h1
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
        linarith
      · linarith
    · rintro rfl
      norm_num [jTurok]

/-- **The minimum on `x > 4` is `1728`, at `x = 9/2`** (thesis l. 1294). -/
theorem jTurok_isMinOn : IsMinOn (jTurok : ℝ → ℝ) (Set.Ioi 4) (9 / 2) := by
  rw [isMinOn_iff]
  intro x hx
  rw [(jTurok_values).2.2]
  exact (wall_far (Set.mem_Ioi.1 hx)).1

/-- **Real for real `x`**: the complex map at a real point is the real map. -/
theorem jTurok_ofReal (x : ℝ) : ((jTurok x : ℝ) : ℂ) = jTurok (x : ℂ) := by
  simp [jTurok]

/-- `sn`'s own torus has its own walls: `j − 1728 = 16x(x − 36)²/(x − 4)²`, `j = 0` at `x = −12`, and at `x = 3` it is
`54000` (discriminant `−12`), not `0`; at `x = 9/2` it is `287496 = 66³` (discriminant `−16`). -/
theorem jSn_values : jSn (0 : ℝ) = 1728 ∧ jSn (3 : ℝ) = 54000 ∧ jSn (9 / 2 : ℝ) = 287496 ∧ jSn (-12 : ℝ) = 0 ∧
    jSn (36 : ℝ) = 1728 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [jSn]

theorem jSn_sub_1728 {x : ℝ} (hx : x ≠ 4) : jSn x - 1728 = 16 * x * (x - 36) ^ 2 / (x - 4) ^ 2 := by
  have h : x - 4 ≠ 0 := sub_ne_zero.mpr hx
  unfold jSn
  field_simp
  ring

end Turok

/-! ## 4. The Brandt traces are class-number sums: Eichler's trace formula at 167 -/

section Eichler

open RH.Thesis.Framework.Brandt (B167 B3_167)

/-- `h(−e)`, the class number of the imaginary quadratic order of discriminant `−e`, for the 24 orders with
`3 ≤ e ≤ 48`. **Cited data**: Sage 10.9, `len(BinaryQF_reduced_representatives(-e, primitive_only=True))`, receipt
`compute/receipts/2026-12-14_cm_corners` (the same values are in Cohen's and LMFDB's tables). Only these are used below
(`n ≤ 12`); the value `0` elsewhere is a placeholder, not a class number. -/
def classNumber : ℕ → ℕ
  | 3 => 1 | 4 => 1 | 7 => 1 | 8 => 1 | 11 => 1 | 12 => 1 | 15 => 2 | 16 => 1 | 19 => 1 | 20 => 2 | 23 => 3
  | 24 => 2 | 27 => 1 | 28 => 1 | 31 => 3 | 32 => 2 | 35 => 2 | 36 => 2 | 39 => 4 | 40 => 2 | 43 => 1 | 44 => 3
  | 47 => 5 | 48 => 2 | _ => 0

/-- `u(−e) = |O^×|/2`: 3 for `Z[ρ]` (`e = 3`, the `j = 0` corner), 2 for `Z[i]` (`e = 4`, the `j = 1728` corner), 1
otherwise. -/
def unitIndex (e : ℕ) : ℕ := if e = 3 then 3 else if e = 4 then 2 else 1

/-- The Legendre symbol `(d/167)` by Euler's criterion, computably. -/
def legendre167 (d : ℤ) : ℤ := if (d : ZMod 167) = 0 then 0 else if (d : ZMod 167) ^ 83 = 1 then 1 else -1

/-- `legendre167` is Mathlib's Legendre symbol. -/
theorem legendre167_eq (d : ℤ) : legendre167 d = legendreSym 167 d := by
  have hne : (-1 : ZMod 167) ≠ 1 := by decide
  have : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  unfold legendre167
  by_cases h0 : (d : ZMod 167) = 0
  · rw [if_pos h0, (legendreSym.eq_zero_iff 167 d).2 h0]
  · rw [if_neg h0]
    have he : ((legendreSym 167 d : ℤ) : ZMod 167) = (d : ZMod 167) ^ 83 := legendreSym.eq_pow 167 d
    rcases legendreSym.eq_one_or_neg_one 167 h0 with h | h <;> rw [h] at he ⊢ <;> push_cast at he
    · rw [if_pos he.symm]
    · rw [if_neg fun h1 => hne (he.trans h1)]

/-- Eichler's symbol at 167 of the order of discriminant `−e`: the Legendre symbol, or `1` when 167 divides the
order's conductor (`167² ∣ e`). -/
def eichler167 (e : ℕ) : ℤ := if 167 ^ 2 ∣ e then 1 else legendre167 (-(e : ℤ))

/-- The orders containing a root of discriminant `−D`: `e = D/f²` with `−e ≡ 0, 1 (mod 4)`. -/
def ordersOf (D : ℕ) : List ℕ :=
  ((List.range (D + 1)).filter fun f => 0 < f ∧ f * f ∣ D ∧ ((D / (f * f)) % 4 = 0 ∨ (D / (f * f)) % 4 = 3)).map
    fun f => D / (f * f)

/-- **Gross's modified Hurwitz class number at 167**: `H(0) = (167 − 1)/24`, and for `D > 0`
`H(D) = Σ_{−D = f²(−e)} h(−e)/u(−e) · (1 − {−e, 167})/2`: each order weighted 1 if 167 is inert in it, ½ if ramified,
0 if split or dividing the conductor. -/
def hurwitz167 (D : ℕ) : ℚ :=
  if D = 0 then (167 - 1) / 24
  else ((ordersOf D).map fun e => (classNumber e : ℚ) / unitIndex e * (1 - eichler167 e) / 2).sum

/-- The integers `s` with `s² ≤ 4n`, listed from `−2n` up (`mem_traceRange`, `nodup_traceRange`). -/
def traceRange (n : ℕ) : List ℤ :=
  (List.map (fun i : ℕ => (i : ℤ) - 2 * (n : ℤ)) (List.range (4 * n + 1))).filter fun s => s ^ 2 ≤ 4 * (n : ℤ)

theorem mem_traceRange {n : ℕ} {s : ℤ} : s ∈ traceRange n ↔ s ^ 2 ≤ 4 * (n : ℤ) := by
  unfold traceRange
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    have h1 : s ≤ 2 * n := by nlinarith
    have h2 : -(2 * (n : ℤ)) ≤ s := by nlinarith
    refine ⟨⟨(s + 2 * n).toNat, ?_, ?_⟩, h⟩
    · omega
    · rw [Int.toNat_of_nonneg (by omega)]
      ring

theorem nodup_traceRange (n : ℕ) : (traceRange n).Nodup := by
  refine List.Nodup.filter _ (List.Nodup.map (fun a b hab => ?_) (List.nodup_range))
  have : (a : ℤ) = b := by linarith [hab]
  exact_mod_cast this

/-- **Eichler's sum** `Σ_{s ∈ ℤ, s² ≤ 4n} H(4n − s²)`. -/
def eichlerSum (n : ℕ) : ℚ := ((traceRange n).map fun s => hurwitz167 (4 * (n : ℤ) - s ^ 2).toNat).sum

/-- `B(4) = B(2)² − 2` (Hecke's recursion, cited; Sage's `hecke_matrix(4)`, receipt). -/
def B4 : Matrix (Fin 15) (Fin 15) ℤ := B167 ^ 2 - 2 • 1

/-- `B(6) = B(2)B(3)`. -/
def B6 : Matrix (Fin 15) (Fin 15) ℤ := B167 * B3_167

/-- `B(8) = B(2)³ − 4B(2)`. -/
def B8 : Matrix (Fin 15) (Fin 15) ℤ := B167 ^ 3 - 4 • B167

/-- `B(9) = B(3)² − 3`. -/
def B9 : Matrix (Fin 15) (Fin 15) ℤ := B3_167 ^ 2 - 3 • 1

/-- `B(12) = B(3)B(4)`. -/
def B12 : Matrix (Fin 15) (Fin 15) ℤ := B3_167 * B4

/-- The traces of the tree's Brandt matrices. -/
theorem brandt_traces :
    (1 : Matrix (Fin 15) (Fin 15) ℤ).trace = 15 ∧ B167.trace = 4 ∧ B3_167.trace = 6 ∧ B4.trace = 20 ∧
      B6.trace = 4 ∧ B8.trace = 18 ∧ B9.trace = 27 ∧ B12.trace = 30 := by
  decide +kernel

/-- Eichler's sums at 167, `n = 1, …, 12` (Sage's traces: `15, 4, 6, 20, 8, 4, 14, 18, 27, 16, 12, 30`). -/
theorem eichler_sums :
    eichlerSum 1 = 15 ∧ eichlerSum 2 = 4 ∧ eichlerSum 3 = 6 ∧ eichlerSum 4 = 20 ∧ eichlerSum 5 = 8 ∧
      eichlerSum 6 = 4 ∧ eichlerSum 7 = 14 ∧ eichlerSum 8 = 18 ∧ eichlerSum 9 = 27 ∧ eichlerSum 10 = 16 ∧
      eichlerSum 11 = 12 ∧ eichlerSum 12 = 30 := by
  decide +kernel

/-- **Eichler's trace formula at 167**, for every `B(n)` the tree has: `Tr B(n) = Σ_{s² ≤ 4n} H(4n − s²)` at
`n = 1, 2, 3, 4, 6, 8, 9, 12`. -/
theorem trace_formula :
    ((1 : Matrix (Fin 15) (Fin 15) ℤ).trace : ℚ) = eichlerSum 1 ∧ (B167.trace : ℚ) = eichlerSum 2 ∧
      (B3_167.trace : ℚ) = eichlerSum 3 ∧ (B4.trace : ℚ) = eichlerSum 4 ∧ (B6.trace : ℚ) = eichlerSum 6 ∧
      (B8.trace : ℚ) = eichlerSum 8 ∧ (B9.trace : ℚ) = eichlerSum 9 ∧ (B12.trace : ℚ) = eichlerSum 12 := by
  obtain ⟨t1, t2, t3, t4, t6, t8, t9, t12⟩ := brandt_traces
  obtain ⟨e1, e2, e3, e4, -, e6, -, e8, e9, -, -, e12⟩ := eichler_sums
  rw [t1, t2, t3, t4, t6, t8, t9, t12, e1, e2, e3, e4, e6, e8, e9, e12]
  norm_num

/-- The values of `H` at the discriminants of `n ≤ 6`. -/
theorem hurwitz_values :
    hurwitz167 0 = 83 / 12 ∧ hurwitz167 3 = 1 / 3 ∧ hurwitz167 4 = 1 / 2 ∧ hurwitz167 7 = 1 ∧ hurwitz167 8 = 1 ∧
      hurwitz167 11 = 1 ∧ hurwitz167 12 = 4 / 3 ∧ hurwitz167 15 = 0 ∧ hurwitz167 16 = 3 / 2 ∧ hurwitz167 19 = 1 ∧
      hurwitz167 20 = 0 ∧ hurwitz167 23 = 0 ∧ hurwitz167 24 = 2 := by
  decide +kernel

/-- The zeros are splitting: 167 splits in the orders of discriminant `−15, −20, −23` and is inert in those of
`−3, −4, −7, −8` (Mathlib's Legendre symbol). -/
theorem split_167 :
    legendreSym 167 (-15) = 1 ∧ legendreSym 167 (-20) = 1 ∧ legendreSym 167 (-23) = 1 ∧
      legendreSym 167 (-3) = -1 ∧ legendreSym 167 (-4) = -1 ∧ legendreSym 167 (-7) = -1 ∧
      legendreSym 167 (-8) = -1 := by
  simp only [← legendre167_eq]
  decide +kernel

/-- **At `n = 2`** (thesis l. 1394): `Tr B₂ = H(8) + 2H(7) + 2H(4) = 1 + 2 + 1 = 4`. -/
theorem eichler_two_terms : eichlerSum 2 = hurwitz167 8 + 2 * hurwitz167 7 + 2 * hurwitz167 4 := by
  decide +kernel

/-- **At `n = 1` the trace formula is the class-number formula, and its elliptic terms are the two corners**:
`Tr B(1) = 2H(0) + 2H(3) + H(4)`, with `2H(0) = Σ 1/w = 83/6` (the identity term, the mass), `H(4) = 1/w₀ = ½` (the
`s = 0` term, `Z[i]`, `j = 1728`) and `H(3) = 1/w₁₁ = ⅓` (the `s = ±1` terms, `Z[ρ]`, `j = 0`). -/
theorem eichler_one_corners :
    eichlerSum 1 = 2 * hurwitz167 0 + 2 * hurwitz167 3 + hurwitz167 4 ∧
      2 * hurwitz167 0 = ∑ i, (1 : ℚ) / RH.Exchange167.w i ∧
      hurwitz167 4 = 1 / (RH.Exchange167.w 0 : ℚ) ∧ hurwitz167 3 = 1 / (RH.Exchange167.w 11 : ℚ) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  rw [RH.Exchange167.eichler_mass]
  decide +kernel

theorem eichler_one_eq_class_number_formula :
    eichlerSum 1 = ((167 : ℚ) - 1) / 12 + (1 - jacobiSym (-4) 167) / 4 + (1 - jacobiSym (-3) 167) / 3 := by
  rw [eichler_sums.1, jacobi_values_167.1, jacobi_values_167.2]
  norm_num

/-- **Each term of Eichler's sum is a CM point, `RH.FabricEntropy`'s attractor**: for `s² < 4n` the attractor of
`(A, q) = (s, n)` is the root in the upper half plane of `z² − sz + n`, of discriminant `s² − 4n = −(4n − s²)`; at
`n = 1` these are the corners (`attractor_I`, `attractor_ρ`, `attractor_one_add_ρ`). -/
theorem eichler_term_attractor {s : ℤ} {n : ℕ} (h : s ^ 2 < 4 * n) :
    RH.FabricEntropy.attractor s n ^ 2 - ((s : ℝ) : ℂ) * RH.FabricEntropy.attractor s n + ((n : ℝ) : ℂ) = 0 ∧
      0 < (RH.FabricEntropy.attractor s n).im := by
  have h' : ((s : ℝ)) ^ 2 < 4 * (n : ℝ) := by exact_mod_cast h
  exact ⟨RH.FabricEntropy.attractor_root h'.le, RH.FabricEntropy.attractor_im_pos h'⟩

end Eichler

/-! ## 5. The Atkin–Lehner mirror -/

section Mirror

open RH.Thesis.Framework.Brandt (B167 B3_167)

/-- `W₁₆₇` on the 15 classes: the permutation matrix of the tree's `RH.Thesis.Ramanujan167.frob167` (Frobenius
`j ↦ j^167` on the supersingular `j`, swapping the two conjugate pairs). That it is Sage's
`BrandtModule(167).hecke_matrix(167)`, Gross's `B(p)`, is checked in the receipt (post hoc). -/
def W167 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j => if RH.Thesis.Ramanujan167.frob167 i = j then 1 else 0

/-- **The mirror is an involution commuting with the walk**: `W² = 1`, `WB₂ = B₂W`, `WB₃ = B₃W`, and `Tr W = 11`, so the
split is `15 = 13 (W = +1) + 2 (W = −1)`. -/
theorem mirror :
    W167 * W167 = 1 ∧ W167 * B167 = B167 * W167 ∧ W167 * B3_167 = B3_167 * W167 ∧ W167.trace = 11 := by
  decide +kernel

end Mirror

end RH.CMCorners
