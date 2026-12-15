import Vendor.P2M.Theorems.Thm_WeilConjectures_hasse_elliptic_curve
import Vendor.Whole.Dec14.FreyStitch.FreyModularity
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine

/-!
# The Frey curve on the spin circle

P2M's Hasse theorem for Weierstrass curves (`WeilConjectures.hasse_elliptic_curve`, through the function field of the
curve, its genus `1` and the Riemann hypothesis for curves over finite fields) gives, for an elliptic curve `W` over
a finite field `k` with `q` elements, a complex `α` with `|α| = √q` such that
`#W(𝔽_{qᵐ}) = 1 − αᵐ − ᾱᵐ + qᵐ` for every `m ≥ 1`. This file joins that statement to the FLT tree's trace of
Frobenius (`WeierstrassCurve.traceOfFrobenius`, `apOfModel`) and to the record's Lucas sequences
(`RH.LucasDiophantine`):

* **the spin circle** (`spin_circle`): `α + ᾱ = a` (the FLT trace `q + 1 − #W(k)`), `αᾱ = q`, `|α| = √q`;
* **Hasse** (`hasse_bound`): `a² ≤ 4q`;
* **the tower is vacuum minus matter** (`card_tower`): `#W(𝔽_{qᵐ}) = V_m(q + 1, q) − V_m(a, q)`, the Lucas `V` of the
  vacuum pair `(1, q)` minus that of the Frobenius pair `(α, ᾱ)`;
* **Hasse at every level** (`card_tower_sq_le`): `(qᵐ + 1 − #W(𝔽_{qᵐ}))² ≤ 4qᵐ`, from `lucas_norm`;
* **the angle** (`spin_angle`): `a = 2√q cos θ` and `#W(𝔽_{qᵐ}) = qᵐ + 1 − 2√qᵐ cos mθ`, from `lucasV_rotation`;
* **the count is a norm** (`card_tower_eq_norm`): `#W(𝔽_{qᵐ}) = N(1 − ωᵐ)` for the Frobenius root `ω` of
  `X² − aX + q` in `QuadraticAlgebra ℤ (−q) a`;
* **Eichler's index** (`frobenius_tower_mem_normSolutions`): `(V_m(a, q), (4q − a²) U_m(a, q)²)` solves the norm
  equation at `qᵐ`.

At the Frey curve `E_{A,B} : y² = x(x − A)(x + B)` modulo a prime `p` where it is elliptic, all of this holds with
`q = p` and `a = a_p(E_{A,B})` the FLT tree's `apOfModel` (`freyAB_spin_circle`, `freyAB_card_tower`, `freyAB_angle`,
`freyAB_card_tower_eq_norm`), and the Frey curve is matter: `a_p² < 4p` strictly (`freyAB_matter`), since `4p` is not
a square.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine RH.LucasDiophantine ComplexConjugate

namespace RH.FreyStitch

section Fields

/-- Base change of a Weierstrass curve over `k` to `k` itself is the curve. -/
theorem baseChange_self_eq {k : Type*} [Field k] (W : WeierstrassCurve k) : W.baseChange k = W := by
  simp [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]

/-- The points over two `k`-isomorphic fields correspond, through Mathlib's `Point.map`. -/
def pointEquivOfAlgEquiv {k L : Type*} [Field k] [Field L] [DecidableEq k] [DecidableEq L] [Algebra k L]
    (W : WeierstrassCurve k) (e : k ≃ₐ[k] L) : (W⁄k).Point ≃ (W⁄L).Point where
  toFun := Point.map (W' := W) e.toAlgHom
  invFun := Point.map (W' := W) e.symm.toAlgHom
  left_inv P := by
    rw [Point.map_map]
    have : (e.symm.toAlgHom.comp e.toAlgHom) = Algebra.ofId k k := Subsingleton.elim _ _
    rw [this, Point.map_id]
  right_inv P := by
    rw [Point.map_map]
    have : (e.toAlgHom.comp e.symm.toAlgHom) = AlgHom.id k L := by ext x; simp
    rw [this]
    cases P <;> rfl

/-- **`#W(𝔽_{q¹}) = #W(k)`**: Mathlib's degree-`1` extension `FiniteField.Extension k p 1` (P2M's level `m = 1`) has
the points of `k`, so P2M's count at `m = 1` is the FLT tree's `W.card`. -/
theorem card_extension_one {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
    (W : WeierstrassCurve k) :
    Nat.card (W.baseChange (FiniteField.Extension k p 1)).toAffine.Point = W.card := by
  classical
  set L := FiniteField.Extension k p 1
  have hinj : Function.Injective (algebraMap k L) := (algebraMap k L).injective
  have hcard : Nat.card L = Nat.card k := by rw [FiniteField.natCard_extension, pow_one]
  have hbij : Function.Bijective (algebraMap k L) := by
    have : Finite L := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
    exact Function.Injective.bijective_of_nat_card_le hinj hcard.le
  let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L) hbij
  rw [WeierstrassCurve.card, ← Nat.card_congr (pointEquivOfAlgEquiv W e)]
  conv_rhs => rw [← baseChange_self_eq W]

end Fields

/-- The record's Lucas `V` commutes with the cast from `ℤ` (`map_lucasV`). -/
theorem cast_lucasV {S : Type*} [CommRing S] (P Q : ℤ) (n : ℕ) :
    ((lucasV P Q n : ℤ) : S) = lucasV (P : S) (Q : S) n := by
  have := map_lucasV (P := P) (Q := Q) (f := Int.castRingHom S) (n := n)
  simpa using this

section Spin

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (W : WeierstrassCurve k) [W.IsElliptic]

/-- **The spin circle.** For an elliptic curve `W` over a finite field `k` of `q` elements there is `α` with
`|α| = √q`, `α + ᾱ = a` (the FLT tree's `traceOfFrobenius`, `q + 1 − #W(k)`) and `αᾱ = q`, such that
`#W(𝔽_{qᵐ}) = qᵐ + 1 − (αᵐ + ᾱᵐ)` for every `m ≥ 1`. P2M's Hasse theorem read on the FLT tree's trace: the root pair
of the Frobenius polynomial `X² − aX + q` lies on the circle `|x| = √q`. -/
theorem spin_circle :
    ∃ α : ℂ, ‖α‖ = √(Nat.card k : ℝ) ∧ α + conj α = (W.traceOfFrobenius : ℂ) ∧ α * conj α = (Nat.card k : ℂ) ∧
      ∀ (m : ℕ) [NeZero m], (Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point : ℂ) =
        (Nat.card k : ℂ) ^ m + 1 - (α ^ m + conj α ^ m) := by
  obtain ⟨α, β, hβ, hα, -, hm⟩ := WeilConjectures.hasse_elliptic_curve p k W
  subst hβ
  refine ⟨α, hα, ?_, ?_, fun m _ => ?_⟩
  · have h1 := hm 1
    rw [card_extension_one] at h1
    rw [WeierstrassCurve.traceOfFrobenius]
    push_cast
    linear_combination h1
  · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  · rw [hm m]
    ring

/-- **Hasse**: `a² ≤ 4q` for the FLT tree's trace of Frobenius of an elliptic curve over `𝔽_q`. From the spin circle:
`a = 2 Re α` and `|Re α| ≤ |α| = √q`. -/
theorem hasse_bound : W.traceOfFrobenius ^ 2 ≤ 4 * (Nat.card k : ℤ) := by
  obtain ⟨r, _⟩ := CharP.exists k
  have : Fact r.Prime := ⟨CharP.char_is_prime k r⟩
  obtain ⟨α, hα, hs, -, -⟩ := spin_circle (p := r) W
  rw [Complex.add_conj] at hs
  have hre : (W.traceOfFrobenius : ℝ) = 2 * α.re := by exact_mod_cast (Complex.ofReal_injective (by
    rw [hs]; push_cast; ring)).symm
  have h1 : |α.re| ≤ √(Nat.card k : ℝ) := hα ▸ Complex.abs_re_le_norm α
  have h2 : α.re ^ 2 ≤ (Nat.card k : ℝ) := by
    have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  have : (W.traceOfFrobenius : ℝ) ^ 2 ≤ 4 * (Nat.card k : ℝ) := by rw [hre]; nlinarith
  exact_mod_cast this

/-- **The tower is vacuum minus matter.** `#W(𝔽_{qᵐ}) = V_m(q + 1, q) − V_m(a, q)` for every `m ≥ 1`: the record's
Lucas `V` of the vacuum pair `(1, q)` (`lucasV_vacuum`, `qᵐ + 1`) minus that of the Frobenius pair `(α, ᾱ)`
(`lucasV_eq_of_roots`, `αᵐ + ᾱᵐ`). The whole tower of point counts is fixed by `(a, q)` through Lucas's recursion. -/
theorem card_tower (m : ℕ) [NeZero m] :
    (Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point : ℤ) =
      lucasV ((Nat.card k : ℤ) + 1) (Nat.card k : ℤ) m - lucasV W.traceOfFrobenius (Nat.card k : ℤ) m := by
  obtain ⟨α, -, hs, hp, hcount⟩ := spin_circle (p := p) W
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sub, cast_lucasV, cast_lucasV]
  push_cast
  rw [lucasV_vacuum, lucasV_eq_of_roots hs hp, hcount m]

/-- **Hasse at every level**: `(qᵐ + 1 − #W(𝔽_{qᵐ}))² ≤ 4qᵐ`. The deviation is `V_m(a, q)` (`card_tower`), and the
record's `lucas_norm`, `V_m² − (a² − 4q) U_m² = 4qᵐ`, bounds it once `a² ≤ 4q` (`hasse_bound`). -/
theorem card_tower_sq_le (m : ℕ) [NeZero m] :
    ((Nat.card k : ℤ) ^ m + 1 - Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point) ^ 2 ≤
      4 * (Nat.card k : ℤ) ^ m := by
  rw [card_tower W m, lucasV_vacuum]
  have hn := lucas_norm W.traceOfFrobenius (Nat.card k : ℤ) m
  have hb := hasse_bound W
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (lucasU W.traceOfFrobenius (Nat.card k : ℤ) m))]

/-- **The angle.** `a = 2√q cos θ` for some `θ`, and then `#W(𝔽_{qᵐ}) = qᵐ + 1 − 2√qᵐ cos mθ` for every `m ≥ 1`:
the Frobenius pair turns by `θ` at each level and the count is its projection, the record's `lucasV_rotation`. -/
theorem spin_angle :
    ∃ θ : ℝ, (W.traceOfFrobenius : ℝ) = 2 * √(Nat.card k : ℝ) * Real.cos θ ∧
      ∀ (m : ℕ) [NeZero m], (Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point : ℝ) =
        (Nat.card k : ℝ) ^ m + 1 - 2 * √(Nat.card k : ℝ) ^ m * Real.cos (m * θ) := by
  obtain ⟨α, hα, hs, -, -⟩ := spin_circle (p := p) W
  rw [Complex.add_conj] at hs
  have hre : (W.traceOfFrobenius : ℝ) = 2 * α.re := by exact_mod_cast (Complex.ofReal_injective (by
    rw [hs]; push_cast; ring)).symm
  have hθ : (W.traceOfFrobenius : ℝ) = 2 * √(Nat.card k : ℝ) * Real.cos α.arg := by
    rw [hre, ← Complex.norm_mul_cos_arg α, hα]; ring
  refine ⟨α.arg, hθ, fun m _ => ?_⟩
  have h := congrArg (fun z : ℤ => (z : ℝ)) (card_tower (p := p) W m)
  simp only [Int.cast_natCast, Int.cast_sub] at h
  rw [h, cast_lucasV, cast_lucasV]
  push_cast
  rw [lucasV_vacuum, hθ, lucasV_rotation (Nat.cast_nonneg _)]

/-- `N(1 − z) = 1 − Tr z + N z` in a quadratic algebra. -/
theorem norm_one_sub {R : Type*} [CommRing R] {a b : R} (z : QuadraticAlgebra R a b) :
    QuadraticAlgebra.norm (1 - z) = 1 - QuadraticAlgebra.trace z + QuadraticAlgebra.norm z := by
  have h1 : (1 : QuadraticAlgebra R a b).re = 1 := rfl
  have h2 : (1 : QuadraticAlgebra R a b).im = 0 := rfl
  rw [QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, h1, h2]
  ring

/-- **The count is a norm**: `#W(𝔽_{qᵐ}) = N(1 − ωᵐ)` for the Frobenius root `ω` of `X² − aX + q` in
`ℤ[ω] = QuadraticAlgebra ℤ (−q) a`: `Tr ωᵐ = V_m(a, q)` and `N ωᵐ = qᵐ` (`trace_omega_pow`, `norm_omega_pow`). The
`1 − π` identity of the tree's isogeny side, on the record's Frobenius algebra. -/
theorem card_tower_eq_norm (m : ℕ) [NeZero m] :
    (Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point : ℤ) =
      QuadraticAlgebra.norm
        (1 - (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-(Nat.card k : ℤ)) W.traceOfFrobenius) ^ m) := by
  rw [norm_one_sub, trace_omega_pow, norm_omega_pow, card_tower W m, lucasV_vacuum]
  ring

/-- **Eichler's index**: for every `m`, `(V_m(a, q), (4q − a²) U_m(a, q)²)` solves the norm equation `s² + D = 4qᵐ`,
`D ≥ 0`: the record's `frobenius_mem_normSolutions` with its hypothesis `a² ≤ 4q` supplied by Hasse. -/
theorem frobenius_tower_mem_normSolutions (m : ℕ) :
    (lucasV W.traceOfFrobenius (Nat.card k : ℤ) m,
      (4 * (Nat.card k : ℤ) - W.traceOfFrobenius ^ 2) * lucasU W.traceOfFrobenius (Nat.card k : ℤ) m ^ 2) ∈
        normSolutions (Nat.card k ^ m) :=
  frobenius_mem_normSolutions (hasse_bound W) m

end Spin

section Frey

variable {p : ℕ} [Fact p.Prime] (A B : ℤ) [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic]

omit [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic] in
/-- The trace of Frobenius of the Frey curve modulo `p` is the FLT tree's `a_p(E_{A,B})`. -/
theorem freyAB_traceOfFrobenius :
    (freyAB (A : ZMod p) (B : ZMod p)).traceOfFrobenius = (freyAB A B).apOfModel p := by
  rw [WeierstrassCurve.apOfModel, reductionMod_freyAB]

/-- **The Frey curve on the spin circle.** Where `E_{A,B}` is elliptic modulo `p`, there is `α` with `|α| = √p`,
`α + ᾱ = a_p(E_{A,B})` and `αᾱ = p`, and `#E_{A,B}(𝔽_{pᵐ}) = pᵐ + 1 − (αᵐ + ᾱᵐ)` for every `m ≥ 1`. -/
theorem freyAB_spin_circle :
    ∃ α : ℂ, ‖α‖ = √(p : ℝ) ∧ α + conj α = ((freyAB A B).apOfModel p : ℂ) ∧ α * conj α = (p : ℂ) ∧
      ∀ (m : ℕ) [NeZero m],
        (Nat.card ((freyAB (A : ZMod p) (B : ZMod p)).baseChange
          (FiniteField.Extension (ZMod p) p m)).toAffine.Point : ℂ) = (p : ℂ) ^ m + 1 - (α ^ m + conj α ^ m) := by
  have h := spin_circle (p := p) (freyAB (A : ZMod p) (B : ZMod p))
  rw [Nat.card_zmod, freyAB_traceOfFrobenius] at h
  -- the two `Algebra (ZMod p)` instances on `FiniteField.Extension (ZMod p) p m` agree (`ZMod.instSubsingletonAlgebra`)
  convert h <;> first | rfl | exact Subsingleton.elim _ _

/-- **The Frey curve is matter**: `a_p(E_{A,B})² < 4p` at every prime where it is elliptic. `≤` is Hasse; equality
would make `p = (a_p/2)²` a square. So the record's `matter_norm` holds: `V_k² + (4p − a_p²) U_k² = 4pᵏ` with
`4p − a_p² > 0`. -/
theorem freyAB_matter :
    (freyAB A B).apOfModel p ^ 2 < 4 * (p : ℤ) ∧
      ∀ j : ℕ, lucasV ((freyAB A B).apOfModel p) (p : ℤ) j ^ 2 +
        (4 * (p : ℤ) - (freyAB A B).apOfModel p ^ 2) * lucasU ((freyAB A B).apOfModel p) (p : ℤ) j ^ 2 =
          4 * (p : ℤ) ^ j := by
  have hle := hasse_bound (freyAB (A : ZMod p) (B : ZMod p))
  rw [Nat.card_zmod, freyAB_traceOfFrobenius] at hle
  have hne : (freyAB A B).apOfModel p ^ 2 ≠ 4 * (p : ℤ) := by
    have hp := (Fact.out : p.Prime)
    set a := (freyAB A B).apOfModel p
    intro h
    have h2 : (2 : ℤ) ∣ a := by
      have : (2 : ℤ) ∣ a ^ 2 := ⟨2 * p, by rw [h]; ring⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨b, hb2⟩ := h2
    rw [hb2] at h
    have hb : (b.natAbs) ^ 2 = p := by
      have : b ^ 2 = p := by nlinarith
      zify; rw [sq_abs]; exact this
    rcases hp.eq_one_or_self_of_dvd b.natAbs ⟨b.natAbs, by rw [← hb]; ring⟩ with h1 | h1
    · rw [h1] at hb; norm_num at hb; exact hp.one_lt.ne' hb.symm
    · rw [h1] at hb
      have : p * p = p * 1 := by rw [mul_one, ← sq]; exact hb
      exact hp.one_lt.ne' (Nat.eq_of_mul_eq_mul_left hp.pos this)
  have hlt := lt_of_le_of_ne hle hne
  exact ⟨hlt, fun j => (matter_norm hlt j).2⟩

/-- **The Frey tower**: `#E_{A,B}(𝔽_{pᵐ}) = V_m(p + 1, p) − V_m(a_p, p)` for every `m ≥ 1`, and the deviation obeys
Hasse at every level, `(pᵐ + 1 − #E_{A,B}(𝔽_{pᵐ}))² ≤ 4pᵐ`. -/
theorem freyAB_card_tower (m : ℕ) [NeZero m] :
    (Nat.card ((freyAB (A : ZMod p) (B : ZMod p)).baseChange
        (FiniteField.Extension (ZMod p) p m)).toAffine.Point : ℤ) =
      lucasV ((p : ℤ) + 1) (p : ℤ) m - lucasV ((freyAB A B).apOfModel p) (p : ℤ) m ∧
    ((p : ℤ) ^ m + 1 - Nat.card ((freyAB (A : ZMod p) (B : ZMod p)).baseChange
        (FiniteField.Extension (ZMod p) p m)).toAffine.Point) ^ 2 ≤ 4 * (p : ℤ) ^ m := by
  have h1 := card_tower (p := p) (freyAB (A : ZMod p) (B : ZMod p)) m
  have h2 := card_tower_sq_le (p := p) (freyAB (A : ZMod p) (B : ZMod p)) m
  rw [Nat.card_zmod, freyAB_traceOfFrobenius] at h1
  rw [Nat.card_zmod] at h2
  exact ⟨by convert h1 <;> first | rfl | exact Subsingleton.elim _ _,
    by convert h2 <;> first | rfl | exact Subsingleton.elim _ _⟩

/-- **The Frey angle**: `a_p(E_{A,B}) = 2√p cos θ_p` and `#E_{A,B}(𝔽_{pᵐ}) = pᵐ + 1 − 2√pᵐ cos mθ_p`. -/
theorem freyAB_angle :
    ∃ θ : ℝ, ((freyAB A B).apOfModel p : ℝ) = 2 * √(p : ℝ) * Real.cos θ ∧
      ∀ (m : ℕ) [NeZero m], (Nat.card ((freyAB (A : ZMod p) (B : ZMod p)).baseChange
          (FiniteField.Extension (ZMod p) p m)).toAffine.Point : ℝ) =
        (p : ℝ) ^ m + 1 - 2 * √(p : ℝ) ^ m * Real.cos (m * θ) := by
  have h := spin_angle (p := p) (freyAB (A : ZMod p) (B : ZMod p))
  rw [Nat.card_zmod, freyAB_traceOfFrobenius] at h
  -- the two `Algebra (ZMod p)` instances on `FiniteField.Extension (ZMod p) p m` agree (`ZMod.instSubsingletonAlgebra`)
  convert h <;> first | rfl | exact Subsingleton.elim _ _

/-- **The Frey count is a norm**: `#E_{A,B}(𝔽_{pᵐ}) = N(1 − ωᵐ)` in `ℤ[ω]`, `ω² = a_p ω − p`. -/
theorem freyAB_card_tower_eq_norm (m : ℕ) [NeZero m] :
    (Nat.card ((freyAB (A : ZMod p) (B : ZMod p)).baseChange
        (FiniteField.Extension (ZMod p) p m)).toAffine.Point : ℤ) =
      QuadraticAlgebra.norm
        (1 - (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-(p : ℤ)) ((freyAB A B).apOfModel p)) ^ m) := by
  have h := card_tower_eq_norm (p := p) (freyAB (A : ZMod p) (B : ZMod p)) m
  rw [Nat.card_zmod, freyAB_traceOfFrobenius] at h
  -- the two `Algebra (ZMod p)` instances on `FiniteField.Extension (ZMod p) p m` agree (`ZMod.instSubsingletonAlgebra`)
  convert h <;> first | rfl | exact Subsingleton.elim _ _

end Frey

end RH.FreyStitch
