import BrandtBridge.Hurwitz

/-!
# The photon sector: where ζ has to come from (2026-10-20)

Port of `openai-math/lean/OAI/Bridge/PhotonSector.lean` to the Mathlib-only tree (2026-10-25): `LFunction η₀` replaced
by `riemannZeta · L(χ₋₃)`. The content of `openai-math/lean/OAI/Bridge/DualCancel.lean` (Mathlib-only in the source)
is ported verbatim below as `BrandtBridge.Bridge.DualCancel`.

**The substitution.** OpenAI's `L(η₀, s)` for the trivial Hecke character of `ℚ(√−3)` satisfies
`L(η₀, s) = ζ(s)·L(χ₋₃, s)` (their `HeckeDirichlet.LFunction_eq_dirichlet_product`). Here `Leta0 s` is *defined* as
`riemannZeta s * DirichletCharacter.LFunction χ₋₃ s`, with `χ₋₃ = chiNeg3` the quadratic character mod 3
(Mathlib's `quadraticChar (ZMod 3)` pushed to `ℂ`). OpenAI's `HeckeReciprocal.regularizedL η₀` is the entire function
equal to `(s − 1)·L(η₀, s)` off `s = 1` and to the residue at `s = 1`; here `regularizedL` is `(s − 1)·Leta0 s` off
`s = 1` and `L(1, χ₋₃)` (the residue, since `Res_{s=1} ζ = 1`) at `s = 1`, and `regularizedL_differentiable` proves
it is entire.

`DualCancel` shows that a CM vector whose dual cancels carries nothing on a real character, the trivial
one included. So the CM cusp towers that reach `L(η, s)` for `η` of order ≥ 3 (`CMStrip`) cannot
reach `ζ`. In the Brandt module, `ζ` lives in the photon sector: the constant vector (Eisenstein),
with Hecke eigenvalue `σ₁(n)` at every level (Eichler: row sums `= σ₁(n)`).

* `photon_LSeries` (**proved**): the photon's complex-time evolution is `Σ σ₁(n) n^{−s} = ζ(s) ζ(s−1)`
  on `Re s > 2`. This is the σ-localization: `ζ` is in the photon's L-function, exactly, at every level.
* `PhotonTower` and `riemannHypothesis_of_photonTower` (**proved**): the frame for `ζ`. Take analytic
  `Φ_k` on `Re s > ½`, converging locally uniformly to `regularizedL = (s − 1)·Leta0 s`
  (`Leta0 s = ζ(s)·L(χ₋₃, s)`, with the photon's pole at `s = 1` removed). If each compact part of the
  half-plane is eventually zero-free for the `Φ_k`, local Hurwitz gives Mathlib's `RiemannHypothesis`.
* `photonTower_exists` (**open, `sorry`**): the target. Construct a photon tower that is eventually
  zero-free, non-circularly, from the photon sector. The trivial-character CM levels are the
  candidate: there `W` fixes `P`, so `D = S` and the dual does not cancel. Their dual term must be
  absorbed by the photon instead.
  As stated, this existence is equivalent to RH: the constant tower `Φ_k = regularizedL` works if RH
  holds (`PhotonTower.const` is that tower). So its content is the construction, not the existence.
-/

/-! ## `DualCancel` (ported verbatim)

# Which characters a CM vector can carry with its dual cancelled; ζ lives in the photon (2026-10-20)

`G` is the class group `Pic(O_c)` (written additively), and the CM points form a `G`-torsor. A vector on
the CM orbit is `c : G → ℂ`. On the CM window, `#Hom_n(E_x, E_y) = R(y − x)` depends only on the class
difference, with `R(−g) = R(g)`. Frobenius (the Atkin–Lehner `W`) acts on the CM points by `x ↦ −x`. So
the level's main and dual coefficients on the window are
`S = Σ_{x,y} c̄(x) c(y) R(y − x)` and `D = Σ_{x,y} c̄(x) c(−y) R(y − x)`.

* `mainCoeff_eq`, `dualCoeff_eq`: `S = Σ_g A(g) R(g)` and `D = Σ_g B(g) R(g)`, where
  `A(g) = Σ_x c̄(x) c(x + g)` and `B(g) = Σ_x c̄(x) c(−(x + g))`.
* `dualCoeff_eq_zero_of_antisymm`: if `B` is odd, the dual vanishes for every symmetric `R`.
* **The real-character obstruction** (`sum_mul_char_eq_zero_of_antisymm`,
  `main_weight_real_char_eq_zero`). If the dual cancels, then `Σ_x c(x) χ(x) = 0` for every real
  character `χ`, so `S` carries no weight on `χ`. For the trivial character, `Σ_x c(x) = 0`. A CM vector
  with cancelled dual therefore cannot reach `ζ_K` or any real-character L-function. `ζ` has to come
  from outside the CM cusp vectors: from the photon (Eisenstein) sector, whose L-function is `ζ(s)ζ(s−1)`.
* **The complex characters cancel** (`B_char_eq_zero`, `dualCoeff_char_eq_zero`, `mainCoeff_char`). For
  `c = ψ` a character with `ψ² ≠ 1`, `B ≡ 0` and `S = |G| Σ_g ψ(g) R(g)`. This is the cubic ring class
  case, measured exactly (`D(n) = 0` on the window at `p = 5003, 20021, 50021`).
-/

namespace BrandtBridge.Bridge.DualCancel

open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The level's main coefficient on the window. -/
def mainCoeff (c R : G → ℂ) : ℂ := ∑ x, ∑ y, conj (c x) * c y * R (y - x)

/-- The level's dual coefficient on the window (`W` acts by `x ↦ −x`). -/
def dualCoeff (c R : G → ℂ) : ℂ := ∑ x, ∑ y, conj (c x) * c (-y) * R (y - x)

/-- The autocorrelation `A(g) = Σ_x c̄(x) c(x + g)`. -/
def A (c : G → ℂ) (g : G) : ℂ := ∑ x, conj (c x) * c (x + g)

/-- The dual correlation `B(g) = Σ_x c̄(x) c(−(x + g))`. -/
def B (c : G → ℂ) (g : G) : ℂ := ∑ x, conj (c x) * c (-(x + g))

theorem mainCoeff_eq (c R : G → ℂ) : mainCoeff c R = ∑ g, A c g * R g := by
  unfold mainCoeff A
  calc ∑ x, ∑ y, conj (c x) * c y * R (y - x)
      = ∑ x, ∑ g, conj (c x) * c (x + g) * R g := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun g => by simp)).symm
    _ = ∑ g, ∑ x, conj (c x) * c (x + g) * R g := Finset.sum_comm
    _ = ∑ g, (∑ x, conj (c x) * c (x + g)) * R g := by simp [Finset.sum_mul]

theorem dualCoeff_eq (c R : G → ℂ) : dualCoeff c R = ∑ g, B c g * R g := by
  unfold dualCoeff B
  calc ∑ x, ∑ y, conj (c x) * c (-y) * R (y - x)
      = ∑ x, ∑ g, conj (c x) * c (-(x + g)) * R g := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun g => by simp)).symm
    _ = ∑ g, ∑ x, conj (c x) * c (-(x + g)) * R g := Finset.sum_comm
    _ = ∑ g, (∑ x, conj (c x) * c (-(x + g))) * R g := by simp [Finset.sum_mul]

/-- **Dual cancellation:** an odd `B` kills the dual for every symmetric kernel `R`. -/
theorem dualCoeff_eq_zero_of_antisymm (c R : G → ℂ) (hR : ∀ g, R (-g) = R g)
    (hB : ∀ g, B c (-g) = -B c g) : dualCoeff c R = 0 := by
  rw [dualCoeff_eq]
  have h : ∑ g, B c g * R g = ∑ g, B c (-g) * R (-g) :=
    (Fintype.sum_equiv (Equiv.neg G) _ _ (fun g => by simp)).symm
  have h2 : ∑ g, B c (-g) * R (-g) = -∑ g, B c g * R g := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun g _ => by rw [hB, hR]; ring)
  have : ∑ g, B c g * R g = -∑ g, B c g * R g := h.trans h2
  linear_combination this / 2

/-- For an even (real) character, `Σ_g B(g) χ(g) = |Σ_x c(x) χ(x)|²`. -/
theorem sum_B_mul_char (c : G → ℂ) (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) :
    ∑ g, B c g * χ g = conj (∑ x, c x * χ x) * ∑ y, c y * χ y := by
  have hconj : ∀ x, conj (χ x) = χ x := fun x => by
    rw [← AddChar.map_neg_eq_conj, hχ]
  unfold B
  calc ∑ g, (∑ x, conj (c x) * c (-(x + g))) * χ g
      = ∑ x, ∑ g, conj (c x) * c (-(x + g)) * χ g := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ x, ∑ y, conj (c x) * c y * (χ y * χ x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        refine Fintype.sum_equiv ((Equiv.addLeft x).trans (Equiv.neg G)) _ _ (fun g => ?_)
        simp only [Equiv.trans_apply, Equiv.coe_addLeft, Equiv.neg_apply]
        congr 1
        have : g = -(-(x + g)) + -x := by abel
        conv_lhs => rw [this]
        rw [AddChar.map_add_eq_mul, hχ (-(x + g)), hχ x]
    _ = conj (∑ x, c x * χ x) * ∑ y, c y * χ y := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [map_mul, hconj]
        ring

/-- **The real-character obstruction.** If the dual cancels, the vector has no component on any real
character: `Σ_x c(x) χ(x) = 0`. -/
theorem sum_mul_char_eq_zero_of_antisymm (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g)
    (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) : ∑ x, c x * χ x = 0 := by
  have hzero : ∑ g, B c g * χ g = 0 := by
    have h : ∑ g, B c g * χ g = ∑ g, B c (-g) * χ (-g) :=
      (Fintype.sum_equiv (Equiv.neg G) _ _ (fun g => by simp)).symm
    have h2 : ∑ g, B c (-g) * χ (-g) = -∑ g, B c g * χ g := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun g _ => by rw [hB, hχ]; ring)
    have : ∑ g, B c g * χ g = -∑ g, B c g * χ g := h.trans h2
    linear_combination this / 2
  rw [sum_B_mul_char c χ hχ] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · exact (map_eq_zero (starRingEnd ℂ)).mp h
  · exact h

/-- In particular the trivial character: a dual-cancelling CM vector has `Σ_x c(x) = 0`, so it carries
no `ζ_K` component. -/
theorem sum_eq_zero_of_antisymm (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g) : ∑ x, c x = 0 := by
  have := sum_mul_char_eq_zero_of_antisymm c hB 1 (fun g => by simp)
  simpa using this

/-- For an even character, `Σ_g A(g) χ(g) = |Σ_x c(x) χ(x)|²`: the main coefficient's weight on `χ`. -/
theorem sum_A_mul_char (c : G → ℂ) (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) :
    ∑ g, A c g * χ g = conj (∑ x, c x * χ x) * ∑ y, c y * χ y := by
  have hconj : ∀ x, conj (χ x) = χ x := fun x => by
    rw [← AddChar.map_neg_eq_conj, hχ]
  unfold A
  calc ∑ g, (∑ x, conj (c x) * c (x + g)) * χ g
      = ∑ x, ∑ g, conj (c x) * c (x + g) * χ g := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ x, ∑ y, conj (c x) * c y * (χ y * χ x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun g => ?_)
        simp only [Equiv.coe_addLeft]
        congr 1
        have : g = (x + g) + -x := by abel
        conv_lhs => rw [this]
        rw [AddChar.map_add_eq_mul, hχ]
    _ = conj (∑ x, c x * χ x) * ∑ y, c y * χ y := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [map_mul, hconj]
        ring

/-- **No weight on real characters.** A dual-cancelling CM vector's main coefficient has zero weight on
every real character, including the trivial one. -/
theorem main_weight_real_char_eq_zero (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g)
    (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) : ∑ g, A c g * χ g = 0 := by
  rw [sum_A_mul_char c χ hχ, sum_mul_char_eq_zero_of_antisymm c hB χ hχ]
  simp

/-! ## The complex characters cancel -/

/-- For `c = ψ` with `ψ² ≠ 1`, the dual correlation vanishes identically. -/
theorem B_char_eq_zero (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1) (g : G) : B (fun x => ψ x) g = 0 := by
  unfold B
  have h : ∀ x, conj (ψ x) * ψ (-(x + g)) = ψ (-g) * (ψ * ψ) (-x) := fun x => by
    rw [← AddChar.map_neg_eq_conj, AddChar.mul_apply, neg_add, AddChar.map_add_eq_mul]
    ring
  simp_rw [h, ← Finset.mul_sum]
  have hs : ∑ x, (ψ * ψ) (-x) = ∑ x, (ψ * ψ) x :=
    Fintype.sum_equiv (Equiv.neg G) _ _ (fun x => by simp)
  rw [hs, AddChar.sum_eq_zero_of_ne_one hψ, mul_zero]

theorem dualCoeff_char_eq_zero (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1) (R : G → ℂ) :
    dualCoeff (fun x => ψ x) R = 0 := by
  rw [dualCoeff_eq]
  simp [B_char_eq_zero ψ hψ]

/-- For `c = ψ`, the main coefficient is `|G| Σ_g ψ(g) R(g)`: the `ψ`-twisted representation numbers,
i.e. the coefficient of `L(ψ, s)`. -/
theorem mainCoeff_char (ψ : AddChar G ℂ) (R : G → ℂ) :
    mainCoeff (fun x => ψ x) R = (Fintype.card G : ℂ) * ∑ g, ψ g * R g := by
  rw [mainCoeff_eq]
  have hA : ∀ g, A (fun x => ψ x) g = (Fintype.card G : ℂ) * ψ g := fun g => by
    unfold A
    have h : ∀ x, conj (ψ x) * ψ (x + g) = ψ g := fun x => by
      rw [← AddChar.map_neg_eq_conj, AddChar.map_add_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul,
        neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
    simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hA, Finset.mul_sum, mul_assoc]

end BrandtBridge.Bridge.DualCancel

namespace BrandtBridge

noncomputable section
open Filter Topology ArithmeticFunction

namespace Bridge.PhotonSector
open Bridge.Hurwitz

/-! ## The target `L(η₀, s) = ζ(s)·L(χ₋₃, s)`, from Mathlib -/

/-- **`χ₋₃`, the quadratic character mod 3** (the Kronecker symbol `(−3/·)`): Mathlib's quadratic character of
`ZMod 3`, pushed from `ℤ` to `ℂ`. -/
def chiNeg3 : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

@[inherit_doc] scoped notation "χ₋₃" => chiNeg3

theorem chiNeg3_two : χ₋₃ 2 = -1 := by
  have h : quadraticChar (ZMod 3) 2 = -1 := by decide
  simp [chiNeg3, MulChar.ringHomComp_apply, h]

/-- `χ₋₃` is nontrivial. -/
theorem chiNeg3_ne_one : χ₋₃ ≠ 1 := by
  intro h
  have h2 := chiNeg3_two
  have hu : IsUnit (2 : ZMod 3) := IsUnit.of_mul_eq_one (2 : ZMod 3) (by decide)
  rw [h, MulChar.one_apply hu] at h2
  norm_num at h2

/-- **OpenAI's `L(η₀, s)`**, the Eisenstein-lattice zeta of `ℚ(√−3)`: `ζ(s)·L(χ₋₃, s)`. -/
def Leta0 (s : ℂ) : ℂ := riemannZeta s * DirichletCharacter.LFunction χ₋₃ s

/-- `L(η₀, s) ≠ 0` on `Re s > 1` (Mathlib: `riemannZeta_ne_zero_of_one_lt_re`,
`DirichletCharacter.LFunction_ne_zero_of_one_le_re`). -/
theorem Leta0_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : Leta0 s ≠ 0 := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₋₃ (Or.inr hs1) hs.le)

theorem Leta0_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Leta0 s :=
  (differentiableAt_riemannZeta hs).mul
    (DirichletCharacter.differentiableAt_LFunction χ₋₃ s (Or.inl hs))

/-- **OpenAI's `regularizedL η₀`**: `(s − 1)·L(η₀, s)` with the pole at `s = 1` removed; its value at `s = 1` is the
residue `L(1, χ₋₃)` (`Res_{s=1} ζ = 1`). -/
def regularizedL (s : ℂ) : ℂ :=
  if s = 1 then DirichletCharacter.LFunction χ₋₃ 1 else (s - 1) * Leta0 s

theorem regularizedL_eq {s : ℂ} (h1 : s ≠ 1) : regularizedL s = (s - 1) * Leta0 s := by
  simp [regularizedL, h1]

theorem regularizedL_one : regularizedL 1 = DirichletCharacter.LFunction χ₋₃ 1 := by
  simp [regularizedL]

/-- **`regularizedL` is entire** (Mathlib: `riemannZeta_residue_one`, `differentiableAt_riemannZeta`,
`DirichletCharacter.differentiable_LFunction` for `χ₋₃ ≠ 1`, and the removable singularity theorem
`Complex.differentiableOn_compl_singleton_and_continuousAt_iff`). -/
theorem regularizedL_differentiable : Differentiable ℂ regularizedL := by
  have hL : Differentiable ℂ (DirichletCharacter.LFunction χ₋₃) :=
    DirichletCharacter.differentiable_LFunction chiNeg3_ne_one
  rw [← differentiableOn_univ, ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    Filter.univ_mem]
  constructor
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hd : DifferentiableAt ℂ (fun s => (s - 1) * Leta0 s) z :=
      (differentiableAt_id.sub_const 1).mul (Leta0_differentiableAt hz1)
    have heq : regularizedL =ᶠ[𝓝 z] fun s => (s - 1) * Leta0 s := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with s hs
      exact regularizedL_eq hs
    exact (heq.differentiableAt_iff.mpr hd).differentiableWithinAt
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, regularizedL_one]
    have ht : Tendsto (fun s => (s - 1) * riemannZeta s * DirichletCharacter.LFunction χ₋₃ s)
        (𝓝[≠] 1) (𝓝 (1 * DirichletCharacter.LFunction χ₋₃ 1)) :=
      riemannZeta_residue_one.mul (hL.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [regularizedL_eq hs, Leta0, mul_assoc]

/-- **The photon's complex-time evolution is `ζ(s) ζ(s − 1)`.** The photon (the constant vector) has
Hecke eigenvalues `σ₁(n)`, and `Σ σ₁(n) n^{−s} = ζ(s) ζ(s−1)` on `Re s > 2`. -/
theorem photon_LSeries {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => ((sigma 1 n : ℕ) : ℂ)) s = riemannZeta s * riemannZeta (s - 1) := by
  have h1 : 1 < s.re := by linarith
  have h2 : 1 < (s - 1).re := by simp; linarith
  have hzc : ⇑(zeta : ArithmeticFunction ℂ) = fun n => ((zeta n : ℕ) : ℂ) := by
    funext n; simp [natCoe_apply]
  have hσ : (fun n => ((sigma 1 n : ℕ) : ℂ)) =
      ⇑((zeta : ArithmeticFunction ℂ) * ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) := by
    funext n
    rw [← natCoe_mul, ← zeta_mul_pow_eq_sigma]
    simp [natCoe_apply]
  have hz : LSeriesSummable ⇑(zeta : ArithmeticFunction ℂ) s := by
    rw [hzc]; exact LSeriesSummable_zeta_iff.mpr h1
  have hpow_term : ∀ n : ℕ, LSeries.term ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s n =
      LSeries.term (fun n => ((zeta n : ℕ) : ℂ)) (s - 1) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne']
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [natCoe_apply, zeta_apply, hn.ne', Complex.cpow_sub _ _ hn0, Complex.cpow_one]
  have hpL : LSeries ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s = riemannZeta (s - 1) := by
    rw [LSeries, tsum_congr hpow_term, ← LSeries]
    exact LSeries_zeta_eq_riemannZeta h2
  have hps : LSeriesSummable ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s := by
    have := LSeriesSummable_zeta_iff.mpr h2
    unfold LSeriesSummable at this ⊢
    exact (summable_congr hpow_term).mpr this
  rw [hσ, LSeries_mul' hz hps, hpL, hzc, LSeries_zeta_eq_riemannZeta h1]

/-- **Why the photon (`DualCancel`).** On a CM orbit `G`, a vector whose dual cancels (`B` odd) is orthogonal to the
photon, the constant vector: `Σ_x c(x) = 0`. Its main coefficient puts zero weight on the trivial character, which
carries `ζ`. So the CM cusp towers cannot reach `ζ`; its weight at every level comes from the photon, whose
L-function is `ζ(s)ζ(s−1)` (`photon_LSeries`). -/
theorem cm_dual_cancel_orthogonal_photon {G : Type*} [AddCommGroup G] [Fintype G] (c : G → ℂ)
    (hB : ∀ g, DualCancel.B c (-g) = -DualCancel.B c g) :
    ∑ x, c x = 0 ∧ ∑ g, DualCancel.A c g = 0 := by
  refine ⟨DualCancel.sum_eq_zero_of_antisymm c hB, ?_⟩
  have h := DualCancel.main_weight_real_char_eq_zero c hB 1 (fun _ => by simp)
  simpa using h

/-- **The complex characters are the CM cusp side.** For `c = ψ` with `ψ² ≠ 1`, the dual cancels identically and the
main coefficient is `|G|·Σ_g ψ(g) R(g)`, the coefficient of `L(ψ, s)`; and `Σ_x ψ(x) = 0`, orthogonal to the photon. -/
theorem cm_char_cusp {G : Type*} [AddCommGroup G] [Fintype G] (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1)
    (R : G → ℂ) :
    DualCancel.dualCoeff (fun x => ψ x) R = 0 ∧
      DualCancel.mainCoeff (fun x => ψ x) R = (Fintype.card G : ℂ) * ∑ g, ψ g * R g ∧
      ∑ x, ψ x = 0 := by
  refine ⟨DualCancel.dualCoeff_char_eq_zero ψ hψ R, DualCancel.mainCoeff_char ψ R, ?_⟩
  apply AddChar.sum_eq_zero_of_ne_one
  rintro rfl
  exact hψ (by simp)

/-- The right half-plane `Re s > ½`. -/
abbrev U : Set ℂ := {s : ℂ | 1 / 2 < s.re}

/-- **A photon tower:** analytic functions on `Re s > ½` converging locally uniformly to
`regularizedL = (s − 1)·L(η₀, s)`, `L(η₀, s) = ζ(s)·L(χ₋₃, s)`. -/
structure PhotonTower where
  Φ : ℕ → ℂ → ℂ
  analytic : ∀ k, DifferentiableOn ℂ (Φ k) U
  converges : TendstoLocallyUniformlyOn Φ regularizedL atTop U

/-- Each compact part of the half-plane is eventually zero-free for the tower. -/
def PhotonTower.LocallyZeroFree (T : PhotonTower) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Φ k z ≠ 0

/-- **The constant photon tower** `Φ_k = regularizedL`: the structure is inhabited (the substitution is not
vacuous), and `photonTower_exists` holds for this tower exactly when RH does. -/
def PhotonTower.const : PhotonTower where
  Φ _ := regularizedL
  analytic _ := regularizedL_differentiable.differentiableOn
  converges := by
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ z _ => by simpa using hε

/-- **The frame: an eventually zero-free photon tower gives RH.** -/
theorem riemannHypothesis_of_photonTower (T : PhotonTower) (hzf : T.LocallyZeroFree) :
    RiemannHypothesis := by
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have h21 : (2 : ℂ) ≠ 1 := by norm_num
  have hreg2 : regularizedL 2 ≠ 0 := by
    rw [regularizedL_eq h21]
    exact mul_ne_zero (by norm_num) (Leta0_ne_zero_of_one_lt_re (by norm_num))
  have hreg := hurwitz_ne_zero_local hU hUc T.analytic hzf T.converges
    (z₁ := 2) (by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num) hreg2
  apply riemannHypothesis_of_zeta_ne_zero
  intro s hs
  by_cases h1 : s = 1
  · simpa [h1] using riemannZeta_one_ne_zero
  have hR := hreg s hs
  rw [regularizedL_eq h1] at hR
  have hH : Leta0 s ≠ 0 := (mul_ne_zero_iff.mp hR).2
  exact (mul_ne_zero_iff.mp hH).1

/-- **The target (open).** An eventually zero-free photon tower. As stated this is equivalent to RH, so
the work is a non-circular construction from the photon sector: the trivial-character CM levels, with
their uncancelled dual absorbed by the photon's `ζ(s) ζ(s−1)` (`photon_LSeries`). -/
theorem photonTower_exists : ∃ T : PhotonTower, T.LocallyZeroFree := by
  -- OPEN INPUT (same as source)
  sorry

/-- RH, conditional on the open target. -/
theorem riemannHypothesis_of_photon : RiemannHypothesis := by
  obtain ⟨T, hT⟩ := photonTower_exists
  exact riemannHypothesis_of_photonTower T hT

end Bridge.PhotonSector

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.DualCancel.dualCoeff_eq_zero_of_antisymm
#print axioms BrandtBridge.Bridge.DualCancel.sum_mul_char_eq_zero_of_antisymm
#print axioms BrandtBridge.Bridge.DualCancel.sum_eq_zero_of_antisymm
#print axioms BrandtBridge.Bridge.DualCancel.main_weight_real_char_eq_zero
#print axioms BrandtBridge.Bridge.DualCancel.dualCoeff_char_eq_zero
#print axioms BrandtBridge.Bridge.DualCancel.mainCoeff_char
#print axioms BrandtBridge.Bridge.PhotonSector.chiNeg3_ne_one
#print axioms BrandtBridge.Bridge.PhotonSector.Leta0_ne_zero_of_one_lt_re
#print axioms BrandtBridge.Bridge.PhotonSector.regularizedL_differentiable
#print axioms BrandtBridge.Bridge.PhotonSector.PhotonTower.const
#print axioms BrandtBridge.Bridge.PhotonSector.cm_dual_cancel_orthogonal_photon
#print axioms BrandtBridge.Bridge.PhotonSector.cm_char_cusp
#print axioms BrandtBridge.Bridge.PhotonSector.photon_LSeries
#print axioms BrandtBridge.Bridge.PhotonSector.riemannHypothesis_of_photonTower
#print axioms BrandtBridge.Bridge.PhotonSector.riemannHypothesis_of_photon
