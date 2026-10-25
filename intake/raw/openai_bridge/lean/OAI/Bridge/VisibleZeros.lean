import OAI.Bridge.PontryaginPencil
import OAI.Bridge.SymmetricLevels

/-!
# Visible zeros and the one-ghost bound: no off-line pair when there is no negative plane (2026-10-24)

Target A of the gap sweep (`research/notes/2026-10-24_pencil_into_gaps.md` §3).

**Proved here (standard axioms, finite linear algebra, no Mathlib gap):**
* `exists_dual_vectors`: linearly independent functionals `fᵢ` on any `ℂ`-module `V` (finite family) have dual
  vectors `fᵢ(eⱼ) = δᵢⱼ`; no finite-dimensionality of `V` is needed (the evaluation map `V → ℂ^ι` is surjective,
  since otherwise a nonzero functional on `ℂ^ι` kills its range, giving a linear relation among the `fᵢ`).
* `offline_pair_negPlane` (**A1, the finite Sylvester lemma**): a form `Σ conj(posᵢ u) posᵢ v − conj(ℓ₀ u) ℓ₀ v
  + (conj(a u) b v + conj(b u) a v)` with `ℓ₀, a, b, posᵢ` linearly independent has a negative-definite plane
  (`Q(x e₀ + y (e_a − e_b)) = −|x|² − 2|y|²`): an off-line pair in a one-ghost form forces a second negative square.
* `no_offline_of_noNegPlane`: the contrapositive.
* `visible_on_line_of_noNegPlane`: for a `LevelZeroSum` (the explicit-formula shape of one symmetric level on a
  span), no negative plane implies every visible zero is on the line. The tower form is
  `visible_on_line_of_noNegPlane_tower`.

**What depends on L3:** the structure `LevelZeroSum` is the shape of L3's output (the window form of a level as
the sum over its visible zeros, minus the pole square, plus a tail), named here and proved nowhere. The tower
field `visible_on_line` is *not* used by the tower form (it is the conclusion); it is what L3 plus the pencil
(`gram_noNegPlane`) would discharge. See the docstring of `LevelZeroSum` for the two changes against the first
draft (the pairing `conj (ev (1 - s̄) u) * ev s v`, and `tail_le` in place of `tail_psd`, which makes the
statement false).
-/

namespace OAI.Bridge.VisibleZeros
open Complex OAI.Bridge.BrandtTower

theorem exists_dual_vectors {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → V →ₗ[ℂ] ℂ) (hf : LinearIndependent ℂ f) :
    ∃ e : ι → V, ∀ i j, f i (e j) = if i = j then 1 else 0 := by
  let Φ : V →ₗ[ℂ] (ι → ℂ) := LinearMap.pi f
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := (LinearMap.range Φ).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    have hg : ∀ g : ι → ℂ, φ g = ∑ i, g i * φ (Pi.single i 1) := by
      intro g
      conv_lhs => rw [show g = ∑ i, g i • (Pi.single i (1:ℂ) : ι → ℂ) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum]
    have hc : ∑ i, φ (Pi.single i 1) • f i = 0 := by
      ext v
      have h1 : φ (Φ v) = 0 := hφ ⟨v, rfl⟩
      rw [hg] at h1
      simpa [Φ, mul_comm] using h1
    have h0 := Fintype.linearIndependent_iff.1 hf _ hc
    apply hφ0
    refine LinearMap.ext fun g => ?_
    rw [hg]
    simp [h0]
  choose e he using fun j => hsurj (Pi.single j (1:ℂ))
  refine ⟨e, fun i j => ?_⟩
  have := congrFun (he j) i
  simpa [Φ, Pi.single_apply, eq_comm] using this


/-! ### The Sylvester pair of vectors -/

section Sylvester
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [DecidableEq ι]
  (f : ι → V →ₗ[ℂ] ℂ) (e : ι → V) (he : ∀ i j, f i (e j) = if i = j then 1 else 0)
  {i₀ ia ib : ι} (h0a : i₀ ≠ ia) (h0b : i₀ ≠ ib) (hab : ia ≠ ib)

include he in
/-- The plane `x • e_{i₀} + y • (e_a - e_b)`: the functional `f j` takes the values `x` at `i₀`, `y` at `a`, `-y`
at `b`, and `0` elsewhere. -/
lemma sylv_eval (x y : ℂ) (j : ι) :
    f j (x • e i₀ + y • (e ia - e ib)) =
      (if j = i₀ then x else 0) + y * ((if j = ia then 1 else 0) - (if j = ib then 1 else 0)) := by
  simp only [map_add, map_smul, map_sub, he, smul_eq_mul]
  by_cases h1 : j = i₀ <;> by_cases h2 : j = ia <;> by_cases h3 : j = ib <;> simp [h1, h2, h3]

include he h0a h0b hab in
lemma sylv_linearIndependent : LinearIndependent ℂ ![e i₀, e ia - e ib] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := sylv_eval f e he (i₀ := i₀) (ia := ia) (ib := ib) s t i₀
  have h2 := sylv_eval f e he (i₀ := i₀) (ia := ia) (ib := ib) s t ia
  rw [hst, map_zero] at h1 h2
  simp [h0a, h0b, hab, h0a.symm] at h1 h2
  exact ⟨by linear_combination -h1, by linear_combination -h2⟩

include he h0a h0b in
lemma sylv_i0 (x y : ℂ) : f i₀ (x • e i₀ + y • (e ia - e ib)) = x := by
  rw [sylv_eval f e he]; simp [h0a, h0b]

include he h0a hab in
lemma sylv_ia (x y : ℂ) : f ia (x • e i₀ + y • (e ia - e ib)) = y := by
  rw [sylv_eval f e he]; simp [h0a.symm, hab]

include he h0b hab in
lemma sylv_ib (x y : ℂ) : f ib (x • e i₀ + y • (e ia - e ib)) = -y := by
  rw [sylv_eval f e he]; simp [h0b.symm, hab.symm]

include he in
lemma sylv_other {j : ι} (hj0 : j ≠ i₀) (hja : j ≠ ia) (hjb : j ≠ ib) (x y : ℂ) :
    f j (x • e i₀ + y • (e ia - e ib)) = 0 := by
  rw [sylv_eval f e he]; simp [hj0, hja, hjb]

end Sylvester

/-! ### 1. A1: the finite Sylvester lemma -/

/-- **A1 (finite Sylvester lemma).** A form `Σ pos_i² − ℓ₀² + (conj a · b + conj b · a)` built from linearly
independent functionals `ℓ₀, a, b, pos_i` has a negative-definite plane: on the plane spanned by the dual vectors
`e₀` and `e_a − e_b` it equals `−|x|² − 2|y|²`. -/
theorem offline_pair_negPlane {V : Type*} [AddCommGroup V] [Module ℂ V] (ℓ₀ a b : V →ₗ[ℂ] ℂ) {r : ℕ}
    (pos : Fin r → V →ₗ[ℂ] ℂ)
    (hind : LinearIndependent ℂ
      (Fin.cons ℓ₀ (Fin.cons a (Fin.cons b pos)) : Fin (r + 3) → V →ₗ[ℂ] ℂ))
    (Q : V → V → ℂ)
    (hQ : ∀ u v, Q u v = ∑ i, (starRingEnd ℂ) (pos i u) * pos i v
      - (starRingEnd ℂ) (ℓ₀ u) * ℓ₀ v + ((starRingEnd ℂ) (a u) * b v + (starRingEnd ℂ) (b u) * a v)) :
    ∃ u v, NegPlaneG Q u v := by
  set f : Fin (r + 3) → V →ₗ[ℂ] ℂ := Fin.cons ℓ₀ (Fin.cons a (Fin.cons b pos)) with hf
  obtain ⟨e, he⟩ := exists_dual_vectors f hind
  have h01 : (0 : Fin (r + 3)) ≠ Fin.succ (0 : Fin (r + 2)) := (Fin.succ_ne_zero _).symm
  have h02 : (0 : Fin (r + 3)) ≠ Fin.succ (Fin.succ (0 : Fin (r + 1))) := (Fin.succ_ne_zero _).symm
  have h12 : Fin.succ (0 : Fin (r + 2)) ≠ Fin.succ (Fin.succ (0 : Fin (r + 1))) := by
    rw [Ne, Fin.succ_inj]; exact (Fin.succ_ne_zero _).symm
  refine ⟨e 0, e (Fin.succ 0) - e (Fin.succ (Fin.succ 0)), ?_, ?_⟩
  · exact sylv_linearIndependent f e he h01 h02 h12
  · intro x y hxy
    have hl : ℓ₀ (x • e 0 + y • (e (Fin.succ 0) - e (Fin.succ (Fin.succ 0)))) = x :=
      sylv_i0 f e he h01 h02 x y
    have ha : a (x • e 0 + y • (e (Fin.succ 0) - e (Fin.succ (Fin.succ 0)))) = y :=
      sylv_ia f e he h01 h12 x y
    have hb : b (x • e 0 + y • (e (Fin.succ 0) - e (Fin.succ (Fin.succ 0)))) = -y :=
      sylv_ib f e he h02 h12 x y
    have hp : ∀ i : Fin r, pos i (x • e 0 + y • (e (Fin.succ 0) - e (Fin.succ (Fin.succ 0)))) = 0 := by
      intro i
      exact sylv_other f e he (i₀ := 0) (ia := Fin.succ 0) (ib := Fin.succ (Fin.succ 0))
        (j := Fin.succ (Fin.succ (Fin.succ i)))
        (Fin.succ_ne_zero _) (by rw [Ne, Fin.succ_inj]; exact Fin.succ_ne_zero _)
        (by rw [Ne, Fin.succ_inj, Fin.succ_inj]; exact Fin.succ_ne_zero _) x y
    rw [hQ, hl, ha, hb]
    simp only [hp, map_zero, zero_mul, Finset.sum_const_zero, map_neg]
    have hn : 0 < Complex.normSq x + Complex.normSq y := by
      by_contra hc
      apply hxy
      have h1 : Complex.normSq x = 0 := by
        linarith [Complex.normSq_nonneg x, Complex.normSq_nonneg y]
      have h2 : Complex.normSq y = 0 := by
        linarith [Complex.normSq_nonneg x, Complex.normSq_nonneg y]
      exact Prod.ext (Complex.normSq_eq_zero.1 h1) (Complex.normSq_eq_zero.1 h2)
    have e1 : ∀ z : ℂ, (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := fun z =>
      Complex.normSq_eq_conj_mul_self.symm ▸ rfl
    have : (0 - (starRingEnd ℂ) x * x + ((starRingEnd ℂ) y * -y + -(starRingEnd ℂ) y * y)) =
        ((-(Complex.normSq x) - 2 * Complex.normSq y : ℝ) : ℂ) := by
      push_cast
      rw [← e1 x, ← e1 y]; ring
    rw [this, Complex.ofReal_re]
    nlinarith [Complex.normSq_nonneg x, Complex.normSq_nonneg y]

/-! ### 2. The contrapositive -/

/-- **No off-line pair if there is no negative plane.** -/
theorem no_offline_of_noNegPlane {V : Type*} [AddCommGroup V] [Module ℂ V] (Q : V → V → ℂ)
    (hκ : ∀ u v, ¬ NegPlaneG Q u v) (ℓ₀ a b : V →ₗ[ℂ] ℂ) {r : ℕ} (pos : Fin r → V →ₗ[ℂ] ℂ)
    (hind : LinearIndependent ℂ
      (Fin.cons ℓ₀ (Fin.cons a (Fin.cons b pos)) : Fin (r + 3) → V →ₗ[ℂ] ℂ)) :
    ¬ ∀ u v, Q u v = ∑ i, (starRingEnd ℂ) (pos i u) * pos i v
      - (starRingEnd ℂ) (ℓ₀ u) * ℓ₀ v + ((starRingEnd ℂ) (a u) * b v + (starRingEnd ℂ) (b u) * a v) := by
  intro hQ
  obtain ⟨u, v, h⟩ := offline_pair_negPlane ℓ₀ a b pos hind Q hQ
  exact hκ u v h

/-! ### 3. The shape of L3's output for one symmetric level -/

/-- **`LevelZeroSum`: the explicit-formula shape of one symmetric level on a span `V`** (the output of L3; named
here, proved nowhere yet).

The window form `Q` of the level is the sum over the *visible* zeros `s` (`Ξ s = 0`, `|Im s| < H`) of
`conj (ev (1 - s̄) u) * ev s v`, minus the pole square, plus the contribution `tail` of the zeros above the
visible height. Here `ev s φ = φ̂((s - ½)/i)`. The pairing partner of `s` is `1 - s̄`: the Weil term of a zero
is `conj(û(γ̄)) · v̂(γ)` and `s = ½ + iγ` gives `γ̄ ↔ 1 - s̄`. For an on-line zero `1 - s̄ = s` and the term is
the square `|ev s u|²`-sesquilinear piece `conj (ev s u) * ev s v` (`reflect_of_re_half`). For an off-line zero the
partner `1 - s̄ ≠ s` is a different visible zero (`Ξ (1 - s̄) = 0` by `zero_quadruple`), and the two terms
`conj (ev s' u) ev s v + conj (ev s u) ev s' v` form the indefinite rank-2 piece. (The `explicit` of the first
draft, `∑ conj (ev s u) * ev s v`, is positive for every zero and cannot produce this piece.)

Fields beyond the first draft (each is needed for the theorem, see `visible_on_line_of_noNegPlane`):
* `vis_complete`: every zero of `Ξ` below the height is listed (the zeros are taken simple: the list is a `Finset`
  and `resolves` makes the functionals independent; multiple zeros are L3's business).
* `tail_le` replaces `tail_psd : ∀ v, 0 ≤ (tail v v).re`. **`tail_psd` makes the theorem FALSE**: on `V = ℂ³`
  with the coordinate functionals `(pole, ev s, ev s') = (x₀, x₁, x₂)` and an off-line pair `s, s'`, take
  `tail = 10 (|x₀|² + |x₁|² + |x₂|²)` (positive semidefinite). Then
  `Q = 9 |x₀|² + 10 |x₁|² + 10 |x₂|² + (conj x₁ x₂ + conj x₂ x₁)` is positive definite, so there is no negative
  plane, yet there is an off-line visible zero: a large PSD tail cancels the pole ghost and the pair's negative
  square. The honest version is a relative norm bound: the tail is at most `ε < 1` times the energy of the
  resolved functionals (`tail_le`), which is what the Sylvester plane needs and which should hold with
  `ε → 0` when the tail is the small contribution of the zeros above `H`. -/
structure LevelZeroSum (Ξ : ℂ → ℂ) (H : ℝ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The window form of the level on `V`. -/
  Q : V → V → ℂ
  /-- The visible zeros. -/
  vis : Finset ℂ
  vis_zero : ∀ s ∈ vis, Ξ s = 0 ∧ |s.im| < H
  /-- Every zero below the visible height is listed. -/
  vis_complete : ∀ s, |s.im| < H → Ξ s = 0 → s ∈ vis
  /-- `φ ↦ φ̂((s - ½)/i)`. -/
  ev : ℂ → V →ₗ[ℂ] ℂ
  pole : V →ₗ[ℂ] ℂ
  tail : V → V → ℂ
  /-- The tail is dominated by `ε < 1` times the energy of the resolved functionals (crude norm bound). -/
  ε : ℝ
  ε_lt : ε < 1
  tail_le : ∀ v, (tail v v).re ≤ ε * (∑ s ∈ vis, Complex.normSq (ev s v) + Complex.normSq (pole v))
  /-- The visible-zero functionals and the pole are linearly independent on `V`. -/
  resolves : LinearIndependent ℂ
    (Sum.elim (fun s : {x // x ∈ vis} => ev s.1) (fun _ : Unit => pole))
  explicit : ∀ u v, Q u v =
    (∑ s ∈ vis, (starRingEnd ℂ) (ev (1 - (starRingEnd ℂ) s) u) * ev s v)
      - (starRingEnd ℂ) (pole u) * pole v + tail u v

/-- For an on-line `s` the reflected zero `1 - s̄` is `s` itself. -/
lemma reflect_of_re_half {s : ℂ} (h : s.re = 1 / 2) : 1 - (starRingEnd ℂ) s = s := by
  apply Complex.ext
  · simp [h]; norm_num
  · simp

/-- The reflection `s ↦ 1 - s̄` is an involution. -/
lemma reflect_reflect (s : ℂ) : 1 - (starRingEnd ℂ) (1 - (starRingEnd ℂ) s) = s := by
  simp

/-- A sum over a finset supported on two points. -/
lemma sum_two_support {S : Finset ℂ} {s₀ s₁ : ℂ} (h0 : s₀ ∈ S) (h1 : s₁ ∈ S) (hne : s₀ ≠ s₁) (F : ℂ → ℂ)
    (hF : ∀ s ∈ S, s ≠ s₀ → s ≠ s₁ → F s = 0) : ∑ s ∈ S, F s = F s₀ + F s₁ := by
  rw [← Finset.sum_pair hne]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  · intro x hx hx'
    apply hF x hx
    · intro h; apply hx'; simp [h]
    · intro h; apply hx'; simp [h]

/-- **A level with no negative plane has no visible off-line zero** (A1 applied to the explicit formula).

`hpartner` is `Ξ s = 0 → Ξ (1 - s̄) = 0` (from `sym` and `real_coeffs`, `zero_quadruple`). If `s₀` is a visible
off-line zero, then `s₀' = 1 - s̄₀` is another visible zero, the dual vectors of the independent functionals
`pole, ev s₀, ev s₀'` span the plane `x e₀ + y (e_a - e_b)`, all other `ev` and the one-ghost pole vanish or are
controlled, the explicit sum collapses to `-2|y|²` and the tail is at most `ε` times the energy: `Q < 0` there. -/
theorem visible_on_line_of_noNegPlane {Ξ : ℂ → ℂ} {H : ℝ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hpartner : ∀ s, Ξ s = 0 → Ξ (1 - (starRingEnd ℂ) s) = 0) (Z : LevelZeroSum Ξ H V)
    (hκ : ∀ u v, ¬ NegPlaneG Z.Q u v) :
    ∀ s, |s.im| < H → Ξ s = 0 → s.re = 1 / 2 := by
  classical
  intro s₀ hs₀ hz₀
  by_contra hre
  set s₁ : ℂ := 1 - (starRingEnd ℂ) s₀ with hs₁def
  have hs₁im : s₁.im = s₀.im := by simp [hs₁def]
  have m₀ : s₀ ∈ Z.vis := Z.vis_complete s₀ hs₀ hz₀
  have m₁ : s₁ ∈ Z.vis := Z.vis_complete s₁ (by rw [hs₁im]; exact hs₀) (hpartner s₀ hz₀)
  have hne : s₀ ≠ s₁ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp [hs₁def] at this
    linarith
  -- reflection preserves the visible zeros
  have hrefl : ∀ s ∈ Z.vis, 1 - (starRingEnd ℂ) s ∈ Z.vis := by
    intro s hs
    obtain ⟨hz, hh⟩ := Z.vis_zero s hs
    exact Z.vis_complete _ (by simpa using hh) (hpartner s hz)
  -- dual vectors
  let f : {x // x ∈ Z.vis} ⊕ Unit → V →ₗ[ℂ] ℂ :=
    Sum.elim (fun s : {x // x ∈ Z.vis} => Z.ev s.1) (fun _ : Unit => Z.pole)
  obtain ⟨e, he⟩ := exists_dual_vectors f Z.resolves
  let ia : {x // x ∈ Z.vis} ⊕ Unit := Sum.inl ⟨s₀, m₀⟩
  let ib : {x // x ∈ Z.vis} ⊕ Unit := Sum.inl ⟨s₁, m₁⟩
  let i₀ : {x // x ∈ Z.vis} ⊕ Unit := Sum.inr ()
  have h0a : i₀ ≠ ia := by simp [i₀, ia]
  have h0b : i₀ ≠ ib := by simp [i₀, ib]
  have hab : ia ≠ ib := by
    simp only [ia, ib, ne_eq, Sum.inl.injEq, Subtype.mk.injEq]; exact hne
  refine hκ (e i₀) (e ia - e ib) ⟨sylv_linearIndependent f e he h0a h0b hab, ?_⟩
  intro x y hxy
  set z : V := x • e i₀ + y • (e ia - e ib) with hz
  -- the values of the functionals on `z`
  let g : ℂ → ℂ := fun s => if s = s₀ then y else if s = s₁ then -y else 0
  have hev : ∀ s ∈ Z.vis, Z.ev s z = g s := by
    intro s hs
    have hfs : f (Sum.inl ⟨s, hs⟩) z = Z.ev s z := rfl
    by_cases h1 : s = s₀
    · rw [h1]
      have h3 : Z.ev s₀ z = y := sylv_ia f e he h0a hab x y
      simpa [g] using h3
    · by_cases h2 : s = s₁
      · rw [h2]
        have h3 : Z.ev s₁ z = -y := sylv_ib f e he h0b hab x y
        simpa [g, hne.symm] using h3
      · have := sylv_other f e he (j := Sum.inl ⟨s, hs⟩) (i₀ := i₀) (ia := ia) (ib := ib)
          (by simp [i₀]) (by simp [ia, h1]) (by simp [ib, h2]) x y
        have h3 : Z.ev s z = 0 := this
        simpa [g, h1, h2] using h3
  have hpole : Z.pole z = x := sylv_i0 f e he h0a h0b x y
  have hg0 : ∀ s, s ≠ s₀ → s ≠ s₁ → g s = 0 := by
    intro s h1 h2; simp [g, h1, h2]
  have hg₀ : g s₀ = y := by simp [g]
  have hg₁ : g s₁ = -y := by simp [g, hne.symm]
  have hrefl₁ : 1 - (starRingEnd ℂ) s₁ = s₀ := by simp [hs₁def]
  -- the explicit sum collapses
  have hsum : ∑ s ∈ Z.vis, (starRingEnd ℂ) (Z.ev (1 - (starRingEnd ℂ) s) z) * Z.ev s z =
      -2 * (Complex.normSq y : ℂ) := by
    have : ∑ s ∈ Z.vis, (starRingEnd ℂ) (Z.ev (1 - (starRingEnd ℂ) s) z) * Z.ev s z =
        ∑ s ∈ Z.vis, (starRingEnd ℂ) (g (1 - (starRingEnd ℂ) s)) * g s :=
      Finset.sum_congr rfl fun s hs => by rw [hev s hs, hev _ (hrefl s hs)]
    rw [this, sum_two_support m₀ m₁ hne _ (fun s _ h1 h2 => by rw [hg0 s h1 h2, mul_zero])]
    have a1 : (1 : ℂ) - (starRingEnd ℂ) s₀ = s₁ := hs₁def.symm
    simp only [hrefl₁, a1, hg₀, hg₁]
    simp only [map_neg, Complex.normSq_eq_conj_mul_self]
    ring_nf
  have henergy : ∑ s ∈ Z.vis, Complex.normSq (Z.ev s z) = 2 * Complex.normSq y := by
    have h1 : ∑ s ∈ Z.vis, (Complex.normSq (Z.ev s z) : ℂ) = ((2 * Complex.normSq y : ℝ) : ℂ) := by
      have : ∑ s ∈ Z.vis, (Complex.normSq (Z.ev s z) : ℂ) = ∑ s ∈ Z.vis, (Complex.normSq (g s) : ℂ) :=
        Finset.sum_congr rfl fun s hs => by rw [hev s hs]
      rw [this, sum_two_support m₀ m₁ hne _
        (fun s _ h1 h2 => by rw [hg0 s h1 h2]; simp), hg₀, hg₁]
      simp
      ring
    exact_mod_cast h1
  have hQ := Z.explicit z z
  have htail := Z.tail_le z
  rw [henergy, hpole] at htail
  rw [hQ, hsum, hpole]
  have e1 : (starRingEnd ℂ) x * x = (Complex.normSq x : ℂ) :=
    Complex.normSq_eq_conj_mul_self.symm ▸ rfl
  rw [e1]
  have hn : 0 < Complex.normSq x + 2 * Complex.normSq y := by
    by_contra hc
    apply hxy
    have h1 : Complex.normSq x = 0 := by
      linarith [Complex.normSq_nonneg x, Complex.normSq_nonneg y]
    have h2 : Complex.normSq y = 0 := by
      linarith [Complex.normSq_nonneg x, Complex.normSq_nonneg y]
    exact Prod.ext (Complex.normSq_eq_zero.1 h1) (Complex.normSq_eq_zero.1 h2)
  have hre' : (-2 * (Complex.normSq y : ℂ) - (Complex.normSq x : ℂ) + Z.tail z z).re =
      -2 * Complex.normSq y - Complex.normSq x + (Z.tail z z).re := by
    simp
  rw [hre']
  have hε := Z.ε_lt
  nlinarith [Complex.normSq_nonneg x, Complex.normSq_nonneg y]

/-- **The tower form:** a symmetric level (its `sym` and `real_coeffs` give the partner zero) whose window form
has no negative plane has its visible zeros on the line. Note this does not use `T.visible_on_line k`: that field is
the *conclusion*; the point of `LevelZeroSum` is that it can be discharged from the form (L3 plus the pencil). -/
theorem visible_on_line_of_noNegPlane_tower
    (T : SymmetricLevels.SymmetricLevelTower) (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Z : LevelZeroSum (T.Ξ k) (T.H k) V) (hκ : ∀ u v, ¬ NegPlaneG Z.Q u v) :
    ∀ s, |s.im| < T.H k → T.Ξ k s = 0 → s.re = 1 / 2 :=
  VisibleZeros.visible_on_line_of_noNegPlane (fun _ hs => (T.zero_quadruple k hs).2.2) Z hκ

end OAI.Bridge.VisibleZeros

#print axioms OAI.Bridge.VisibleZeros.exists_dual_vectors
#print axioms OAI.Bridge.VisibleZeros.offline_pair_negPlane
#print axioms OAI.Bridge.VisibleZeros.no_offline_of_noNegPlane
#print axioms OAI.Bridge.VisibleZeros.visible_on_line_of_noNegPlane
#print axioms OAI.Bridge.VisibleZeros.visible_on_line_of_noNegPlane_tower
