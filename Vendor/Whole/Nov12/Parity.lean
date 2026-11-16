-- VENDORED from intake/raw/plans_2026-11-12/door_h3_level_two/Parity.lean@77dcd514 (whole file, sealed as it is; source sha256 abd342c88198224c9b948d1481c51c25f8ce503eb80d1802a4859bd3c499105d): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Builds on the intake module `WireConnes` (compiled into .lake/intake_build).
import Vendor.Whole.Nov10.WireConnes

/-!
# The parity of the Weil matrix, and what an odd-sector bound gives the door's H3

The door `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states` asks (H3) for even unit trial vectors
(`u (−i) = u i`) with energy below `lamStar x + ε`. The Weil matrix `qWeil x` is symmetric and commutes with the parity
`n ↦ −n` (`qWeil_symm`, `qWeil_neg_neg`, from the special form `specialQ_qWeil`), so the quadratic form of every truncation
splits into its even and odd parts (`qForm_split`). Hence a lower bound `c` on the odd sector above `lamStar x`
(`OddBound x c`) makes every near-minimiser nearly even (`odd_part_le`) and gives even unit vectors with energy below
`lamStar x + ε` for every `ε > 0` (`even_trial_of_oddBound`): the energy half of H3.
-/

set_option autoImplicit false

namespace RH.DoorH3

open RH.ConnesVS RH.ConnesVSQuad Matrix

/-- `Idx.neg` is an involution of `{−N, …, N}`. -/
lemma idx_neg_neg {N : ℕ} (i : Idx N) : i.neg.neg = i := by
  apply Subtype.ext
  simp [Idx.neg]

/-- The parity `i ↦ −i` as a permutation of `{−N, …, N}`. -/
def negPerm (N : ℕ) : Equiv.Perm (Idx N) := Function.Involutive.toPerm Idx.neg idx_neg_neg

lemma negPerm_apply {N : ℕ} (i : Idx N) : negPerm N i = i.neg := rfl

/-- **The Weil matrix is symmetric.** For `x > 1`, `qWeil x m n = qWeil x n m`, from the special form
(`specialQ_qWeil`). On the path: the quadratic form of a truncation is the form of a symmetric matrix, so it splits by
parity (`qForm_split`). -/
theorem qWeil_symm {x : ℝ} (hx : 1 < x) (m n : ℤ) : qWeil x m n = qWeil x n m := by
  have h := specialQ_qWeil hx
  rcases eq_or_ne m n with rfl | hmn
  · rfl
  · rw [h.off _ _ hmn, h.off _ _ hmn.symm]
    have h1 : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    have h2 : ((n : ℝ) - m) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
    field_simp
    ring

/-- **The Weil matrix commutes with the parity.** For `x > 1`, `qWeil x (−m) (−n) = qWeil x m n`, from the special
form (`a` even, `b` odd). On the path: H3 asks for even trial vectors; this is why the even and odd sectors of the door's
form do not couple. -/
theorem qWeil_neg_neg {x : ℝ} (hx : 1 < x) (m n : ℤ) : qWeil x (-m) (-n) = qWeil x m n := by
  have h := specialQ_qWeil hx
  rcases eq_or_ne m n with rfl | hmn
  · rw [h.diag, h.diag, h.a_even]
  · have hmn' : -m ≠ -n := fun e => hmn (neg_injective e)
    rw [h.off _ _ hmn', h.off _ _ hmn, h.b_odd, h.b_odd]
    have h1 : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    have h3 : (((-m : ℤ) : ℝ) - ((-n : ℤ) : ℝ)) = -((m : ℝ) - n) := by push_cast; ring
    rw [h3]
    field_simp
    ring

/-- The bilinear form `Σ_{i,j} u_i v_j q_{ij}` of a kernel on `{−N, …, N}`. -/
noncomputable def bil {N : ℕ} (q : ℤ → ℤ → ℝ) (u v : Idx N → ℝ) : ℝ := ∑ i, ∑ j, u i * v j * q i.1 j.1

lemma bil_comm {N : ℕ} {q : ℤ → ℤ → ℝ} (hs : ∀ m n, q m n = q n m) (u v : Idx N → ℝ) :
    bil q u v = bil q v u := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs]
  ring

lemma bil_neg {N : ℕ} {q : ℤ → ℤ → ℝ} (hp : ∀ m n, q (-m) (-n) = q m n) (u v : Idx N → ℝ) :
    bil q (fun i => u i.neg) (fun i => v i.neg) = bil q u v := by
  unfold bil
  symm
  rw [← Equiv.sum_comp (negPerm N)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (negPerm N)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [negPerm_apply]
  change u i.neg * v j.neg * q (-i.1) (-j.1) = u i.neg * v j.neg * q i.1 j.1
  rw [hp]

lemma bil_add_left {N : ℕ} (q : ℤ → ℤ → ℝ) (u u' v : Idx N → ℝ) :
    bil q (u + u') v = bil q u v + bil q u' v := by
  simp only [bil, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma bil_add_right {N : ℕ} (q : ℤ → ℤ → ℝ) (u v v' : Idx N → ℝ) :
    bil q u (v + v') = bil q u v + bil q u v' := by
  simp only [bil, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma bil_neg_right {N : ℕ} (q : ℤ → ℤ → ℝ) (u v : Idx N → ℝ) : bil q u (-v) = -bil q u v := by
  simp only [bil, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

lemma dotProduct_trunc_eq_bil {N : ℕ} (q : ℤ → ℤ → ℝ) (v : Idx N → ℝ) :
    v ⬝ᵥ trunc q N *ᵥ v = bil q v v := by
  rw [dotProduct_trunc]; rfl

/-- The even part `(v_i + v_{−i})/2` of a vector on `{−N, …, N}`. -/
noncomputable def evenPart {N : ℕ} (v : Idx N → ℝ) : Idx N → ℝ := fun i => (v i + v i.neg) / 2

/-- The odd part `(v_i − v_{−i})/2` of a vector on `{−N, …, N}`. -/
noncomputable def oddPart {N : ℕ} (v : Idx N → ℝ) : Idx N → ℝ := fun i => (v i - v i.neg) / 2

lemma evenPart_neg {N : ℕ} (v : Idx N → ℝ) (i : Idx N) : evenPart v i.neg = evenPart v i := by
  simp only [evenPart, idx_neg_neg]; ring

lemma oddPart_neg {N : ℕ} (v : Idx N → ℝ) (i : Idx N) : oddPart v i.neg = -oddPart v i := by
  simp only [oddPart, idx_neg_neg]; ring

lemma even_add_odd {N : ℕ} (v : Idx N → ℝ) : evenPart v + oddPart v = v := by
  funext i; simp only [Pi.add_apply, evenPart, oddPart]; ring

/-- An even and an odd vector do not couple through a symmetric parity-invariant kernel. -/
lemma bil_even_odd {N : ℕ} {q : ℤ → ℤ → ℝ} (hp : ∀ m n, q (-m) (-n) = q m n) (e o : Idx N → ℝ)
    (he : ∀ i, e i.neg = e i) (ho : ∀ i, o i.neg = -o i) : bil q e o = 0 := by
  have h := bil_neg hp e o
  have h1 : (fun i => e i.neg) = e := funext he
  have h2 : (fun i => o i.neg) = -o := funext ho
  rw [h1, h2, bil_neg_right] at h
  linarith

/-- **The form splits by parity.** For `x > 1`, every truncation of `qWeil x` has
`v·Q_N v = e·Q_N e + o·Q_N o`, `e`, `o` the even and odd parts of `v`. On the path: H3's even sector and the odd sector
are separate problems. -/
theorem qForm_split {x : ℝ} (hx : 1 < x) (N : ℕ) (v : Idx N → ℝ) :
    v ⬝ᵥ trunc (qWeil x) N *ᵥ v =
      evenPart v ⬝ᵥ trunc (qWeil x) N *ᵥ evenPart v + oddPart v ⬝ᵥ trunc (qWeil x) N *ᵥ oddPart v := by
  simp only [dotProduct_trunc_eq_bil]
  have hp := qWeil_neg_neg hx
  have hs := qWeil_symm hx
  have h0 := bil_even_odd hp (evenPart v) (oddPart v) (evenPart_neg v) (oddPart_neg v)
  have h0' : bil (qWeil x) (oddPart v) (evenPart v) = 0 := by rw [bil_comm hs]; exact h0
  conv_lhs => rw [← even_add_odd v]
  rw [bil_add_left, bil_add_right, bil_add_right, h0, h0']
  ring

/-- The identity kernel gives the dot product, which also splits by parity. -/
lemma dot_split {N : ℕ} (v : Idx N → ℝ) :
    v ⬝ᵥ v = evenPart v ⬝ᵥ evenPart v + oddPart v ⬝ᵥ oddPart v := by
  have hdot : ∀ u : Idx N → ℝ, u ⬝ᵥ u = ∑ i, u i * u i := fun u => rfl
  have hreidx : ∑ i : Idx N, v i.neg * v i.neg = ∑ i, v i * v i := by
    rw [← Equiv.sum_comp (negPerm N) (fun i => v i * v i)]; rfl
  have hcross : ∑ i : Idx N, v i * v i.neg = ∑ i : Idx N, v i.neg * v i := by
    rw [← Equiv.sum_comp (negPerm N) (fun i => v i * v i.neg)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [negPerm_apply, idx_neg_neg]
  rw [hdot, hdot, hdot]
  simp only [evenPart, oddPart]
  have : ∀ i, (v i + v i.neg) / 2 * ((v i + v i.neg) / 2) + (v i - v i.neg) / 2 * ((v i - v i.neg) / 2)
      = (v i * v i + v i.neg * v i.neg) / 2 := fun i => by ring
  rw [← Finset.sum_add_distrib]
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hreidx]
  ring

/-- `OddBound x c`: every odd vector `u` (`u (−i) = −u i`) on every `{−N, …, N}` has `c · u·u ≤ u·Q_N u` for the Weil
matrix `qWeil x`. On the path: with `c > lamStar x`, the bottom of the door's form is in the even sector (H3). -/
def OddBound (x c : ℝ) : Prop :=
  ∀ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = -u i) → c * (u ⬝ᵥ u) ≤ u ⬝ᵥ trunc (qWeil x) N *ᵥ u

/-- **Near-minimisers are nearly even.** For `x > 1` and an odd-sector bound `c`, every `v` has
`(c − lamStar x) · o·o ≤ v·Q_N v − lamStar x · v·v`, `o` the odd part of `v`. On the path: H3's trial vectors close
to the ground state can be taken even; this bounds their odd part by their excess energy. -/
theorem odd_part_le {x c : ℝ} (hx : 1 < x) (hc : OddBound x c) (N : ℕ) (v : Idx N → ℝ) :
    (c - lamStar x) * (oddPart v ⬝ᵥ oddPart v) ≤ v ⬝ᵥ trunc (qWeil x) N *ᵥ v - lamStar x * (v ⬝ᵥ v) := by
  rw [qForm_split hx N v, dot_split v]
  have h1 := H1_weil hx N (evenPart v)
  have h2 := hc N (oddPart v) (oddPart_neg v)
  nlinarith

lemma evenPart_even {N : ℕ} (v : Idx N → ℝ) : ∀ i, evenPart v i.neg = evenPart v i := evenPart_neg v

/-- **The energy half of H3 from an odd-sector bound.** For `x > 1` and `c > lamStar x` with `OddBound x c`, for every
`ε > 0` there is an even unit vector `u` (`u (−i) = u i`, `u·u = 1`) on some `{−N, …, N}` with
`u·Q_N u < lamStar x + ε`. On the path: H3 of `riemannHypothesis_of_weil_ground_states` asks for such vectors, also
close to the ground state `ξ`. -/
theorem even_trial_of_oddBound {x c : ℝ} (hx : 1 < x) (hc : OddBound x c) (hlt : lamStar x < c) :
    ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      u ⬝ᵥ trunc (qWeil x) N *ᵥ u < lamStar x + ε := by
  intro ε hε
  set g := c - lamStar x with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set δ := min ε g / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min hε hg0)
  have hδε : δ < ε := by
    rw [hδ]; linarith [min_le_left ε g, half_lt_self (lt_min hε hg0)]
  have hδg : δ < g := by
    rw [hδ]; linarith [min_le_right ε g, half_lt_self (lt_min hε hg0)]
  -- a unit vector with energy below `lamStar x + δ`
  obtain ⟨r, ⟨N, v, hv, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (rayleigh_nonempty x)
    (show lamStar x < lamStar x + δ by linarith)
  set e := evenPart v
  set o := oddPart v
  have hsplit := qForm_split hx N v
  have hdot := dot_split v
  have hodd := hc N o (oddPart_neg v)
  have hoo : 0 ≤ o ⬝ᵥ o := Finset.sum_nonneg fun i _ => mul_self_nonneg (o i)
  have hle := odd_part_le hx hc N v
  rw [hv] at hle hdot
  -- the odd part is small: `o·o ≤ δ/g < 1`
  have hoo1 : g * (o ⬝ᵥ o) ≤ δ := by
    have : v ⬝ᵥ trunc (qWeil x) N *ᵥ v - lamStar x * 1 < δ := by
      have := hr; linarith
    linarith
  have hoo2 : o ⬝ᵥ o < 1 := by
    have : g * (o ⬝ᵥ o) < g * 1 := by linarith
    exact lt_of_mul_lt_mul_left this hg0.le
  have hee : e ⬝ᵥ e = 1 - o ⬝ᵥ o := by linarith
  have hee0 : 0 < e ⬝ᵥ e := by rw [hee]; linarith
  -- the even part has Rayleigh quotient below `lamStar x + ε`
  have hEe : e ⬝ᵥ trunc (qWeil x) N *ᵥ e < (lamStar x + ε) * (e ⬝ᵥ e) := by
    have hEv : v ⬝ᵥ trunc (qWeil x) N *ᵥ v < lamStar x + δ := hr
    rw [hee]
    -- `eQe = vQv − oQo < λ + δ − c t`, and `λ + δ − c t ≤ (λ + ε)(1 − t)` for `0 ≤ t ≤ δ/g`
    have key : lamStar x + δ - c * (o ⬝ᵥ o) ≤ (lamStar x + ε) * (1 - o ⬝ᵥ o) := by
      rcases le_or_gt ε g with hεg | hεg
      · nlinarith [mul_nonneg (sub_nonneg.mpr hεg) hoo]
      · -- `(ε − g) t ≤ (ε − g) δ/g`, and `δ + (ε − g)δ/g = εδ/g < ε`
        have ht : (ε - g) * (o ⬝ᵥ o) * g ≤ (ε - g) * δ := by
          have := mul_le_mul_of_nonneg_left hoo1 (le_of_lt (sub_pos.mpr hεg))
          linarith
        have hfin : (δ - ε + (ε - g) * (o ⬝ᵥ o)) * g ≤ 0 := by
          nlinarith [mul_pos hε (sub_pos.mpr hδg)]
        have : δ - ε + (ε - g) * (o ⬝ᵥ o) ≤ 0 := by
          by_contra h
          have h' := lt_of_not_ge h
          nlinarith [mul_pos h' hg0]
        rw [hg] at this
        nlinarith
    linarith
  -- normalise the even part
  set s := Real.sqrt (e ⬝ᵥ e) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hee0
  have hss : s * s = e ⬝ᵥ e := Real.mul_self_sqrt hee0.le
  refine ⟨N, s⁻¹ • e, fun i => ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    show s⁻¹ * evenPart v i.neg = s⁻¹ * evenPart v i
    rw [evenPart_neg]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hss]
    field_simp
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hinv : s⁻¹ * s⁻¹ = (e ⬝ᵥ e)⁻¹ := by rw [← hss, mul_inv]
    rw [hinv, inv_mul_lt_iff₀ hee0]
    linarith [hEe]

end RH.DoorH3

#print axioms RH.DoorH3.qWeil_symm
#print axioms RH.DoorH3.qWeil_neg_neg
#print axioms RH.DoorH3.qForm_split
#print axioms RH.DoorH3.odd_part_le
#print axioms RH.DoorH3.even_trial_of_oddBound
