import TauThreeDigits

/-!
# V317 tie-defect transport on the original octavians: ring laws (structural only)

Unchanged original objects, imported and never re-defined: `DesertOctavian.star`,
`DesertOctavian.normSq`, `DesertOctavian.octConj` (`ClockAlgebra.lean:9,29,33`); the committed
V231 associator `V231.assoc a b c = star (star a b) c - star a (star b c)`
(`TauThreeDigits.lean:58`); the V228 identity coordinate `V228.e0` and polarization `V228.polar`
with `V228.star_e0_left/right`, `V228.polar_e0 : polar x e0 = 2 * x 0` (coordinate 0 is the
real part) and the V228 right cancellation `V228.star_star_octConj_right`; V231 `star_neg_left`,
`octConj_eq`. The only new definition of this module is the record transport
`transport v (q, c) := (star q (octConj v), star v c)`.

Over every commutative ring `R` and all `q c v A x y z : Fin 8 → R`:
* (S1) identity M: `V231.assoc x y (star y z) = star (V231.assoc x y z) y`;
* (S2) TD: `star (star q (octConj v)) (star v c) - normSq v • star q c = star (V231.assoc v q c) v`;
* (S3) trace: `star (V231.assoc v q c) v 0 = 0`, hence
  `star (star q (octConj v)) (star v c) 0 = normSq v * star q c 0`, and the same in the
  trace form `V228.polar · V228.e0`;
* (S5) flexibility on the second slot:
  `star v (star A v) - star (star A v) v = star (star v A - star A v) v`;
* (S7) transport by `octConj v` after transport by `v` is multiplication by `normSq v`.
Each vector identity is proved coordinatewise (one lemma per coordinate, `ring`), with
default limits. Structural only: no weight coupling, history map, sign, bound or RH claim.
-/

namespace DesertOctavian.V317

open DesertOctavian

/-- Componentwise extensionality on `Fin 8`. -/
theorem ext8 {α : Type*} {u v : Fin 8 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) (h6 : u 6 = v 6) (h7 : u 7 = v 7) :
    u = v := by
  funext s
  fin_cases s <;> assumption

section Ring

variable {R : Type*} [CommRing R]

/-! ### Cancellation and alternativity helpers (low degree) -/

/-- Right cancellation `(x ⋆ ū) ⋆ u = N(u) x`, from the V228 right cancellation. -/
theorem star_octConj_star_right (x u : Fin 8 → R) :
    star (star x (octConj u)) u = normSq u • x := by
  simpa only [octConj_involutive, normSq_octConj] using
    V228.star_star_octConj_right x (octConj u)

/-- Right alternativity `(x ⋆ u) ⋆ u = x ⋆ (u ⋆ u)`. -/
theorem star_star_right_alt (x u : Fin 8 → R) : star (star x u) u = star x (star u u) := by
  funext i
  fin_cases i <;>
    simp only [star, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-! ### (S1) identity M -/

theorem assoc_star_right_0 (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) 0 = star (V231.assoc x y z) y 0 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem assoc_star_right_1 (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) 1 = star (V231.assoc x y z) y 1 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem assoc_star_right_2 (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) 2 = star (V231.assoc x y z) y 2 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem assoc_star_right_3 (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) 3 = star (V231.assoc x y z) y 3 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem assoc_star_right_4 (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) 4 = star (V231.assoc x y z) y 4 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem assoc_star_right_5 (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) 5 = star (V231.assoc x y z) y 5 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem assoc_star_right_6 (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) 6 = star (V231.assoc x y z) y 6 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem assoc_star_right_7 (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) 7 = star (V231.assoc x y z) y 7 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- (S1) identity M: `[x, y, y z] = [x, y, z] y`. -/
theorem assoc_star_right_eq (x y z : Fin 8 → R) :
    V231.assoc x y (star y z) = star (V231.assoc x y z) y :=
  ext8 (assoc_star_right_0 x y z) (assoc_star_right_1 x y z) (assoc_star_right_2 x y z) (assoc_star_right_3 x y z) (assoc_star_right_4 x y z) (assoc_star_right_5 x y z) (assoc_star_right_6 x y z) (assoc_star_right_7 x y z)

/-! ### (S2) the tie defect TD -/

theorem tieDefect_0 (q c v : Fin 8 → R) :
    (star (star q (octConj v)) (star v c) - normSq v • star q c) 0 = star (V231.assoc v q c) v 0 := by
  simp only [V231.assoc, star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem tieDefect_1 (q c v : Fin 8 → R) :
    (star (star q (octConj v)) (star v c) - normSq v • star q c) 1 = star (V231.assoc v q c) v 1 := by
  simp only [V231.assoc, star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem tieDefect_2 (q c v : Fin 8 → R) :
    (star (star q (octConj v)) (star v c) - normSq v • star q c) 2 = star (V231.assoc v q c) v 2 := by
  simp only [V231.assoc, star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem tieDefect_3 (q c v : Fin 8 → R) :
    (star (star q (octConj v)) (star v c) - normSq v • star q c) 3 = star (V231.assoc v q c) v 3 := by
  simp only [V231.assoc, star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem tieDefect_4 (q c v : Fin 8 → R) :
    (star (star q (octConj v)) (star v c) - normSq v • star q c) 4 = star (V231.assoc v q c) v 4 := by
  simp only [V231.assoc, star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem tieDefect_5 (q c v : Fin 8 → R) :
    (star (star q (octConj v)) (star v c) - normSq v • star q c) 5 = star (V231.assoc v q c) v 5 := by
  simp only [V231.assoc, star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem tieDefect_6 (q c v : Fin 8 → R) :
    (star (star q (octConj v)) (star v c) - normSq v • star q c) 6 = star (V231.assoc v q c) v 6 := by
  simp only [V231.assoc, star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem tieDefect_7 (q c v : Fin 8 → R) :
    (star (star q (octConj v)) (star v c) - normSq v • star q c) 7 = star (V231.assoc v q c) v 7 := by
  simp only [V231.assoc, star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- (S2) TD: `(q v̄)(v c) - N(v) (q c) = [v, q, c] v`. -/
theorem tieDefect_eq (q c v : Fin 8 → R) :
    star (star q (octConj v)) (star v c) - normSq v • star q c = star (V231.assoc v q c) v :=
  ext8 (tieDefect_0 q c v) (tieDefect_1 q c v) (tieDefect_2 q c v) (tieDefect_3 q c v) (tieDefect_4 q c v) (tieDefect_5 q c v) (tieDefect_6 q c v) (tieDefect_7 q c v)

/-! ### (S3) trace conservation -/

/-- (S3) The tie defect has zero real coordinate: `([v, q, c] v)₀ = 0`. -/
theorem assoc_star_trace (v q c : Fin 8 → R) : star (V231.assoc v q c) v 0 = 0 := by
  simp only [V231.assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- (S3) Hence the transported product has real coordinate `N(v) (q c)₀`. -/
theorem transport_trace (q c v : Fin 8 → R) :
    star (star q (octConj v)) (star v c) 0 = normSq v * star q c 0 := by
  have h := tieDefect_0 q c v
  rw [assoc_star_trace, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h
  exact h

/-- (S3) Trace form (`V228.polar_e0`): `B([v, q, c] v, e0) = 0`. -/
theorem polar_assoc_star_e0 (v q c : Fin 8 → R) :
    V228.polar (star (V231.assoc v q c) v) V228.e0 = 0 := by
  rw [V228.polar_e0, assoc_star_trace, mul_zero]

/-- (S3) Trace form: `B((q v̄)(v c), e0) = N(v) B(q c, e0)`. -/
theorem polar_transport_e0 (q c v : Fin 8 → R) :
    V228.polar (star (star q (octConj v)) (star v c)) V228.e0 =
      normSq v * V228.polar (star q c) V228.e0 := by
  rw [V228.polar_e0, V228.polar_e0, transport_trace]
  ring

/-! ### (S5) flexibility on the second slot -/

theorem flexible_comm_0 (v A : Fin 8 → R) :
    (star v (star A v) - star (star A v) v) 0 = star (star v A - star A v) v 0 := by
  simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem flexible_comm_1 (v A : Fin 8 → R) :
    (star v (star A v) - star (star A v) v) 1 = star (star v A - star A v) v 1 := by
  simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem flexible_comm_2 (v A : Fin 8 → R) :
    (star v (star A v) - star (star A v) v) 2 = star (star v A - star A v) v 2 := by
  simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem flexible_comm_3 (v A : Fin 8 → R) :
    (star v (star A v) - star (star A v) v) 3 = star (star v A - star A v) v 3 := by
  simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem flexible_comm_4 (v A : Fin 8 → R) :
    (star v (star A v) - star (star A v) v) 4 = star (star v A - star A v) v 4 := by
  simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem flexible_comm_5 (v A : Fin 8 → R) :
    (star v (star A v) - star (star A v) v) 5 = star (star v A - star A v) v 5 := by
  simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem flexible_comm_6 (v A : Fin 8 → R) :
    (star v (star A v) - star (star A v) v) 6 = star (star v A - star A v) v 6 := by
  simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem flexible_comm_7 (v A : Fin 8 → R) :
    (star v (star A v) - star (star A v) v) 7 = star (star v A - star A v) v 7 := by
  simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- (S5) `[v, A v] = [v, A] v`. -/
theorem flexible_comm_eq (v A : Fin 8 → R) :
    star v (star A v) - star (star A v) v = star (star v A - star A v) v :=
  ext8 (flexible_comm_0 v A) (flexible_comm_1 v A) (flexible_comm_2 v A) (flexible_comm_3 v A) (flexible_comm_4 v A) (flexible_comm_5 v A) (flexible_comm_6 v A) (flexible_comm_7 v A)

/-! ### (S7) the transport and its inverse -/

/-- The record transport by `v`: `(q, c) ↦ (q ⋆ v̄, v ⋆ c)`. -/
def transport (v : Fin 8 → R) (p : (Fin 8 → R) × (Fin 8 → R)) : (Fin 8 → R) × (Fin 8 → R) :=
  (star p.1 (octConj v), star v p.2)

/-- (S7) Transport by `v̄` after transport by `v` multiplies the record by `N(v)`. -/
theorem transport_octConj_transport (v : Fin 8 → R) (p : (Fin 8 → R) × (Fin 8 → R)) :
    transport (octConj v) (transport v p) = normSq v • p := by
  obtain ⟨q, c⟩ := p
  simp only [transport, octConj_involutive, star_octConj_star_right, star_octConj_left,
    Prod.smul_mk]

/-- (S7) Transport by `v` after transport by `v̄` multiplies the record by `N(v)`. -/
theorem transport_transport_octConj (v : Fin 8 → R) (p : (Fin 8 → R) × (Fin 8 → R)) :
    transport v (transport (octConj v) p) = normSq v • p := by
  simpa only [octConj_involutive, normSq_octConj] using transport_octConj_transport (octConj v) p

/-- (S7) For `N(v) = 1` the two transports are mutually inverse. -/
theorem transport_octConj_transport_unit {v : Fin 8 → R} (hv : normSq v = 1)
    (p : (Fin 8 → R) × (Fin 8 → R)) : transport (octConj v) (transport v p) = p := by
  rw [transport_octConj_transport, hv, one_smul]

theorem transport_transport_octConj_unit {v : Fin 8 → R} (hv : normSq v = 1)
    (p : (Fin 8 → R) × (Fin 8 → R)) : transport v (transport (octConj v) p) = p := by
  rw [transport_transport_octConj, hv, one_smul]

end Ring

end DesertOctavian.V317
