import V317Ring

/-!
# V317 (S4): the involution law on the first slot, over every commutative ring

`V231.assoc (octConj v) (star q (octConj v)) (star v c) = - star (V231.assoc v q c) (star v v)`,
with the committed V231 associator `V231.assoc a b c = star (star a b) c - star a (star b c)`.

Route (all steps are exact identities; nothing is assumed):
1. Over every commutative ring, TD (`tieDefect_eq`, stated with `V231.assoc`) applied to the
   transported record `(q v̄, v c)` with `v̄`, together with TD itself and the two cancellations, gives
   `[v̄, q v̄, v c] v̄ = -(N(v) ([v, q, c] v))` (`assoc_transport_star_octConj`).
2. Right multiplication by `v` and right alternativity give
   `N(v) • [v̄, q v̄, v c] = N(v) • (-[v, q, c] v²)` (`normSq_smul_assoc_transport`).
3. In the integer polynomial ring on the 24 coordinates of a generic triple, which is an
   integral domain, `N(generic v) ≠ 0` (its value at the all-ones point is `24`), so the
   factor cancels.
4. Evaluation at an arbitrary `(v, q, c)` is a ring homomorphism; `star`, `octConj`,
   `assoc` and negation commute with it (`star_map` from `ClockAlgebra`), so the generic
   identity specializes to every commutative ring.
-/

noncomputable section

namespace DesertOctavian.V317

open DesertOctavian

section Ring

variable {R : Type*} [CommRing R]

/-- TD applied to the transported record: `[v̄, q v̄, v c] v̄ = -(N(v) ([v, q, c] v))`. -/
theorem assoc_transport_star_octConj (q c v : Fin 8 → R) :
    star (V231.assoc (octConj v) (star q (octConj v)) (star v c)) (octConj v) =
      -(normSq v • star (V231.assoc v q c) v) := by
  have h := tieDefect_eq (star q (octConj v)) (star v c) (octConj v)
  rw [octConj_involutive, normSq_octConj, star_octConj_star_right, star_octConj_left,
    star_smul_left, star_smul_right] at h
  have hTD := tieDefect_eq q c v
  rw [sub_eq_iff_eq_add] at hTD
  rw [hTD] at h
  rw [← h]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- The involution law multiplied by `N(v)`, over every commutative ring. -/
theorem normSq_smul_assoc_transport (q c v : Fin 8 → R) :
    normSq v • V231.assoc (octConj v) (star q (octConj v)) (star v c) =
      normSq v • -star (V231.assoc v q c) (star v v) := by
  rw [← star_octConj_star_right (V231.assoc (octConj v) (star q (octConj v)) (star v c)) v,
    assoc_transport_star_octConj, V231.star_neg_left, star_smul_left, star_star_right_alt,
    smul_neg]

end Ring

/-! ### Ring homomorphisms commute with the original operations -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coordinatewise image of a vector under a ring homomorphism. -/
def mapV (f : R →+* S) (u : Fin 8 → R) : Fin 8 → S := fun i => f (u i)

theorem star_mapV (f : R →+* S) (u w : Fin 8 → R) :
    star (mapV f u) (mapV f w) = mapV f (star u w) :=
  star_map f u w

theorem octConj_mapV (f : R →+* S) (u : Fin 8 → R) :
    octConj (mapV f u) = mapV f (octConj u) := by
  funext i
  fin_cases i <;>
    simp only [mapV, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_neg]

theorem sub_mapV (f : R →+* S) (u w : Fin 8 → R) :
    mapV f u - mapV f w = mapV f (u - w) := by
  funext i
  simp only [mapV, Pi.sub_apply, map_sub]

theorem neg_mapV (f : R →+* S) (u : Fin 8 → R) : -mapV f u = mapV f (-u) := by
  funext i
  simp only [mapV, Pi.neg_apply, map_neg]

theorem assoc_mapV (f : R →+* S) (x y z : Fin 8 → R) :
    V231.assoc (mapV f x) (mapV f y) (mapV f z) = mapV f (V231.assoc x y z) := by
  simp only [V231.assoc, star_mapV, sub_mapV]

end Map

/-! ### The generic triple -/

/-- The integer polynomial ring on the 24 coordinates of a generic triple `(v, q, c)`. -/
abbrev GenRing : Type := MvPolynomial (Fin 3 × Fin 8) ℤ

/-- The generic vector in slot `k` (`0 ↦ v`, `1 ↦ q`, `2 ↦ c`). -/
def gen (k : Fin 3) : Fin 8 → GenRing := fun i => MvPolynomial.X (k, i)

/-- The generic norm is a nonzero polynomial: its value at the all-ones point is `24`. -/
theorem normSq_gen_ne_zero (k : Fin 3) : normSq (gen k) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 3 × Fin 8 => (1 : ℤ))) h
  rw [← normSq_map, map_zero] at h1
  simp only [gen, MvPolynomial.eval_X] at h1
  norm_num [normSq] at h1

/-- Cancellation of a nonzero scalar in the integral domain `GenRing`. -/
theorem smul_cancel_gen {a : GenRing} {X Y : Fin 8 → GenRing} (ha : a ≠ 0)
    (h : a • X = a • Y) : X = Y := by
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  exact mul_left_cancel₀ ha hi

/-- (S4) for the generic triple. -/
theorem assoc_transport_gen :
    V231.assoc (octConj (gen 0)) (star (gen 1) (octConj (gen 0))) (star (gen 0) (gen 2)) =
      -star (V231.assoc (gen 0) (gen 1) (gen 2)) (star (gen 0) (gen 0)) :=
  smul_cancel_gen (normSq_gen_ne_zero 0) (normSq_smul_assoc_transport (gen 1) (gen 2) (gen 0))

/-- Evaluation of the generic triple at `(v, q, c)`. -/
def evalTriple {R : Type*} [CommRing R] (v q c : Fin 8 → R) : GenRing →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => (![v, q, c] : Fin 3 → Fin 8 → R) p.1 p.2)

theorem mapV_evalTriple_gen0 {R : Type*} [CommRing R] (v q c : Fin 8 → R) :
    mapV (evalTriple v q c) (gen 0) = v := by
  funext i
  simp [mapV, evalTriple, gen]

theorem mapV_evalTriple_gen1 {R : Type*} [CommRing R] (v q c : Fin 8 → R) :
    mapV (evalTriple v q c) (gen 1) = q := by
  funext i
  simp [mapV, evalTriple, gen]

theorem mapV_evalTriple_gen2 {R : Type*} [CommRing R] (v q c : Fin 8 → R) :
    mapV (evalTriple v q c) (gen 2) = c := by
  funext i
  simp [mapV, evalTriple, gen]

/-! ### (S4) over every commutative ring -/

/-- (S4) The involution law, first slot: `[v̄, q v̄, v c] = -[v, q, c] v²`. -/
theorem assoc_octConj_transport {R : Type*} [CommRing R] (q c v : Fin 8 → R) :
    V231.assoc (octConj v) (star q (octConj v)) (star v c) =
      -star (V231.assoc v q c) (star v v) := by
  have H := congrArg (mapV (evalTriple v q c)) assoc_transport_gen
  simp only [← neg_mapV, ← assoc_mapV, ← star_mapV, ← octConj_mapV, mapV_evalTriple_gen0,
    mapV_evalTriple_gen1, mapV_evalTriple_gen2] at H
  exact H

end DesertOctavian.V317
