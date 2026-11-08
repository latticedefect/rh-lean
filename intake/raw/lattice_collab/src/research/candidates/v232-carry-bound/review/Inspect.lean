import CarryBound

/-! Reviewer-only inspection of the frozen V232 CarryBound (not part of the candidate).
Non-fatal target: exact endpoint statements, `#print axioms`, and independent
kernel cross-checks of the recorded V230 s8 data against the frozen definitions. -/

open DesertOctavian DesertOctavian.V228 DesertOctavian.V231 DesertOctavian.V232

-- Endpoint transitive axioms.
#print axioms tau_eq_DeltaL_sub_DeltaR
#print axioms DeltaR_mmul_A
#print axioms DeltaR_A
#print axioms DeltaR_PR
#print axioms schur
#print axioms one_add_tau_PR
#print axioms tau_PR_ge_neg_one
#print axioms tau_PR_eq_neg_one_iff
#print axioms tau_octavian
#print axioms tauC_ge_neg_one
#print axioms tauC_eq_neg_one_iff
#print axioms tau_w114
#print axioms Zvec_w114
#print axioms DeltaL_w114
#print axioms tau_w64
#print axioms carry_bound_sharp
#print axioms w114_strict_root_witness
#print axioms x0_w114
#print axioms ct_mmul
#print axioms ct_A
#print axioms PL_eq_ct_PR_J
#print axioms PL_00
#print axioms tau_PL
#print axioms tau_PL_le_one
#print axioms tau_PL_eq_one_iff
#print axioms tau_PR_three

-- Exact statements, restated by the reviewer (elaboration must succeed).
example : ∀ w : List VecR, PR w 0 0 ≠ 0 → -1 ≤ tau (PR w) := tau_PR_ge_neg_one
example : ∀ w : List VecR, PR w 0 0 ≠ 0 → (tau (PR w) = -1 ↔ Zvec (PR w) = 0) :=
  tau_PR_eq_neg_one_iff
example : ∀ w : List VecR, PL w 0 0 ≠ 0 → tau (PL w) ≤ 1 := tau_PL_le_one
example : ∀ (R : Type) [CommRing R] (w : List (Fin 8 → R)), DeltaR (PR w) = 1 :=
  fun _ _ w => DeltaR_PR w
example : ∀ (R : Type) [CommRing R] (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)),
    normSq (M 0 0) * DeltaL M = normSq (Zvec M) := fun _ _ M => schur M
example : ∀ cs : List VecZ, PRC cs 0 0 ≠ 0 → -1 ≤ tauC (PRC cs) := tauC_ge_neg_one

-- Right nesting with a_1 outermost, length 4 (definitional).
example (a b c d : Fin 8 → ℤ) :
    PR [a, b, c, d] = mmul (A a) (mmul (A b) (mmul (A c) (A d))) := rfl
example (a b c d : Fin 8 → ℤ) :
    PL [a, b, c, d] = mmul (mmul (mmul (A a) (A b)) (A c)) (A d) := by
  rw [show [a, b, c, d] = [a, b, c] ++ [d] from rfl, PL_append_singleton, PL_three]
example (a b c : Fin 8 → ℤ) : J [a, b, c] = [octConj c, octConj b, octConj a] := rfl

-- Recorded s8 'tiefree' data, independently restated (lattice coordinates).
example : w114C = [![-2, -2, -1, 0, 0, -1, 0, -1], ![2, 2, 1, -1, -1, 5, 2, 3],
    ![-2, 1, 0, 0, 0, -1, 1, -1], ![1, 0, -1, -8, 1, 31, 20, 19]] := rfl
example : S114 = !![![-4, -17, -15, -34, 7, 129, 81, 73], ![-6, 4, -9, -47, 4, 191, 123, 112];
    ![10, 5, -5, -26, 1, 106, 62, 62], ![0, -2, 0, 9, -1, -38, -24, -23]] := rfl
example : lam114 = ![-57, 98, 50, -21, -12, 138, 126, 100] := rfl
-- digit_norms [3, 3, 3, 4]
example : [latticeN d114a, latticeN d114b, latticeN d114c, latticeN d114d] = [3, 3, 3, 4] := by
  decide +kernel
-- lexmin record
example : w64C = [![-2, 1, 0, -2, -1, 10, 6, 6], ![-1, 4, -3, -18, 1, 74, 47, 43],
    ![2, 0, 1, 3, -1, -12, -8, -7], ![1, -2, -1, -2, 0, 7, 4, 4]] := rfl
example : [latticeN d64a, latticeN d64b, latticeN d64c, latticeN d64d] = [4, 4, 2, 2] := by
  decide +kernel
-- the root list really has 240 distinct elements (V228)
example : unitList.length = 240 := unitList_length
example : unitList.Nodup := unitList_nodup
-- recorded assoc(al, be, ga) of tiefree
example : assocC al114 be114 ga114 = ![0, -1, -16, -63, 11, 244, 154, 145] := by
  rw [assocC, ab114, abg114, bg114, a_bg114]
  decide +kernel
-- the strict inequality is not vacuous: the maxima recorded by the author are attained
example : ∃ u ∈ unitList, polarC lam114 u = 109 := by decide +kernel
example : ∃ u ∈ unitList, polarC W114_3 u = 3 := by decide +kernel
