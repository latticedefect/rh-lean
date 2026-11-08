import Mathlib

namespace Generations

/-!
# The 24 roots of unity under the octonion product (2026-10-29 (65))

`rootB k = 4 ζ^k` in the `√d` coordinates of `Octavians24.lean`; `rootMul` is the table of the arithmetic octonion
product on `μ₂₄` (`roots_star`: `ζ^a ⋆ ζ^b = ζ^{rootMul a b}`), compared with the field (`roots_field`: `ζ^a·ζ^b = ζ^{a+b}`).
* `roots_star`: `μ₂₄` is closed under `⋆` (a subloop of the octavian units).
* `roots_unit`, `roots_square`: unit `1`; the 18 roots that are not sixth roots of unity square to `−1 = ζ¹²` (pure
  imaginary unit octonions); the sixth roots keep their field products.
* `roots_moufang`: the Moufang identity `((ab)a)c = a(b(ac))`; `roots_nonassoc`: not associative. So under `⋆` the cyclic
  group `μ₂₄` becomes a non-associative Moufang loop of order 24.
* `mu12_assoc`, `mu12_noncomm`: the 12th roots of unity form a non-abelian group (the dicyclic group of order 12: they
  lie in the quaternion subalgebra `⟨1, √3, i, √−3⟩`), while the field makes them cyclic.
-/

def rootB : Fin 24 → Fin 8 → ℤ := ![![4, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, -1, 0, 1], ![0, 0, 2, 0, 2, 0, 0, 0], ![0, 2, 0, 0, 0, 2, 0, 0], ![2, 0, 0, 0, 0, 0, 2, 0], ![0, -1, 0, 1, 0, 1, 0, 1], ![0, 0, 0, 0, 4, 0, 0, 0], ![0, 1, 0, -1, 0, 1, 0, 1], ![-2, 0, 0, 0, 0, 0, 2, 0], ![0, -2, 0, 0, 0, 2, 0, 0], ![0, 0, -2, 0, 2, 0, 0, 0], ![0, -1, 0, -1, 0, -1, 0, 1], ![-4, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, -1, 0, 1, 0, -1], ![0, 0, -2, 0, -2, 0, 0, 0], ![0, -2, 0, 0, 0, -2, 0, 0], ![-2, 0, 0, 0, 0, 0, -2, 0], ![0, 1, 0, -1, 0, -1, 0, -1], ![0, 0, 0, 0, -4, 0, 0, 0], ![0, -1, 0, 1, 0, -1, 0, -1], ![2, 0, 0, 0, 0, 0, -2, 0], ![0, 2, 0, 0, 0, -2, 0, 0], ![0, 0, 2, 0, -2, 0, 0, 0], ![0, 1, 0, 1, 0, 1, 0, -1]]

def rootMul : Fin 24 → Fin 24 → Fin 24 := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], ![1, 12, 7, 10, 5, 16, 11, 14, 9, 20, 15, 18, 13, 0, 19, 22, 17, 4, 23, 2, 21, 8, 3, 6], ![2, 19, 12, 5, 22, 15, 8, 1, 18, 11, 4, 21, 14, 7, 0, 17, 10, 3, 20, 13, 6, 23, 16, 9], ![3, 22, 17, 12, 7, 2, 21, 16, 11, 6, 1, 20, 15, 10, 5, 0, 19, 14, 9, 4, 23, 18, 13, 8], ![4, 21, 6, 23, 8, 1, 10, 3, 12, 5, 14, 7, 16, 9, 18, 11, 20, 13, 22, 15, 0, 17, 2, 19], ![5, 8, 3, 14, 9, 12, 7, 18, 13, 16, 11, 22, 17, 20, 15, 2, 21, 0, 19, 6, 1, 4, 23, 10], ![6, 23, 16, 9, 2, 19, 12, 5, 22, 15, 8, 1, 18, 11, 4, 21, 14, 7, 0, 17, 10, 3, 20, 13], ![7, 2, 13, 8, 11, 6, 17, 12, 15, 10, 21, 16, 19, 14, 1, 20, 23, 18, 5, 0, 3, 22, 9, 4], ![8, 17, 10, 19, 12, 21, 14, 23, 16, 1, 18, 3, 20, 5, 22, 7, 0, 9, 2, 11, 4, 13, 6, 15], ![9, 4, 23, 18, 13, 8, 3, 22, 17, 12, 7, 2, 21, 16, 11, 6, 1, 20, 15, 10, 5, 0, 19, 14], ![10, 3, 20, 13, 6, 23, 16, 9, 2, 19, 12, 5, 22, 15, 8, 1, 18, 11, 4, 21, 14, 7, 0, 17], ![11, 6, 9, 4, 15, 10, 13, 8, 19, 14, 17, 12, 23, 18, 21, 16, 3, 22, 1, 20, 7, 2, 5, 0], ![12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], ![13, 0, 19, 22, 17, 4, 23, 2, 21, 8, 3, 6, 1, 12, 7, 10, 5, 16, 11, 14, 9, 20, 15, 18], ![14, 7, 0, 17, 10, 3, 20, 13, 6, 23, 16, 9, 2, 19, 12, 5, 22, 15, 8, 1, 18, 11, 4, 21], ![15, 10, 5, 0, 19, 14, 9, 4, 23, 18, 13, 8, 3, 22, 17, 12, 7, 2, 21, 16, 11, 6, 1, 20], ![16, 9, 18, 11, 20, 13, 22, 15, 0, 17, 2, 19, 4, 21, 6, 23, 8, 1, 10, 3, 12, 5, 14, 7], ![17, 20, 15, 2, 21, 0, 19, 6, 1, 4, 23, 10, 5, 8, 3, 14, 9, 12, 7, 18, 13, 16, 11, 22], ![18, 11, 4, 21, 14, 7, 0, 17, 10, 3, 20, 13, 6, 23, 16, 9, 2, 19, 12, 5, 22, 15, 8, 1], ![19, 14, 1, 20, 23, 18, 5, 0, 3, 22, 9, 4, 7, 2, 13, 8, 11, 6, 17, 12, 15, 10, 21, 16], ![20, 5, 22, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 17, 10, 19, 12, 21, 14, 23, 16, 1, 18, 3], ![21, 16, 11, 6, 1, 20, 15, 10, 5, 0, 19, 14, 9, 4, 23, 18, 13, 8, 3, 22, 17, 12, 7, 2], ![22, 15, 8, 1, 18, 11, 4, 21, 14, 7, 0, 17, 10, 3, 20, 13, 6, 23, 16, 9, 2, 19, 12, 5], ![23, 18, 21, 16, 3, 22, 1, 20, 7, 2, 5, 0, 11, 6, 9, 4, 15, 10, 13, 8, 19, 14, 17, 12]]

theorem roots_star : ∀ a b : Fin 24, ∀ t : Fin 8, starZ (rootB a) (rootB b) t = 4 * rootB (rootMul a b) t := by decide

theorem roots_field : ∀ a b : Fin 24, ∀ t : Fin 8, fieldZ (rootB a) (rootB b) t = 4 * rootB (a + b) t := by decide

theorem roots_unit : ∀ a : Fin 24, rootMul 0 a = a ∧ rootMul a 0 = a := by decide

theorem roots_square : ∀ a : Fin 24, a.val % 4 ≠ 0 → rootMul a a = 12 := by decide

theorem roots_moufang_0 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 0 b) 0) c = rootMul 0 (rootMul b (rootMul 0 c)) := by decide

theorem roots_moufang_1 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 1 b) 1) c = rootMul 1 (rootMul b (rootMul 1 c)) := by decide

theorem roots_moufang_2 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 2 b) 2) c = rootMul 2 (rootMul b (rootMul 2 c)) := by decide

theorem roots_moufang_3 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 3 b) 3) c = rootMul 3 (rootMul b (rootMul 3 c)) := by decide

theorem roots_moufang_4 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 4 b) 4) c = rootMul 4 (rootMul b (rootMul 4 c)) := by decide

theorem roots_moufang_5 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 5 b) 5) c = rootMul 5 (rootMul b (rootMul 5 c)) := by decide

theorem roots_moufang_6 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 6 b) 6) c = rootMul 6 (rootMul b (rootMul 6 c)) := by decide

theorem roots_moufang_7 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 7 b) 7) c = rootMul 7 (rootMul b (rootMul 7 c)) := by decide

theorem roots_moufang_8 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 8 b) 8) c = rootMul 8 (rootMul b (rootMul 8 c)) := by decide

theorem roots_moufang_9 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 9 b) 9) c = rootMul 9 (rootMul b (rootMul 9 c)) := by decide

theorem roots_moufang_10 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 10 b) 10) c = rootMul 10 (rootMul b (rootMul 10 c)) := by decide

theorem roots_moufang_11 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 11 b) 11) c = rootMul 11 (rootMul b (rootMul 11 c)) := by decide

theorem roots_moufang_12 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 12 b) 12) c = rootMul 12 (rootMul b (rootMul 12 c)) := by decide

theorem roots_moufang_13 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 13 b) 13) c = rootMul 13 (rootMul b (rootMul 13 c)) := by decide

theorem roots_moufang_14 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 14 b) 14) c = rootMul 14 (rootMul b (rootMul 14 c)) := by decide

theorem roots_moufang_15 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 15 b) 15) c = rootMul 15 (rootMul b (rootMul 15 c)) := by decide

theorem roots_moufang_16 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 16 b) 16) c = rootMul 16 (rootMul b (rootMul 16 c)) := by decide

theorem roots_moufang_17 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 17 b) 17) c = rootMul 17 (rootMul b (rootMul 17 c)) := by decide

theorem roots_moufang_18 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 18 b) 18) c = rootMul 18 (rootMul b (rootMul 18 c)) := by decide

theorem roots_moufang_19 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 19 b) 19) c = rootMul 19 (rootMul b (rootMul 19 c)) := by decide

theorem roots_moufang_20 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 20 b) 20) c = rootMul 20 (rootMul b (rootMul 20 c)) := by decide

theorem roots_moufang_21 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 21 b) 21) c = rootMul 21 (rootMul b (rootMul 21 c)) := by decide

theorem roots_moufang_22 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 22 b) 22) c = rootMul 22 (rootMul b (rootMul 22 c)) := by decide

theorem roots_moufang_23 : ∀ b c : Fin 24,
    rootMul (rootMul (rootMul 23 b) 23) c = rootMul 23 (rootMul b (rootMul 23 c)) := by decide

/-- The Moufang identity on `μ₂₄` under `⋆`. -/
theorem roots_moufang : ∀ a b c : Fin 24, rootMul (rootMul (rootMul a b) a) c = rootMul a (rootMul b (rootMul a c)) := by
  intro a
  fin_cases a
  exacts [roots_moufang_0, roots_moufang_1, roots_moufang_2, roots_moufang_3, roots_moufang_4, roots_moufang_5, roots_moufang_6, roots_moufang_7, roots_moufang_8, roots_moufang_9, roots_moufang_10, roots_moufang_11, roots_moufang_12, roots_moufang_13, roots_moufang_14, roots_moufang_15, roots_moufang_16, roots_moufang_17, roots_moufang_18, roots_moufang_19, roots_moufang_20, roots_moufang_21, roots_moufang_22, roots_moufang_23]

theorem roots_nonassoc : rootMul (rootMul 1 2) 3 ≠ rootMul 1 (rootMul 2 3) := by decide

theorem mu12_assoc : ∀ a b c : Fin 24, a.val % 2 = 0 → b.val % 2 = 0 → c.val % 2 = 0 →
    rootMul (rootMul a b) c = rootMul a (rootMul b c) := by decide

theorem mu12_noncomm : rootMul 2 4 ≠ rootMul 4 2 := by decide

end Generations
