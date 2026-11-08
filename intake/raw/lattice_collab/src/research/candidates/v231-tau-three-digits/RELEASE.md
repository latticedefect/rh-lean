# V231 — three-digit octavian carry (structural, no RH node)

**Status:** independently Lean verified at its stated scope. Structural only; it moves no RH node and supplies no signed bound. Namespace `DesertOctavian.V231`, module `TauThreeDigits`. Definitions: `assoc a b c := star (star a b) c

- star a (star b c)`; `mmul M P := Matrix.of fun i j => star (M i 0) (P 0 j) + star (M i 1) (P 1 j)` (2x2 octavian matrix product); `A x := !![x, e0; e0, 0]` (digit matrix); `Phi M := polar (assoc (M 0 0) (M 0 1) (M 1 0)) (M 1 1)`, with V228 `polar` and `e0` (`e0_eq_v224`).

- `tau_three_digits`: for every CommRing and all a b c, `-Phi (mmul (A a) (mmul (A b) (A c))) = normSq b * normSq (assoc a b c)` (right-nested, no hypotheses); `phi_right_orient` exposes the associator vector: `Phi = normSq b * polar (assoc a b c) (star a (star b c))`; `carry_vector_right`.

- `tau_other_bracket`: `Phi (mmul (mmul (A a) (A b)) (A c)) = normSq b * normSq (assoc a b c)` (sign flips with the bracketing); `mmul_bracket_sub` (the two products differ by !![assoc a b c,0;0,0]), `phi_bracket_neg`, `phi_left_orient`, `carry_vector_left`.

- Over the reals: `tau_three_digits_nonneg`, and `tau_three_digits_eq_zero_iff`: zero iff b = 0 or assoc a b c = 0; the same for the other bracketing.

- On original octavians: `tau_three_digits_octavian`: -Phi = latticeN d * latticeN (assocC c d e) as an integer (power of 12 is 12^0), with assocC built from latticeProduct; `tau_octavian_integer_nonneg`, `tau_octavian_integer_eq_zero_iff`.

- Controls: `carry_zero_of_assoc_zero`, `carry_zero_controls` (two equal digits, or a scalar digit). Length 3 only: by the V230 exact computation, tau >= 0 fails at length >= 4 (tau = -1 on actual cusps; tau >= -1 sharp), which this unit does not address. The original star, normSq, octConj, octB, latticeVec, physicalVec, latticeN and latticeProduct are unchanged. The audit covers 112 defining-module constants with standard axioms only at default limits, no decide/native_decide. Suppliers PageQuadratic (V224) and ProductBlindness (V228) enter the author build as hash-verified committed objects; the independent reviewer recompiled both byte-identically and rebuilt all 12 author targets byte-identically. No signed G/H bound, growing-height statement or RH implication follows.
