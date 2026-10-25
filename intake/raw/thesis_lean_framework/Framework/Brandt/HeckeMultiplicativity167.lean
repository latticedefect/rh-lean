import Framework.Brandt.BrandtMatrix167

/-!
# `HeckeMultiplicativity167` — composite spin counts FACTOR: $T_{mn} = T_m T_n$ on
the real Brandt matrices at level 167

## What this file does

Ch14 receipt `039` (`experiments/sage/ch14_number_theory/039_spin_string_multiplicativity.sage`)
verified, with exact Sage asserts on `BrandtModule(167)`, the operator content of the
framework's **folding axiom** ("primes are the unfoldable cycles; composites factor"):
Hecke multiplicativity $T_{mn} = T_m T_n$ for $(m,n)=1$ and the overtone recursion
$T_{p^2} = T_p^2 - p\cdot I$. This file ports those identities to Lean as
`native_decide` theorems **about the actual $15\times15$ integer matrices** — the
`BrandtMatrix167` standard (real `Matrix (Fin 15) (Fin 15) ℤ` arithmetic, not
hardcoded scalars). The von Mangoldt support of the explicit formula (ledger lags at
prime powers only) is the corollary of exactly these identities through $-\zeta'/\zeta$;
ch14 receipt `034d` measures the same fact inside the Connes compression (the
unit-orbit telescope). The physical reading (prime = irreducible spin-string count of
the Myers-Perry cell) lives in ch14 and ch4 — identification-grade there, not here.

## Provenance of the matrices

All matrices are `BrandtModule(167).hecke_matrix(n)` — verbatim Sage output,
re-verified at transcription time (the factorization/overtone/commutation asserts all
pass in Sage before the paste; see receipt `039` and the generation one-liner in the
session log 2026-06-10). $B_2(167)$ and $B_3(167)$ are imported from
`BrandtMatrix167.lean`.

## The theorems

- **Factorization** (coprime): $T_{15}=T_3T_5$, $T_{14}=T_2T_7$, $T_{21}=T_3T_7$,
  $T_{35}=T_5T_7$ — composite channels carry NO independent content.
- **Overtones** (prime powers): $T_4 = T_2^2 - 2I$, $T_9 = T_3^2 - 3I$ — the $p^m$
  lags are the same irreducible string's overtones, which is why the von Mangoldt
  weight is $\Lambda(p^m) = \log p$ (the $m$-independence measured at $10^{-7}$
  relative in receipt `034d`).
- **Commutation**: $T_2T_3 = T_3T_2$, $T_5T_7 = T_7T_5$ — one simultaneous spectral
  theory (the Hecke algebra is commutative at level 167 on these channels).
- **Regularity** (Eichler): $T_5\mathbf{1} = 6\cdot\mathbf{1}$, $T_7\mathbf{1} =
  8\cdot\mathbf{1}$ — the photon eigenvalue $q+1$ at every prime channel.

## Tier discipline

- The matrices: **theorem-grade transcriptions** of Sage `BrandtModule` output.
- The identities below: **theorem-grade** — `native_decide` on real matrix products.
- "Folding axiom", "spin-string", von Mangoldt readings: **identification-grade**,
  in ch14 §14.5.2 / README receipt blocks 039/034d — not claimed here.

## Source pointers

- Receipt `039_spin_string_multiplicativity.sage` (+ `_out/`); ch14 README "Receipt
  039" block; capstone `proof_classical_rh.md` §13.5; ch13 §13.1 folding-axiom
  addendum (2026-06-10).
-/

namespace Framework.Brandt

open Matrix

/-- $T_4(167) = $ `BrandtModule(167).hecke_matrix(4)` (verbatim Sage output). -/
def B4_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1,2,2,2,0,0,0,0,0,0,0,0,0,0,0;
     1,2,0,0,1,0,1,0,0,1,0,1,0,0,0;
     1,0,3,1,0,0,0,0,0,0,1,0,1,0,0;
     1,0,1,1,0,2,0,1,1,0,0,0,0,0,0;
     0,1,0,0,1,0,2,1,0,0,1,0,0,1,0;
     0,0,0,2,0,1,0,1,1,1,0,0,0,0,1;
     0,1,0,0,2,0,1,0,1,0,1,0,0,1,0;
     0,0,0,1,1,1,0,1,1,0,0,0,0,1,1;
     0,0,0,1,0,1,1,1,1,0,0,0,0,1,1;
     0,1,0,0,0,1,0,0,0,1,0,1,2,0,1;
     0,0,1,0,1,0,1,0,0,0,1,0,1,1,1;
     0,3,0,0,0,0,0,0,0,3,0,1,0,0,0;
     0,0,1,0,0,0,0,0,0,2,1,0,3,0,0;
     0,0,0,0,1,0,1,1,1,0,1,0,0,1,1;
     0,0,0,0,0,1,0,1,1,1,1,0,0,1,1]

/-- $T_5(167)$ — the weak-channel Brandt matrix (6-regular). -/
def B5_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![2,0,0,0,0,0,0,2,2,0,0,0,0,0,0;
     0,2,0,0,1,0,1,0,0,0,0,0,0,2,0;
     0,0,0,2,0,2,0,1,1,0,0,0,0,0,0;
     0,0,2,2,0,0,0,0,0,0,0,0,0,0,2;
     0,1,0,0,0,0,1,0,0,1,1,1,0,0,1;
     0,0,2,0,0,2,0,0,0,0,2,0,0,0,0;
     0,1,0,0,1,0,0,0,0,1,1,1,0,0,1;
     1,0,1,0,0,0,0,0,1,1,0,0,1,1,0;
     1,0,1,0,0,0,0,1,0,1,0,0,1,1,0;
     0,0,0,0,1,0,1,1,1,0,2,0,0,0,0;
     0,0,0,0,1,2,1,0,0,2,0,0,0,0,0;
     0,0,0,0,3,0,3,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0,0,2,2;
     0,2,0,0,0,0,0,1,1,0,0,0,2,0,0;
     0,0,0,2,1,0,1,0,0,0,0,0,2,0,0]

/-- $T_7(167)$ — the gravity-channel Brandt matrix (8-regular). -/
def B7_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,0,0,0,0,0,0,0,0,0,0,4,2,2;
     0,0,0,0,0,0,0,1,1,2,1,0,2,0,1;
     0,0,2,0,1,0,1,0,0,1,1,0,2,0,0;
     0,0,0,0,0,1,0,1,1,2,2,0,0,1,0;
     0,0,1,0,0,1,2,0,1,0,1,0,0,1,1;
     0,0,0,1,1,2,1,0,0,0,0,1,0,0,2;
     0,0,1,0,2,1,0,1,0,0,1,0,0,1,1;
     0,1,0,1,0,0,1,0,3,0,0,0,0,1,1;
     0,1,0,1,1,0,0,3,0,0,0,0,0,1,1;
     0,2,1,2,0,0,0,0,0,3,0,0,0,0,0;
     0,1,1,2,1,0,1,0,0,0,2,0,0,0,0;
     0,0,0,0,0,3,0,0,0,0,0,2,3,0,0;
     2,2,2,0,0,0,0,0,0,0,0,1,1,0,0;
     1,0,0,1,1,0,1,1,1,0,0,0,0,2,0;
     1,1,0,0,1,2,1,1,1,0,0,0,0,0,0]

/-- $T_9(167)$. -/
def B9_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1,0,0,0,0,0,0,2,2,2,0,0,2,4,0;
     0,1,1,0,1,0,1,2,2,0,1,0,2,0,2;
     0,1,1,0,1,2,1,1,1,2,0,0,0,0,3;
     0,0,0,3,1,1,1,0,0,0,2,1,2,2,0;
     0,1,1,1,1,2,2,0,1,2,0,0,1,0,1;
     0,0,2,1,2,2,2,0,0,2,2,0,0,0,0;
     0,1,1,1,2,2,1,1,0,2,0,0,1,0,1;
     1,2,1,0,0,0,1,1,3,0,1,0,2,0,1;
     1,2,1,0,1,0,0,3,1,0,1,0,2,0,1;
     1,0,2,0,2,2,2,0,0,1,0,0,0,2,1;
     0,1,0,2,0,2,0,1,1,0,4,2,0,0,0;
     0,0,0,3,0,0,0,0,0,0,6,1,0,3,0;
     1,2,0,2,1,0,1,2,2,0,0,0,1,1,0;
     2,0,0,2,0,0,0,0,0,2,0,1,1,5,0;
     0,2,3,0,1,0,1,1,1,1,0,0,0,0,3]

/-- $T_{14}(167)$. -/
def B14_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,0,0,0,0,0,2,2,4,2,0,8,2,4;
     0,0,2,0,1,1,1,1,1,3,3,0,6,3,2;
     0,2,1,2,0,3,0,1,1,5,1,2,5,0,1;
     0,0,2,0,2,2,2,2,2,2,3,0,2,2,3;
     0,1,0,2,2,3,1,4,1,2,2,1,0,2,3;
     0,1,3,2,3,2,3,1,1,0,4,0,0,2,2;
     0,1,0,2,1,3,2,1,4,2,2,1,0,2,3;
     1,1,1,2,4,1,1,5,1,0,1,0,0,4,2;
     1,1,1,2,1,1,4,1,5,0,1,0,0,4,2;
     2,3,5,2,2,0,2,0,0,1,3,1,3,0,0;
     1,3,1,3,2,4,2,1,1,3,0,1,0,0,2;
     0,0,6,0,3,0,3,0,0,3,3,0,6,0,0;
     4,6,5,2,0,0,0,0,0,3,0,2,2,0,0;
     1,3,0,2,2,2,2,4,4,0,0,0,0,2,2;
     2,2,1,3,3,2,3,2,2,0,2,0,0,2,0]

/-- $T_{15}(167)$. -/
def B15_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,4,0,2,8,2,0,0,4,4,0,0,0,0;
     0,2,0,2,3,0,3,1,1,2,4,2,2,0,2;
     2,0,2,4,1,2,1,2,2,2,0,0,4,2,0;
     0,2,4,4,0,0,0,2,2,0,0,0,2,2,6;
     1,3,1,0,2,0,1,1,2,2,1,1,1,5,3;
     4,0,2,0,0,0,0,4,4,2,0,0,2,4,2;
     1,3,1,0,1,0,2,2,1,2,1,1,1,5,3;
     0,1,2,2,1,4,2,2,2,1,5,1,0,0,1;
     0,1,2,2,2,4,1,2,2,1,5,1,0,0,1;
     2,2,2,0,2,2,2,1,1,4,0,0,2,4,0;
     2,4,0,0,1,0,1,5,5,0,2,0,4,0,0;
     0,6,0,0,3,0,3,3,3,0,0,0,6,0,0;
     0,2,4,2,1,2,1,0,0,2,4,2,0,0,4;
     0,0,2,2,5,4,5,0,0,4,0,0,0,0,2;
     0,2,0,6,3,2,3,1,1,0,0,0,4,2,0]

/-- $T_{21}(167)$. -/
def B21_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,2,2,6,4,4,4,0,0,0,4,2,0,0,4;
     1,3,3,2,3,4,3,2,2,3,2,0,0,2,2;
     1,3,2,2,3,2,3,4,4,1,1,0,2,2,2;
     3,2,2,1,1,2,1,3,3,4,4,1,1,4,0;
     2,3,3,1,2,1,1,2,4,2,2,1,3,2,3;
     2,4,2,2,1,0,1,3,3,0,0,1,5,4,4;
     2,3,3,1,1,1,2,4,2,2,2,1,3,2,3;
     0,2,4,3,2,3,4,0,1,4,2,1,2,1,3;
     0,2,4,3,4,3,2,1,0,4,2,1,2,1,3;
     0,3,1,4,2,0,2,4,4,2,3,0,2,2,3;
     2,2,1,4,2,0,2,2,2,3,0,0,4,6,2;
     3,0,0,3,3,3,3,3,3,0,0,2,3,6,0;
     0,0,2,1,3,5,3,2,2,2,4,1,0,3,4;
     0,2,2,4,2,4,2,1,1,2,6,2,3,1,0;
     2,2,2,0,3,4,3,3,3,3,2,0,4,0,1]

/-- $T_{35}(167)$. -/
def B35_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,4,0,4,2,0,2,6,6,0,0,0,8,8,8;
     2,0,2,2,4,2,4,5,5,4,4,0,4,6,4;
     0,2,0,4,3,6,3,5,5,4,4,2,0,4,6;
     2,2,4,0,4,6,4,4,4,6,6,0,4,2,0;
     1,4,3,4,4,6,2,3,2,5,4,2,5,1,2;
     0,2,6,6,6,4,6,0,0,2,6,2,4,0,4;
     1,4,3,4,2,6,4,2,3,5,4,2,5,1,2;
     3,5,5,4,3,0,2,4,1,4,1,1,7,5,3;
     3,5,5,4,2,0,3,1,4,4,1,1,7,5,3;
     0,4,4,6,5,2,5,4,4,0,6,0,0,4,4;
     0,4,4,6,4,6,4,1,1,6,2,2,0,2,6;
     0,0,6,0,6,6,6,3,3,0,6,0,0,6,6;
     4,4,0,4,5,4,5,7,7,0,0,0,0,6,2;
     4,6,4,2,1,0,1,5,5,4,2,2,6,2,4;
     4,4,6,0,2,4,2,3,3,4,6,2,2,4,2]

/-- **$T_{15} = T_3 T_5$** — the 15-channel factors into the 3- and 5-channels:
    a composite spin count carries no independent content (receipt `039`, exact). -/
theorem t15_eq_t3_mul_t5 : B15_167 = B3_167 * B5_167 := by native_decide

/-- **$T_{14} = T_2 T_7$**. -/
theorem t14_eq_t2_mul_t7 : B14_167 = B167 * B7_167 := by native_decide

/-- **$T_{21} = T_3 T_7$**. -/
theorem t21_eq_t3_mul_t7 : B21_167 = B3_167 * B7_167 := by native_decide

/-- **$T_{35} = T_5 T_7$**. -/
theorem t35_eq_t5_mul_t7 : B35_167 = B5_167 * B7_167 := by native_decide

/-- **The overtone recursion at $p=2$**: $T_2^2 = T_4 + 2\cdot I$, i.e.
    $T_{p^2} = T_p^2 - p I$ — the $p^m$ channel is the same irreducible string's
    overtone (why $\Lambda(p^m) = \log p$). -/
theorem t2_sq_eq_t4_plus_two :
    B167 ^ 2 = B4_167 + (2 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by native_decide

/-- **The overtone recursion at $p=3$**: $T_3^2 = T_9 + 3\cdot I$. -/
theorem t3_sq_eq_t9_plus_three :
    B3_167 ^ 2 = B9_167 + (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by native_decide

/-- **The channels commute**: $T_2 T_3 = T_3 T_2$ — one simultaneous spectral theory. -/
theorem t2_t3_commute : B167 * B3_167 = B3_167 * B167 := by native_decide

/-- $T_5 T_7 = T_7 T_5$. -/
theorem t5_t7_commute : B5_167 * B7_167 = B7_167 * B5_167 := by native_decide

/-- **Eichler regularity at $q=5$**: the photon eigenvalue $q+1=6$ on the uniform mode. -/
theorem b5_167_six_regular :
    B5_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (6 : ℤ)) := by native_decide

/-- **Eichler regularity at $q=7$**: the photon eigenvalue $q+1=8$ on the uniform mode. -/
theorem b7_167_eight_regular :
    B7_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (8 : ℤ)) := by native_decide

end Framework.Brandt
