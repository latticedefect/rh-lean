# family_door

`FamilyDoor.lean`, namespace `RH.FamilyDoor`. It compiles with no errors or warnings (`LEAN_NUM_THREADS=4 lake env lean`).
`#print axioms` (in `scratch/Axioms.lean`) prints `[propext, Classical.choice, Quot.sound]` for every final theorem.
Imports: `Vendor.Whole.Nov20.GzDoor`, `Theorems.Thm_RH_OneSided_landau_core_Z`,
`Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_real`, plus Mathlib. Not sealed, not committed.

## What is proved

Layer 1, any real bounded coefficient sequence `c` with `|c n| ≤ M`:
- `SC_eq_GintC`: Abel summation. `Σ_{n≤x} Λ(n)c(n)(x/n−1) − a x log x + A x = x(∫₁^x eC + A)`.
- `tailMellin_rC`: the reader's transform is `(L(Λc,s)/s − a/(s−1))/(s−1) + A/(s−1)` on `Re s > 2`.
- `ne_zero_of_coeff_bound`, the general door. Its hypotheses: `Z` is entire with no real zero right of 1/2;
  `L(Λc,s) = −Z′/Z + a/(s−1)` on `Re s > 2`; `−Z′(1) + (A−a)Z(1) = 0`; and a one-sided bound
  `σ·(sum) ≤ C x^{1/2+ε}` for every ε. It concludes `Z s ≠ 0` on `Re s > 1/2`. The proof goes
  `R = dslope(−Z′ + (As−a)Z) 1`, then `landau_core_Z` with `D = id`, then the local ODE `Z′ = qZ` at a zero (as in GzDoor).

Layer 2, conjugate characters (not in Mathlib):
- `LFunction_inv_eq_conj`: `L(ψ⁻¹, s) = conj L(ψ, conj s)` for `ψ ≠ 1`. It is proved through the identity theorem from `Re s > 1`.
- `deriv_LFunction_inv` and `logDeriv_LFunction_inv_one`: at `s = 1` the two logarithmic derivatives are conjugate.

Layer 3, the family. `χ i : DirichletCharacter ℂ (N i)`, `[∀ i, NeZero (N i)]`, `χ i ≠ 1`, `a0 : ℕ`, `a : ι → ℕ`:
- `Schi`, `gChi` and `Gm` as specified. `cfam = a0 + Σ aᵢ·2Re χᵢ`, `Afam = a0(1+γ) + Σ aᵢ·2Re(L′/L(1,χᵢ))`,
  `Zfam = zetaReg^{a0} · Π (L(χᵢ)L(χᵢ⁻¹))^{aᵢ}`.
- `Gm_eq`: `Gm = SC cfam − a0 x log x + Afam x`.
- `Zfam_rel`: `L(Λ cfam, s) = −Zfam′/Zfam + a0/(s−1)` on `Re s > 2`.
- `Zfam_one`: the pole cancels. `−Zfam′(1) + (Afam − a0)Zfam(1) = 0`.
- `Zfam_real_ne_zero`: this is the only use of `hreal`.
- `Zfam_ne_zero_of_Gm_bound_of_real`: the door with the real-axis input stated on `Zfam` alone. It does not use `hreal`.
- `riemannHypothesis_of_Gm_bound`: the target. Its conclusion is `RiemannHypothesis ∧ ∀ i, a i ≠ 0 → ∀ s, 1/2 < s.re → L(χ i) s ≠ 0`.
- `riemannHypothesis_of_Gm_le_rpow`: their form, `∀ θ > 1/2, eventually Gm y ≤ y^θ`.
- `riemannHypothesis_of_one_char_bound`: one character with weights `(a0, a1)`.

## Hypotheses
- `σ = 1 ∨ σ = −1`, plus the one-sided bound for every ε > 0.
- `1 ≤ a0`. ζ must sit in `Z`, otherwise RH cannot be read off.
- `χ i ≠ 1`. This makes each `L(χᵢ)` entire and `L(1,χᵢ) ≠ 0`.
- `hreal : ∀ i t, 1/2 < t < 1 → L(χ i) t ≠ 0`. It is used only in `Zfam_real_ne_zero`. To remove it for σ = 1, prove
  `∀ t > 1/2, Zfam t ≠ 0` and call `Zfam_ne_zero_of_Gm_bound_of_real`.

## Not done
- Zero-freeness of `L(χᵢ)` comes only for `aᵢ ≠ 0`. A character with weight 0 is not a factor of `Z`.
- The weights are natural numbers, as in the brief. Real weights would need `Z` with complex powers.
- Not sealed, and no door row was written in the DAG or backlog. That was outside this brief.

## AlpoClose's input from the family door
Imports `Vendor.Whole.Nov20.AlpoClose` (plus Mathlib's `DirichletCharacter.Orthogonality`, `LSeries.DirichletContinuation`).
- `everyCharacter_of_char_bounds`: hypotheses, for every modulus `N` and every `χ ≠ 1` mod `N`: (1) the bound from above
  `Gz x + 2 Re gChi(χ, x) ≤ C x^{1/2+ε}` for all large `x`, every `ε > 0`; (2) `L(χ, t) ≠ 0` on `(1/2, 1)`. Conclusion:
  `RH.AlpoClose.EveryCharacter`. Nontrivial `χ`: `riemannHypothesis_of_one_char_bound` with `a0 = a1 = 1`, `σ = 1`.
  Trivial `χ`, `s ≠ 1`: `LFunctionTrivChar_eq_mul_riemannZeta`, Euler factors nonzero for `Re s > 0`, and `ζ(s) ≠ 0` from RH,
  where RH comes from the same hypotheses at one nontrivial character mod 3 (`exists_ne_one_mod_three`); no extra `Gz` hypothesis.
- `widen_core_ge_three_of_char_bounds`: the same hypotheses give `widen_core_ge_three`'s conclusion at every `n ≥ 3`, through
  `RH.AlpoClose.widen_core_ge_three_of_everyCharacter`.
- Helpers: `one_sub_prime_cpow_ne_zero_of_re_pos`, `riemannZeta_ne_zero_of_rh`.
- `#print axioms` (`scratch/AxiomsEvery.lean`): `[propext, Classical.choice, Quot.sound]` for both. Not sealed, not committed.
