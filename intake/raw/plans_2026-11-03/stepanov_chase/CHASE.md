# The Stepanov chase (2026-11-03)

1. **Pinned.** Weil RH for curves in our Lean (`weil_stepanov` → `weil_conjectures_curves`, P2M) uses char p in one
   engine lemma, `hasseDeriv_X_pow_card_eq_zero` (Hasse derivatives of X^q vanish below order q, since p | C(q,b)), and in
   `FiniteField.pow_card` (Frobenius fixes the rational points). Riemann–Roch, the trace formula and the functional
   equation all have ζ versions in the repo (`riemannroch/arakelov_rr`, the Weil explicit formula, the hub).
2. **The obstruction, proved** (`StepanovChase.lean`): in characteristic 0 the lemma is false
   (`hasseDeriv_X_pow_ne_zero_charZero`). That is the single reason the curves proof does not carry to ζ.
3. **The char-0 lift, proved:** ψ^p = `expand p` on ℤ[X] lifts Frobenius for every p at once (`adams_lifts_frobenius`),
   and the collapse survives as a congruence mod p (`adams_collapse_mod_p`). This is the λ-ring / Borger 𝔽₁ structure.
4. **What a char-0 Stepanov needs, then.** The collapse only gives p-adic smallness, one prime at a time; the counting step
   needs exact vanishing. In characteristic 0 the classical replacement is the product formula: a nonzero integer has
   |N| ≥ 1, so an integer divisible by Π p^{ℓ_p} with archimedean size below Π p^{ℓ_p} is 0 (Siegel's lemma / the
   Bombieri–Pila determinant method, the char-0 descendant of Stepanov). So the target lemma for Spec ℤ is: an auxiliary
   object whose values at the prime scales are integers divisible by p^ℓ (from 3) and archimedean-small (from the Weil form /
   Arakelov Riemann–Roch). Not written; whether such an object exists for ζ's windows is the open question this chase leaves.
5. **Per level it already works:** at each Brandt level p the arithmetic is over 𝔽_{p²}, Stepanov/Weil hold, giving
   Ramanujan at every level (`es_tower`, conditional on `EichlerCorrespondence`); ζ appears only in the limit over levels.
