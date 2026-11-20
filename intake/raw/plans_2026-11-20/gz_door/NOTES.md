# gz_door — Landau's one-sided door for the Guinand–Weil sum `Gz` (2026-11-20)

Tom: "yes" (write the door from the alpo.ge tree's input to our RH). `GzDoor.lean` (`RH.GzDoor`, 30 theorems, standard
axioms, sealed whole).

* `Gz(x) = Σ_{n≤x} Λ(n)(x/n − 1) − x log x + (1 + γ)x`, the alpo.ge tree's `Formalism.StatementOC.Gz`: the quantity its
  engine `Level.ChebyshevGrowthImpliesZeroFree` bounds at the trivial character.
* `Gz_eq_Gint`: `Gz x = x (∫₁^x (ψ(t) − t)/t² dt + 1 + γ)` for `x ≥ 1` (Mathlib's Abel summation).
* `tailMellin_rG`: the reader `Gz(x) x^{−1/2}` has transform `L(Λ, s)/(s(s−1)) − 1/(s−1)² + (1+γ)/(s−1)` (`tail_primitive`,
  `LSeries_eq_mellinCont`, `∫₁^∞ t^{−s} = 1/(s−1)`).
* `deriv_zetaReg_one`: `zetaReg′(1) = γ` (Mathlib's `ζ(s) − 1/(s−1) → γ`), so `R₀ = −zetaReg′ + ((1+γ)s − 1) zetaReg`
  vanishes at `1` and `Rg = dslope R₀ 1` is entire; `rel_rG`: `s · zetaReg · (transform) = Rg`.
* **`riemannHypothesis_of_Gz_bound`**: a one-sided bound `σ · Gz(x) ≤ C x^{1/2+ε}` for one sign and every `ε > 0` gives
  Mathlib's `RiemannHypothesis`, through `landau_core` (`Vendor.Nov15.OneSidedGeneral`) and the local ODE
  `zetaReg′ = q · zetaReg` at a zero `s₀ ≠ 1`. (The multiplier `s(s−1)` vanishes at `1`; the right side does too, so the door
  works with `D = s` and `Rg = R₀/(s−1)` and needs no `N(s₀) ≠ 0` as `zetaReg_ne_zero_of_oneSided_general` does.)

Reading: the input is the one the alpo.ge tree proves from its cyclotomic counts (Ш lengths over the 2-power cyclotomic tower,
`explicit_formula_error_of_host_conditions`), so their mechanism now meets our path at this door: their count gives the
one-sided bound, this door gives RH. Like every door, the input is RH-strength; the content is in supplying it.
