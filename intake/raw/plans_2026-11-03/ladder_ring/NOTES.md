# ladder_ring: the level-one ladder on the E8 footing

File: `LadderRing.lean` (imports `Vendor.Nov02.DLadder` for the sealed `thetaE8MF_eq_E4_vendored`; Mathlib 0df444a otherwise).
Checked with lean-lsp (no `lake build`): no diagnostics; `lean_verify` on the final theorems of each part gives `propext, Classical.choice, Quot.sound` only.

## Bridge (proved)
The sphere-packing port is a `module` package that is not built here, so `portE4`, `portE6`, `portDelta` are verbatim copies of its definitions
(`(1/2) • eisensteinSeriesMF _ 0`, and the product `q ∏ (1 − q^(n+1))^24`).
`portE4_eq`, `portE6_eq`: equal to Mathlib's `ModularForm.E₄`, `E₆` as functions, by `rfl` (Mathlib's `E` is the same `(1/2) • eisensteinSeriesMF` plus a `copy` along `Γ(1) = 𝒮ℒ`).
`portDelta_eq`: the port's product `Δ` is Mathlib's `ModularForm.discriminant` (via `discriminant_eq_q_prod`).
`portDelta_eq_one_div_1728`: the port's `Delta_apply_eq_one_div_1728_mul_E4_pow_three_sub_E6_sq`, reproved on the port's own objects.
The port's own proof of that identity is not reused: Mathlib now has it (`ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq`).

## E8 footing (proved)
* `discriminant_eq_thetaE8_cube_sub_E6_sq`: `Δ z = (Θ_E8(z)^3 − E₆(z)^2) / 1728`, with `thetaE8MF` the sealed theta.
* `..._graded`: the same in `⨁ k, M_k(𝒮ℒ)`.
* `levelOne_generated`: every level-one modular form `f` of any weight is `f(z) = P(Θ_E8(z), E₆(z))` for a polynomial `P ∈ ℂ[X₀, X₁]`
  (existence only; independence of `Θ_E8`, `E₆` is not proved). Proof: the ladder `f ↦ (f − f(∞) Θ^a E₆^b)/Δ` using Mathlib's `discriminantEquiv`
  and `toCuspForm`; weights `<0`, odd, `2` are zero, weight `0` is constant.

## Coefficients
Analytic, all `n` (Mathlib `qExpansion 1`):
* `qExpansion_E4_coeff`, `qExpansion_E6_coeff`: `e4c`, `e6c` (`1`, `240 σ₃(n)`; `1`, `−504 σ₅(n)`).
* `qExpansion_discriminant_coeff`: `[qⁿ]Δ = ((E₄³)_n − (E₆²)_n)/1728`, `cube4`/`sq6` the Cauchy products of `e4c`/`e6c`.
* `qExpansion_leech_coeff`: `[qⁿ](Θ_E8³ − 720Δ) = (E₄³)_n − 720 · [qⁿ]Δ`.
Finite evaluations (`decide +kernel`), through `q^11`:
* `tau_exact`, `tau_values`: `1728 ∣ (E₄³ − E₆²)_n` and `τ(0..11) = 0, 1, −24, 252, −1472, 4830, −6048, −16744, 84480, −113643, −115920, 534612`.
* `leech_values`: `E₄³ − 720Δ = 1 + 0q + 196560 q² + 16773120 q³ + 398034000 q⁴ + 4629381120 q⁵ + 34417656000 q⁶ + 187489935360 q⁷ + …`
  (matches `Thermo47.leech_shells`: 0, 196560, 16773120, 398034000).
* `qExpansion_leech_first_four`: the same four coefficients for the analytic `qExpansion 1 leechForm`, `leechForm = Θ_E8³ − 720Δ`.
* `jm_times_delta`: `(Δ/q) · (q(j − 720)) = E₄³ − 720Δ` through `q^10`, with `jm = 1, 24, 196884, 21493760, 864299970, …` literal; i.e. `(E₄³ − 720Δ)/Δ = q⁻¹ + 24 + 196884 q + 21493760 q² + …`.
  The triangular system is determined by the constant term of `Δ/q` (`= 1`), so the literal `jm` is the unique solution through that order.
* `p24_inverse`: `p24` = `1, 24, 324, 3200, 25650, …` inverts `Δ/q`; so `1/Δ = q⁻¹ + 24 + 324 q + 3200 q² + …`.
* `jm_eq_p24_mul_leech`, `coefficient_196884`: `196884 = p24 2 · 1 + p24 1 · 0 + p24 0 · 196560 = 324 + 196560 = 196883 + 1`.
  Exactly: the `324` is the coefficient of `q¹` in `1/Δ` (index `2` in `p24 = q · (1/Δ)`); `196560 = leechc 2`; `196883 + 1` is arithmetic only.

## Not proved
* That `E₄³ − 720Δ` is the theta series of the Leech lattice (only the coefficient match with the shell counts of `Thermo47.leech_shells`).
* That `196883` is the dimension of a Monster representation, and that `j − 720`'s coefficients are Monster-module dimensions.
* That `jm`, `p24` literals are the coefficients to all orders (finite check through `q^10`); the all-orders statement `j = E₄³/Δ` has no coefficient API here.
* Algebraic independence of `Θ_E8` and `E₆` (so `P` in `levelOne_generated` is not claimed unique).
