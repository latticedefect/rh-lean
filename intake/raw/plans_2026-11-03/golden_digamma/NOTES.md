# golden_digamma — "why we have complex harmonics of phi from digamma" (2026-11-03)

`GoldenDigamma.lean` (one file, `import Mathlib` only, namespace `RH.Plans.GoldenDigamma`, intake / not built). Checked with
lean-lsp (no errors, no warnings, no `sorry`); `lean_verify` on `imageSum_five_eq_resolvent_trace`, `periods_golden`,
`ellipticKernel_five`, `gR_harmonic_factor`, `goldE8_golden`, `digamma_two_fifths_of_gauss`: `propext`, `Classical.choice`,
`Quot.sound` only. Intake files are not modules, so `imageSum` (RHS of `ellipticKernel_imageSum`), `ellipticKernel` and `goldE8`
are copied verbatim; `ellipticKernel_imageSum`, `golden_split`, `two_shells`, `proj_order_five` are cited by name, not reproved.
`compute/sage/wick_zeta5.sage` does not exist; the file is `intake/raw/thesis_rh/review_checks_2026-10-19/openai_quasi_rh/wick_zeta5.sage`
(read, not run).

## Proved
1. `cos(2π/5) = φ⁻¹/2 = (√5-1)/4`, `cos(4π/5) = -φ/2` (from `Real.cos_pi_div_five`). `imageSum n` expanded at n = 3, 4, 5, 6.
2. Order 5: the image sum is `(2/5)(H₁ + H₂)` with `H₁ = U + V√5`, `H₂ = U - V√5`, `U, V` rational functions of `cosh x`, `cosh(x/2)`
   (`imageSum_five_orbits`, `harmonic_golden_pair`); `√5 ↦ -√5` swaps the orbits k = {1,4}, {2,3}. The total is
   `(4/5) cosh(x/2)(cosh x + 1/4)/(cosh² x + cosh x/2 - 1/4)`, no φ (`imageSum_five_rational`).
3. ζ₅ periods `ζ+ζ⁴ = φ⁻¹`, `ζ²+ζ³ = -φ` (`periods_golden`, `periods_eq_cos`); sum -1, product -1; Frobenius at 2 swaps them
   (`frobenius_two_swaps`). This is `gross_waldspurger` I6 / `wick_zeta5` with the periods identified with the harmonics.
4. `OrderLadder`: `s = 4cos²(πk/n) = 2 + 2cos(2πk/n)`: 1, 2, 3 for n = 3, 4, 6 and `φ²`, `φ⁻²` for n = 5; `s²-3s+1 = G²+G-1` at `s = G+2`.
5. E8: `goldE8² + goldE8 - 1 = 0`, trace -4 (`decide +kernel`); `(c - G/2)⁻¹ = a + bG` explicitly; **`imageSum 5 x = (cosh(x/2)/10)·tr (c - G/2)⁻¹`**
   with `c = cosh x` (`imageSum_five_eq_resolvent_trace`); `(G - 2cos(2π/5))(G - 2cos(4π/5)) = 0` (`gR_harmonic_factor`).
6. `r`-space (`ellipticKernel_five`): `K₅(r) = (cosh(3πr/5) + φ⁻¹ cosh(πr/5)) / (5 sin(π/5) cosh πr)`; `sin(2π/5) = φ sin(π/5)`,
   `sin(π/5)² = (5-√5)/8`, `sin(π/5) sin(2π/5) = √5/4`. Closed forms of `K₃, K₄, K₆` (`√3`, `√2`, `√3`).
7. Gauss at q = 5: named `GaussDigamma q p` (Mathlib has `digamma` only at 1 and 1/2, no Gauss/multiplication theorem). The `log sin`
   part reduces: `gaussLogSum 5 1 = -log sin(π/5) - φ log φ`, `gaussLogSum 5 2 = -log sin(π/5) + φ⁻¹ log φ`; coefficients `-φ` and `φ⁻¹`
   are Galois conjugate (`-ψ = φ⁻¹`). Numerics (python, throwaway): `ψ(1/5) = -5.2890398966`, `ψ(2/5) = -2.5613845446` match these closed forms to 1e-13.
8. cos(2π/3), cos(2π/4), cos(2π/6) rational; cos(2π/5), cos(4π/5) irrational.

## Corrections to the planner's reading
* "n = 4: ℚ(√2), n = 3, 6: ℚ(√3)" is true of the **r-space Fourier coefficients** `1/sin(πk/n)`, not of the image-sum harmonics: those are
  rational for n = 3, 4, 6 and φ-valued only at n = 5 (crystallographic restriction; n = 8, 10, 12 are the next, quadratic).
* In r-space at n = 5, φ is the **ratio** of the two frequency weights; `sin(π/5)` itself has degree 4 over ℚ.
* The full order-5 image sum has no φ (it is the sum over a Galois orbit); φ shows when the harmonics are kept apart.

## Is "φ from digamma" this mechanism?
Partly, and not through digamma at complex argument.
* The exact finite object (image sum, kernel) is elementary (cosh, sin, cos); **no digamma appears at finite n.** Digamma enters only in
  `n → ∞` (`ellipticKernel_limit`: Riemann sum → `-(1/π)[Re ψ(½+ir) + log 2π]`), where n, hence the order-5 harmonic, has dropped out.
  `ψ(½+ir)` and the arch kernel `Re ψ(¼+iτ/2) - log π` are at non-rational arguments, where Gauss's theorem gives nothing and no φ is present.
* So the true statement is: **φ is the n = 5 harmonic of the complex-time image sum** (proved), and the same Z/5 Gauss-period pair `{φ⁻¹, -φ}`
  is what Gauss's digamma theorem puts in front of `log sin(πk/5)` in `ψ(p/5)` at the **real rational** points p/5 (reduction proved, theorem named).
  The two are both Fourier data of ℤ/5 (cos(2πkp/5) coefficients), the same pair and the same field ℚ(√5); no theorem here derives one from the other.
* Same pair as E8's G: yes as numbers (eigenvalues `φ⁻¹, -φ` of `C⁶+C⁻⁶`, each on a 4-space = 2 per k in 1..4; `tr G = -4 = 2·2·Σ cos(2πk/5)`),
  proved as a trace identity. Not shown: that E8's Z/5 (`C⁶`) and the elliptic point's Z/5 (rotation of the β = 2π circle) are the same action; they only share the character values.
