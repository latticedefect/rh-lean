# The scattering door: ζ's zeros as resonances of SL₂(ℤ)\ℍ (2026-11-01)

Tom: "this is it.. chase hard", "Riemann has gravity, we are squeezing the primes to the line".

File: `Scattering.lean` (1226 lines, namespace `RH.Paths.Scattering`). It imports sealed Vendor modules only
(`XiConj`, `GraphCasimir`, `RealZeros`, `Ramanujan167`) plus targeted Mathlib. Checked with the LSP and with
`lake env lean --stdin` (about 9 s). No `lake build`, nothing installed, nothing written outside this folder.

## Sources read
* Thesis (read-only) `RHClose/AutomorphicScattering.lean`: φ's zeros in the wedge `3/4 < Re s < 1`,
  `rh_iff_scattering_zero_free_wedge`. That is the numerator side of the same door. This file uses the pole side.
* Thesis `FLTPort/Def_AutomorphicForm_EisensteinScattering.lean` (FLT import): the same φ (`eisensteinScattering`).
  It proves `φ(s)φ(1−s) = 1` where defined, the residue `3/π` at `s = 1`, and `|φ| = 1` on the line, but only
  under the hypothesis `CompletedZetaConjSymm`. Unit 24's sealed `completedRiemannZeta_conj` discharges that
  hypothesis, so here unitarity is unconditional.
* Thesis `RHClose/EisensteinFricke.lean`: E₂ is Fricke-odd at every level. It is holomorphic and not used here.
* Thesis `RiemannHypothesis/ScatteringRigidity.lean` (the 2026-08-31 "drive" down this same Lax–Phillips/Selberg
  road) reached a confirmed absence: Mathlib has no automorphic scattering theory. Its one `sorry` was the
  stability hypothesis at full strength.
* Thesis `RHClose/verification/September20PrimeLevelScattering.lean`: Γ₀(p) channel algebra. Not needed here.
* OAI `NumberTheory/DirichletL/Eisenstein/*` (about 85 files): this is the cubic (Kubota, metaplectic) Eisenstein
  series on hyperbolic 3-space, not SL₂(ℤ)\ℍ, so it does not apply. OAI `Bridge/ScatteringChannel.lean` is the
  same Γ₀(p) phase algebra.
* Mathlib: `completedRiemannZeta(_eq, _one_sub)`, `differentiable_completedZeta₀`, the holomorphic
  `EisensteinSeries` (`gammaSet`, `gammaSetDivGcdSigmaEquiv`, `summand_bound(_of_mem_verticalStrip)`,
  `summable_one_div_norm_rpow`), `integral_gaussian`, `Complex.integral_cpow_mul_exp_neg_mul_Ioi`,
  `Integrable.hasSum_intervalIntegral`, `intervalIntegral.hasSum_integral_of_dominated_convergence`, and the
  orthogonal-projection API. Mathlib has **no** non-holomorphic Eisenstein series, no hyperbolic Laplacian,
  no Γ\ℍ energy space and no C₀-semigroup generator theory.

## What is proved (all `[propext, Classical.choice, Quot.sound]`)
1. **The scattering matrix** `phi s = Λ(2s−1)/Λ(2s)`:
   * (a) `phi_one_sub`: `φ(1−s) = φ(s)⁻¹` for every `s` (unconditional thanks to Lean's `x/0 = 0`).
   * (a) `phi_mul_one_sub_iff`: `φ(s)φ(1−s) = 1 ⟺ Λ(2s−1) ≠ 0 ∧ Λ(2s) ≠ 0`.
   * `phi_conj`: `φ(s̄) = conj φ(s)`.
   * (b) `norm_phi_critical`: `‖φ(½+it)‖ = 1`.
   * `tendsto_phi_half`: the true value at the centre is `φ(½) = −1`, as a limit. The raw Lean value
     `phi (1/2) = 1` is a junk artifact.
   * `phi_differentiableAt_of_half_lt_re`: φ is holomorphic on `Re s > ½`, `s ≠ 1`.
   * (c) `isPole_phi_iff`: for `0 < Re s < ½`, `IsPole phi s ⟺ ζ(2s) = 0`. A pole is defined value-free:
     `‖φ z‖ → ∞` on the punctured neighbourhood. The proof needs isolated zeros of `Λ(2·)`, which come from the
     entire sealed `ξ`.
2. **The door** `rh_iff_resonances_quarter`: Mathlib's `RiemannHypothesis ⟺ ∀ s, 0 < Re s < ½ → IsPole phi s →
   Re s = ¼`. Also `rh_iff_zeta_two_mul`, `isPole_phi_reflect` (the resonances are symmetric under `s ↦ ½ − s̄`),
   `rh_iff_resonances_re_le_quarter` (only the one-sided bound `Re s ≤ ¼` is needed), and `resonance_im_ne_zero`
   (no resonance is real, from the sealed `RealZeros`).
3. **The Casimir.**
   * `three_floors`: `casimir(½+it)` is real and `≥ ¼` with `|φ| = 1` (the modular floor). The oscillator symbol
     `τ²+¼` equals `casimir(½+iτ)` (the archimedean floor). Every photon-free Ihara root of `B₂(167)` has
     `casimir` real and `≥ ¼` (the graph floor, from the sealed certificate). All three statements share
     `RH.Thesis.GraphCasimir.casimir`.
   * `casimir_half`: `C(ρ/2) = (C(ρ)+ρ)/4`.
   * `casimir_resonance_on_line`: under RH, `λ(ρ/2) = 3/16 + γ²/4 + iγ/4`.
   * `casimir_resonance_parabola`: an off-line zero `β+iγ` sits on `Re λ = (β/2)(1−β/2) + (Im λ)²/(1−β)²`.
   * `casimir_parabola_iff` and `rh_iff_casimir_parabola`: RH ⟺ every resonance's eigenvalue lies on the parabola
     `Re λ = 3/16 + 4(Im λ)²`. The vertex `3/16` is `1/16` **below** the continuous-spectrum floor `¼`, and no
     resonance ever touches the real axis.
4. **The Eisenstein series** (new to Mathlib-land):
   * `hypLap` is `Δ = −y²(∂ₓ²+∂ᵧ²)`. `hypLap_constantTerm`: `Δ(a y^s + b y^{1−s}) = casimir s · (a y^s + b y^{1−s})`.
   * `eisensteinE s z = ½ Σ_{gcd(c,d)=1} (y/|cz+d|²)^s` (lattice sum), and `eisensteinStar` sums over all of ℤ².
   * `summable_eisSummandS`: convergence for `Re s > 1`, using Mathlib's bounds.
   * `eisensteinStar_eq_zeta_mul`: `E* = ζ(2s)·E` (the gcd decomposition).
   * `integral_inv_sq_add_sq_cpow`: `∫_ℝ (x²+y²)^{-s} dx = √π Γ(s−½)/Γ(s) · y^{1−2s}` for `Re s > ½`
     (Gamma–Fubini plus the Gaussian; Mathlib had only `s = 1`).
   * `hasSum_row_unfold`: `Σ_n ∫₀¹ F(mx+n) dx = ∫_ℝ F`.
   * `hasSum_integral_eisSummandS`: the ℤ²–[0,1] swap, by dominated convergence with the vertical-strip bound.
   * `phi_eq_classical`: `φ(s) = √π Γ(s−½)ζ(2s−1)/(Γ(s)ζ(2s))`.
   * **`eisensteinE_constantTerm`**: `∫₀¹ E(x+iy, s) dx = y^s + φ(s) y^{1−s}` for `Re s > 1`, `y > 0`. So φ is
     proved to be the scattering coefficient of an actually defined `E(z, s)`, not merely named so.
5. **Lax–Phillips (abstract).**
   * `LaxPhillips`: a unitary group `U`, outgoing `D₊` and incoming `D₋`, with `D₊ ⊥ D₋`.
   * `LaxPhillips.Z_add`: the semigroup law `Z(t+s) = Z(t)Z(s)` on `K = (D₊⊔D₋)^⊥`, with `Z(t) = P_K U(t)`.
   * `norm_Z_le`: `Z(t)` is a contraction.
   * `eigen_re_nonpos`: every eigenvalue has `Re μ ≤ 0`.
   * Under the hypothesis `ModularSpectrum`:
     * `rh_iff_LP_vertical`: RH ⟺ every eigenvalue has `Re μ = −¼`.
     * `rh_iff_LP_decay`: RH ⟺ every eigenmode satisfies `‖Z(t)x‖ ≤ e^{−t/4}‖x‖`.
     * `resonance_re_le_half_of_LP`: the contraction gives only `Re s ≤ ½`.

## The remaining sorries, stated exactly
* `hypLap_eisensteinE {s} (hs : 1 < s.re) {z} (hz : 0 < z.im) : hypLap (eisensteinE s) z = casimir s * eisensteinE s z`.
  This is routine but long: a termwise second-derivative computation plus differentiating the lattice sum twice
  under `tsum`. It is not on the RH path.
* `laxPhillips_modular_exists : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (L : LaxPhillips H), L.ModularSpectrum`.
  This is deep (Lax–Phillips 1976, Pavlov–Faddeev 1972). **Caveat:** as an abstract existential it is weaker than
  the theorem, because it forgets that `H` must be the automorphic energy space of SL₂(ℤ)\ℍ. Mathlib has neither the
  Laplacian on Γ\ℍ nor its energy or Sobolev spaces, so the faithful statement cannot be written today. Nothing in
  the RH direction is gained by proving it: `rh_iff_LP_vertical` would then turn it into a restatement of RH.

Attackability: the semigroup law and the contraction bound were attackable and are proved. The identification of
the generator's spectrum with the resonances (`ModularSpectrum`) is not attackable with what we have; it needs the
automorphic wave equation, its translation representation and the Eisenstein continuation to all of ℂ. Even
proved, it gives `Re μ ≤ 0`, i.e. `Re ρ ≤ 1`.

## Verdict: does this door give leverage the others didn't?
**No new leverage on RH. It is a clean, now fully Lean-checked reformulation, plus genuinely new infrastructure.**

* The door is an equivalence. The RH-strength content is just "`ζ(2s) = 0` forces `Re s = ¼`", transported by the
  substitution `s = ρ/2`. It is the pole-side twin of the thesis's wedge door (`3/4 < Re s < 1`) and of the paths
  Casimir door.
* The geometry does **not** put the zeros on a spectral line. On SL₂(ℤ)\ℍ the self-adjoint structure lives on
  `Re s = ½`: that is where φ is unitary and where `λ = ¼ + t²` (the floor), and both facts are proved here. The
  zeros sit at `Re s = ¼`, strictly inside the non-physical sheet. There they are poles of a meromorphic function,
  not eigenvalues of a self-adjoint operator. In the Casimir plane they sit on the parabola
  `Re λ = 3/16 + 4(Im λ)²`, off the real axis, with vertex below the floor. "Squeezing to the line" would need a
  positivity that pins resonances to `Re s = ¼`; the only positivity the scattering picture supplies (Lax–Phillips
  contraction, `|φ| ≤ 1` on `Re s ≥ ½`) pins them to `Re s ≤ ½`, which is the trivial region `Re ρ ≤ 1`.
* The resonance symmetry `s ↦ ½ − s̄` is proved. Together with it, RH is equivalent to a uniform decay rate `¼` for
  every Lax–Phillips eigenmode (`rh_iff_LP_decay`). That is the sharpest form of the door, and it is exactly where
  a mechanism is missing: no known estimate makes the cut-off wave group decay at rate `¼`. Lax–Phillips proved
  `Z(t)` is eventually compact, not that it decays at a rate.
* What is new and reusable: φ is pinned to a real object. The first Lean proof of the constant term of the
  non-holomorphic Eisenstein series of SL₂(ℤ), with its ingredients (`E* = ζ(2s)E`, the archimedean Beta-type
  integral, the unfolding, the ℤ² swap), is a natural Mathlib contribution and an upload candidate. So is the
  abstract Lax–Phillips semigroup law. The three floors now share one `casimir` in one statement.
