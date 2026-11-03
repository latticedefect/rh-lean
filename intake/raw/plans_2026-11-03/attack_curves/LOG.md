# attack_curves LOG (2026-11-03): the curves + dimensions angle

Mandate (Tom: "aggressively try and solve RH"; then "new ideas and established math"; then "its not failing its transition";
the Ihara closure is the transition). Files: `Rankin.lean` (imports `Definitions.Def_RH_WeilCS`, `Vendor.Nov02.CastelnuovoSeveri`),
`Rung.lean` (Mathlib only). Both compile (lean_diagnostic_messages: no errors), every theorem below prints
`[propext, Classical.choice, Quot.sound]` under `lean_verify`. No sorry/axiom/native_decide/#eval. RH is NOT proved.

Read first (M3): FRAMING, CHASE.md, companion/NOTES.md, riemannroch/RR_NOTES.md, fold_test_v2/VERDICT.md, thermo_47 (Ihara
closure), `Vendor/Nov02/CastelnuovoSeveri.lean`. Already in the repo, not redone: `weil_bound_vendored` (Hodge index => per-n
Weil bound), `ihara_closed/open/photon`, the RR dictionary being RH again (`rr_any_eff_iff_rh`), companion `CompanionUnitary`.
No registered negative re-run.

## Entries

1. **Rankin's trick in Lean (finite rank).** Idea: Deligne's last step (trace of every power of Frobenius `O(q^{n/2})` => every
   eigenvalue `|α| <= sqrt q`) is a pole-of-the-generating-function argument; prove it with no tensor power: take `z = t/α_{i0}`,
   `t -> 1`, the max-modulus term of `Σ_i α_i z/(1-α_i z)` is `t/(1-t) -> ∞` while every other term has real part `> -1/2`
   (`re_div_one_sub_gt`) and the series is bounded by `C (M/R)/(1-M/R)`. Verdict: **works**. `rankin_closure`:
   `(∀ n>=1, ‖Σ α_i^n‖ <= C M^n) -> ∀ i, ‖α_i‖ <= M`. File: `Rankin.lean`.
2. **Ihara closure from trace growth.** With the reciprocity `α_{σ i} α_i = q` (the companion's `(X-p^s)(X-p^{1-s})`, the
   functional equation): `ihara_closure_of_trace_bound` (all `|α_i| = sqrt q`), and the finite-rank equivalence
   `closed_iff_trace_bound` (closed spectrum <=> `‖Σ α_i^n‖ <= C sqrt(q)^n` for all n, C = rank; converse `trace_bound_of_closed`
   is the triangle inequality). Verdict: **works**. This is the transition (|λ| < 2√q <=> |u| = 1/√q) read from the trace side.
3. **Weil's RH for a curve from Hodge index + Lefschetz + Rankin, abstractly.** `weil_rh_of_hodge`: a symmetric form `B` with
   the `X×X` intersection numbers, `HodgeHyp B (f₁+f₂)`, graphs `Γ n` of Frob^n with `Γ_n·Δ = q^n + 1 - Σ α_i^n` for every n >= 1
   ⇒ `‖α_i‖ = √q` for all i. Chains the repo's `weil_bound_vendored` (per-n) to the eigenvalue statement the repo did not yet
   have. Verdict: **works**; it pins exactly what Spec ℤ lacks: (a) FINITE index set (rank 2g; for ζ the rank is infinite: the
   zeros), (b) Lefschetz trace formula for every n (for ζ: the explicit formula, with the arch term), (c) Hodge index for all
   the graphs Γ_n together. Dictionary to the companion: Δ' ↔ window u, Γ_n' ↔ Tr F_p^n (= heckeW(p^n), `trC_Fp_pow`),
   `Γ'² = q^n Δ'²` ↔ `companionQ_invariant` (F_p is a similitude of ratio p for Q), cross term `Γ'·Δ' = N-1-q` ↔ the prime comb
   term; so the Weil bound is Cauchy-Schwarz for a definite Q under a similitude, and CompanionUnitary(3) IS the Hodge index on
   "windows x windows". Nothing here is new beyond (3) = PFP + odd sector.
4. **Characteristic-0 Stepanov via traces / the Rankin mechanism on windows.** Idea: transfer item 1-3 to ζ using the
   Adams operations (ψ^n = power sums = the tensor-power trick, ψ^p lifts Frobenius: `StepanovChase.adams_lifts_frobenius`).
   Verdict: **fails, structurally.** (i) `autocorr_vanishes`: for g supported in [-a,a], `A_g(t) = ∫ g(w)g(w+t) = 0` for |t| > 2a, so
   `⟨g, Tr F_p^k g⟩ = 2 p^{k/2} A_g(k log p) = 0` for k log p > 2a: the trace bound `O(p^{k/2})` holds for EVERY window whatever the
   zeros are, so it carries no information on Re ρ (same for Gaussians: the explicit formula makes the zero sum
   `Σ_ρ ĝ(ρ) p^{k(ρ-1/2)}` equal to the super-exponentially small `p^{k/2} g(k log p)`). (ii) The finite theorem needs the bound
   for ALL n; `power_sum_vanishes_roots_of_unity`: K points R ω^j (|α| arbitrary) have power sum 0 for 0<n<K, so rank beyond the
   range of n defeats it; for ζ the rank is infinite and the phases `γ_n log p` equidistribute mod 2π (Rademacher/Elliott, quoted
   from memory), i.e. the "poles" `1/(1-α_ρ z)` of the generating function are dense on the circle: a Poisson-kernel measure
   on a circle of radius R has exponentially decaying moments yet |α| = R > M. (iii) The product-formula/determinant method
   (Bombieri-Pila, Heath-Brown) gives one-sided upper bounds with non-sharp exponents (quoted from memory); Stepanov's exactness
   needs the F_q-points to be the full zero set of `x^q - x`, a set of size ~q with controlled ideal; no char-0 point set of size ~p
   with an integral ideal is known. So the sharp (RH-strength) count does not come from the product formula alone. The extra input
   that makes infinite rank work is positivity of the SPECTRAL weights (a self-adjoint/definite form: Hamburger, even moments of a
   positive measure `⇒ supp ⊂ [-M,M]`), i.e. PFP again.
5. **The rung multiplier, all rungs D = 8m (the cascade as one identity).** `eis_even_form` (complex u):
   `(2π)^{-w} Γ(w) ζ(w) ζ(w-4m+1)` at `w = 2m+u` equals `2 (-1)^m (2π)^{-4m} cos(πu/2) Γ(2m+u) Γ(2m-u) ζ(2m+u) ζ(2m-u)`: the
   Eisenstein multiplier is `ζ(2m+u)ζ(2m-u)` times an elementary factor, even in u. `eis_multiplier` (u = it): real, equals
   `(-1)^m 2 (2π)^{-4m} cosh(πt/2) |Γ(2m+it)|² |ζ(2m+it)|²`; `eis_multiplier_sign`: `(-1)^m · value > 0` for all real t. So on the
   photon-free Weil cone the Eisenstein part has constant sign (-1)^m on the whole unitary line: m=1 negative (E8, Lorentzian),
   m=2 positive, m=3 negative (Leech), the alternation of `ζ(1-D/4)` of `fold_test_v2`, for every m, proved (not 3 rungs, not
   numerics). Verdict: **works** (new Lean, the rung statement for all m); not a step to RH: the sign comes from `|ζ(2m+it)|² > 0`
   (Euler product), the zeros are in `ζ(2m-u)`'s continuation. File: `Rung.lean`.
6. **The phase diagram in k = D/4 and what is conserved.** With F_k(u) = ζ(k+u)ζ(k-u): zeros at u = ±(ρ-k) (rigid translation in k), the
   zero-free half-width is k - Θ (Θ = sup Re ρ), so RH <=> the strip closes exactly at k = 1/2 (D = 2, where lines 1/D and
   1-1/D merge), and Θ >= 1/2 is free from the functional equation. Conserved across the family: the heights γ and the reflection
   u -> -u (the functional equation, `eis_even_form` is manifestly even); the photon pair of the rung's companion has roots
   `1, p^{2k-1}`, normalised rapidity `(k-1/2) log p` (hyperbolic for k>1/2, parabolic = double root at k = 1/2: the Ihara
   closure edge: trace `1+p^{2k-1}` against the edge `2 p^{k-1/2}`, gap `(p^{k-1/2}-1)²`, which at k = 1 is `(√p-1)²`, matching `photon_gap`). Verdict: **undecided /
   restatement**: the family is a rigid translation, so there is no dynamics (no Krein collision) to exploit; the
   mechanism has to come from the sign/definiteness side (item 3, 4), not from sliding k.
7. **Riemann-Roch for Spec ℤ => unitarity of the companions.** Cited, not re-run: `RR_NOTES.md`/`rr_any_eff_iff_rh`: every step of
   the surface RR argument is an identity for windows except `h¹ >= 0`, which reads W >= 0; the effectivity class carries no
   content. Item 3 says the same from the other side (the Hodge index hypothesis is the only non-formal input). Verdict: fails
   (RH again), consistent with the register.
8. **Faltings-Hriljac / arithmetic Hodge index.** Idea: use the arithmetic surface's Hodge index (Néron-Tate height positivity) as
   the missing definiteness. Verdict: **undecided, not attempted in Lean**: it positivises a height pairing on divisors of an
   arithmetic surface X -> Spec O_K, not the Weil form on windows over Spec ℤ itself; Spec ℤ ×_{F_1} Spec ℤ is not constructed. No
   map from W to that pairing was found in the budget.
9. **Finite-level Rankin (heuristic, not proved).** At level x the comb sees n <= log x/log p; for rank r, Newton + the tensor-power
   trick (apply Newton to α_i^m, m ~ N/r) gives `|α_i| <= M (cC)^{r/N}` i.e. `Re ρ - 1/2 <= r log(cC)/log x`: a de la Vallée-Poussin-
   shaped width 1/log x but with r (number of resolved zeros, unbounded) in front. Verdict: undecided; looks like a re-derivation of
   zero-free regions, not RH.

## Best idea and how far it got
Items 1-4: the curves proof factors as [finite rank] + [Lefschetz for all n] + [Hodge index for all Γ_n] + [Rankin]; Lean now has all
four for a curve (`weil_rh_of_hodge`) and the transition (Ihara closure) as an iff with the trace growth (`closed_iff_trace_bound`). For
ζ the first is false (infinite rank), the second is the explicit formula (true), the third is PFP, and the fourth fails for compact
windows (`autocorr_vanishes`) because the comb sees only finitely many n and zeros equidistribute on the Frobenius circle. So the
open core is exactly: a definite form on an infinite-rank space, whose Frobenius similitude then forces closure (positive spectral
weights replace Rankin). No closure of RH.
