# OriginalMellinRH.lean — port notes (2026-11-01)

Source: Seth Schultz, `formal/modern/OriginalMellinRH.lean`, seth-schultz/lattice-collab, branch
seth-gh-2026-10-31, commit b243683b (Lean v4.28). Ported by copy-and-fix to Lean v4.33.1 / Mathlib 0df444a3.
Port: `OriginalMellinRH.lean` beside this file. Namespace `Generations` -> `RH.Collab.Mellin`. Not built by lake
(intake/); checked with `lake env lean <file>`.

## Status
- Compiles at the pin, no errors, no warnings.
- `#print axioms` (scratch copy, deleted): both `riemannHypothesis_of_twisted_bound` and
  `false_of_twisted_bound_vonMangoldt` print `[propext, Classical.choice, Quot.sound]`.
- Forbidden-word grep of the file (sorry, axiom, native_decide, #eval, unsafe, extern, implemented_by,
  partial def): no hits.
- Statements are verbatim; `diff` against the source shows only the header, the namespace line, the end line
  and the four drift fixes below.

## Drift fixes (4: 3 errors, 1 deprecation)
1. `deriv_zetaReg` (src l.83): `simpa using this.deriv` now rewrites `(fun x => x-1) * riemannZeta` to a
   `Pi` product and no longer matches the `fun z => ...` goal. Fix: state the `HasDerivAt` for
   `fun z => (z-1) * riemannZeta z` explicitly (`have h' : ... := this`), then `rw [h'.deriv]; ring`.
2. `eventually_eq_zero_of_deriv_eq_mul`, `h1` (src l.114): same `simpa` problem, `HasDerivAt.pow` result
   became `(fun x => x - z₀) ^ (m+1)` (Pi power). Fix: state `h0` with the explicit lambda and
   `(m+1-1) * 1`, then `simpa using h0`.
3. `hasDerivAt_zetaReg_shift` (src l.274): `HasDerivAt.comp` now gives `zetaReg ∘ HAdd.hAdd c`, so `simpa`
   fails. Fix: state `h0` for `fun w => zetaReg (c + w)` with derivative `deriv zetaReg (c+w) * 1`
   (defeq to the composite), then `simpa using h0`.
4. `differentiableOn`-block, `hw₀U` (src l.380): `Set.mem_setOf_eq` is deprecated; use `Set.mem_ofPred_eq`
   (warning only, but kept clean).

## What the door says
Fix a height `t`, put `s₀ = 1/2 + it`. If for every `ε > 0`

    Σ_{n ≤ x} (Λ(n) − 1) (n^{−s₀} + n^{−conj s₀}) = O(x^ε)      (x → ∞)

then Mathlib's `RiemannHypothesis` holds. (The sum is `2 Σ (Λ(n)−1) n^{−1/2} cos(t log n)`, real.)

Proof shape, as read: `zetaReg = (s−1)ζ` is entire and `zetaReg' = −zetaReg·(zetaSing + L(Λ−1))` on `Re s > 1`.
The Mellin transform of the partial sums (`mellinCont`) is holomorphic on `Re w > ε` and equals the L-series
where it converges. Hence `P(w) = zetaReg(s₀+w)·zetaReg(conj s₀+w)` satisfies the linear ODE `P' = −Q P` with `Q`
holomorphic on all of `Re w > ε` (identity theorem from `Re w > 1/2`). A solution of a linear ODE with holomorphic
coefficient that vanishes at a point vanishes identically (`eventually_eq_zero_of_deriv_eq_mul`, via the order of
vanishing). An off-line zero `ρ'` with `Re ρ' > 1/2` gives `P(ρ' − s₀) = 0` with `Re(ρ'−s₀) > ε` for a suitable `ε`,
so `P ≡ 0` there, contradicting `zetaReg ≠ 0` at `w = 2` (Re ≥ 1). The functional equation reduces `Re ρ < 1/2` zeros to
`Re > 1/2` (`exists_zero_re_gt`). The second theorem (`false_of_twisted_bound_vonMangoldt`) is a sanity check: without the
`−1` compensation the sums are not `O(x^ε)` for `ε < 1/2` and `t ≠ 0`, because the pole of ζ at 1 forces a pole of the
continuation at `w = 1/2 − it`.

## Is the hypothesis RH-strength? Honest assessment
**Equivalent to RH, for every fixed `t`. It is not weaker, and it is not stronger.**

- (hypothesis => RH): the Lean theorem here, kernel-checked, standard axioms only.
- (RH => hypothesis): classical and short, but not formalized in this file. Let `A(u) = ψ(u) − ⌊u⌋ = (ψ(u) − u) + {u}`.
  Under RH, `ψ(u) − u = O(√u log² u)` (von Koch). Abel summation gives
  `Σ_{n≤x}(Λ(n)−1) n^{−s₀} = A(x) x^{−s₀} + s₀ ∫_1^x A(u) u^{−s₀−1} du = O(log³ x)`, in particular `O(x^ε)`.
  The same holds for `conj s₀`, hence for the sum of the two, for every `t`.

Why fixing one height costs nothing: the hypothesis is a statement about the partial sums at the single shift, but the
Mellin variable `w` ranges over the whole half-plane `Re w > ε`, i.e. over every height `Im(s₀+w)`. The Dirichlet series
of the twisted coefficients at `w` is the untwisted `−ζ'/ζ(s₀+w) − ζ(s₀+w)`; holomorphy on `Re w > ε` is exactly
zero-freeness of ζ on `Re s > 1/2 + ε` at all heights. So a one-height bound is already a global statement.

Degenerate check that makes this concrete: at `t = 0` the sum is `2 Σ (Λ(n)−1) n^{−1/2}`, and inverting the Abel
summation (`A(x) = x^{1/2} S(x) − ½ ∫ S(u) u^{−1/2} du`) turns `S(x) = O(x^ε)` into `ψ(x) − x = O(x^{1/2+ε})`, which is
von Koch's criterion. So the hypothesis at `t = 0` is von Koch's criterion in disguise (and the Lean statement is the
formalized von Koch => zero-free-for-`Re s > 1/2+ε` direction, which Mathlib does not have). The same inversion works for the
single complex twist `Σ (Λ−1) n^{−s₀}` for any `t`. What is genuinely less trivial is the *paired real* (cosine)
form for `t ≠ 0`: there Abel inversion does not directly recover `ψ − x`, and the Mellin/ODE argument is what shows that
the cosine part alone (the two shifts cannot cancel as zero-detectors) still suffices. That is the real content of the port.

Consequences for rh-lean: the door is a genuine, clean, Mathlib-RH-targeting implication, but it relocates RH into a prime-sum
bound; it does not reduce it. It adds no new strength over "ψ(x) − x = O(x^{1/2+ε})". Treat it as a bridge lemma
(von Koch-type bound => Mathlib `RiemannHypothesis`), not as progress on the hypothesis. It fits the sealed-door style: any
route that produces a `1/2+ε` partial-sum bound for `Λ − 1` (at any one height, in cosine form) closes Mathlib RH through it.

## Bridge to sealed CMStrip / Shot nodes
Nothing was restructured. Overlaps found:

- `deriv_zetaReg` says `zetaReg'/zetaReg = −(zetaSing + L(Λ) − L(1))` on `Re s > 1`. Since `zetaSing = ζ − 1/(s−1)` and
  `L(1) = ζ`, this is just `logDeriv zetaReg = 1/(s−1) − L(Λ)`. It matches the right-edge identity in
  `Thm_RH_Shot_logDeriv_xi_of_one_lt_re` (`ξ'/ξ = 1/s + 1/(s−1) + Γℝ'/Γℝ − L(Λ)`), which carries the same `1/(s−1) − L(Λ)`
  piece; the Mellin side peels off `(s−1)ζ` only (no `s`, no `Γℝ`, no `completedRiemannZeta₀`), while Shot's `xi` is
  `s(s−1)Λ₀(s) + 1` (Def_RH_Shot_Xi). Same Dirichlet series `LSeries (fun n => (Λ n : ℂ))`, so the `vonM` here
  (`ArithmeticFunction.vonMangoldt n : ℂ`) is syntactically the same function as in the Shot node; the two could share a lemma.
- `Thm_RH_CMStrip_logDeriv_LSeries_eq_neg_vonMangoldtOf` (generic: `logDeriv (LSeries a) = −LSeries (vonMangoldtOf a a')`)
  specializes to `a = ζ` (coefficient 1), `a' = μ`, giving `−ζ'/ζ = L(Λ)` — which is what the Mellin file takes directly from
  Mathlib (`ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`). So the CMStrip node adds nothing for ζ itself; it
  matters only for a non-ζ Dirichlet series (CM level `F`). `Thm_RH_CMStrip_logDeriv_F_eq_vonMangoldt*` is the same story for the
  level function `L.F` (needs `Re s > 5/2` and a Dirichlet inverse), so a Mellin-style door for `F` would need the same
  `P' = −QP` argument applied to `F` in place of `zetaReg`; `F` has no pole, so no `zetaReg`/`zetaSing` analogue is needed there.
- `mellinCont`/`zetaReg` appear nowhere else in rh-lean (only in the intake copies of this port, SETH_BRANCH.md and the inventory).
- Possible follow-ups (not done): a Mathlib-style lemma `psum =O x^ε => holomorphic continuation of L(g)` is general
  (`differentiableOn_mellinCont`, `LSeries_eq_mellinCont`) and would be reusable for `F`; the converse direction (RH => the bound)
  could be proved from `Mathlib` PNT-free inputs only if a von Koch bound is available, which it is not.
