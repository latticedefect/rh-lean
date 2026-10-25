# Companion to `RiemannHypothesis/ScatteringRigidity.lean` — the scattering/Krein/Ward attack, prose behind each theorem

*The Lean file is the deliverable (redirect from the coordinator, mid-dispatch): every
provable step landed as a typed, `#print axioms`-verified theorem; exactly one named
`sorry` marks the compiler-checked break-point. This file records the derivation prose
behind each theorem — read alongside the `.lean` file, not instead of it.*

**`#print axioms` output, verbatim, this dispatch (via `mcp__lean-lsp__lean_verify` on
every declaration in the file):**

```
weilForm_pole_term_nonneg   : {propext, Classical.choice, Quot.sound}
weilForm_eq_pole_add_rest   : {propext, Classical.choice, Quot.sound}
lorentzian_nonneg           : {propext, Classical.choice, Quot.sound}
lorentzian_self             : {propext, Classical.choice, Quot.sound}
pairDensity_nonneg          : {propext, Classical.choice, Quot.sound}
pairDensity_at_center       : {propext, Classical.choice, Quot.sound}
peak_height_excess          : {propext, Classical.choice, Quot.sound}
peak_height_ge_four         : {propext, Classical.choice, Quot.sound}
peak_height_eq_four_iff     : {propext, Classical.choice, Quot.sound}
scattering_route_pinning_lemma : {propext, sorryAx, Classical.choice, Quot.sound}
```

Nine theorems, standard trio only (pure, no project axioms, no sorry). One theorem carries
`sorryAx` — and only that one. `lake build RiemannHypothesis.ScatteringRigidity` (scoped)
succeeds with exactly one `declaration uses 'sorry'` warning, at that theorem.

**Rebuild-rule search (done before writing anything, terms shown, absence confirmed).**
Grepped `lean_rh_final/SpherePacking/` (all subdirectories) and
`lean_rh_final/.lake/packages/mathlib/Mathlib/` for `resonance`/`Resonance`,
`scattering`/`Scattering`, `trapping`/`Trapping`, `LaxPhillips`, `geodesic`/`Geodesic`,
`constant term`, `scattering matrix`, `continuous spectrum`, `wave operator`,
`non-trapping`, `AtkinLehner`, `FrickeInvolution`. Only unrelated hits:
`Mathlib/NumberTheory/SelbergSieve.lean` (the Selberg *sieve* — prime-counting
combinatorics, not the Selberg *trace formula*) and
`Mathlib/NumberTheory/ModularForms/EisensteinSeries/` (the *holomorphic* weight-k
construction, not non-holomorphic scattering theory). No automorphic scattering theory —
Eisenstein continuation, the scattering coefficient `φ(s)`, resonance-free-strip
theorems — exists anywhere in the vendored corpus or Mathlib at this toolchain. Confirmed
absence, not unsearched absence. Inside the project's own tree: `RiemannHypothesis/
ChannelUnitarity.lean` (untracked, already on disk from tonight's drive) already proves
the level-`p` channel-unitarity/Ward-floor identities Part 0 needed — imported in the
`.lean` file, not reproved.

---

## Part 0 (imported) — the level-`p` channel algebra

`ChannelUnitarity.channel_unitarity`/`.ward_floor`/`.ward_floor_pos` (already on disk,
not touched): at `s=½+ir`, the `Γ₀(p)` scattering channel numerator `(p−1)±2i√p·sin(r·log p)`
has squared modulus `(p−1)²+4p·sin²(r log p) = p²+1−2p·cos(2r log p) = |p^{1+2ir}−1|²` —
the Euler-denominator's squared modulus. This is the classical `Γ₀(N)` scattering-matrix
entry (Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Thm 6.6's generalization
to `Γ₀(N)`: two cusps `0,∞`, constant-term matrix `c(s)/(p^{2s}−1)·[[p−1,p^s−p^{1−s}],
[p^s−p^{1−s},p−1]]`, Atkin–Lehner-symmetric under the cusp swap) — the hand-derived matrix
in "THE DRIVE, CONTINUED" (proof.md:21824-21860) independently reconstructs the textbook
formula, entry for entry. The floor `(p−1)² > 0` (`ward_floor_pos`) means no finite level
produces a width anomaly: the channel is unconditionally unitary. *[theorem-grade,
pure-trio Lean, imported]*

## Part 1 — `weilForm_pole_term_nonneg`, `weilForm_eq_pole_add_rest`

`weilForm x g = 2·poleMoment(g)² + (1/π)∫ĝ²k − 2·primeComb(x,g)` (`WeilForm.lean:76-100`
verbatim). `2·poleMoment(g)²` is a perfect square — the mechanism's ingredient 1
(proof.md, "the gap, stated once," 2026-07-01: "the pole term is literally `+(√2·M₀)²`").
`weilForm_pole_term_nonneg` proves this unconditionally (`positivity`, no hypothesis at
all — not even `1<x` or `IsWindow`). `weilForm_eq_pole_add_rest` isolates it as an additive
summand of `weilForm` (`ring` after `unfold`) so the reduction is visible: `weilForm x g ≥
0` would follow from `(1/π)∫ĝ²k − 2·primeComb(x,g) ≥ −2·poleMoment(g)²`, i.e. the
arch-minus-prime difference need only beat a specific, computable floor, not zero — a
small but real, honest reduction. It does not close the goal: the floor is generically
strictly negative (the pole term can be small), so this alone supplies no uniform bound.

## Part 2 — `lorentzian`, `pairDensity`, `peak_height_excess`, `peak_height_ge_four`,
`peak_height_eq_four_iff`

The Hadamard-product mechanism, worked out by hand (new derivation, cross-checks receipt
226, `sage/_out/226_phase_density.txt`, which *measured* `d(r)=(2/π)Re ξ'/ξ(1+2ir)≥0` on
`(0.1,60]` without deriving the width claim symbolically). By Hadamard factorization
`ξ(s)=ξ(0)∏_ρ(1−s/ρ)` (paired), `ξ'/ξ(s) = B + Σ_ρ(1/(s−ρ)+1/ρ)`. At `s=1+2ir`, a
conjugate pair `ρ=β+iγ, ρ̄=β−iγ` contributes
`Re[1/(1+2ir−ρ)+1/(1+2ir−ρ̄)] = (1−β)/((1−β)²+(2r−γ)²) + (1−β)/((1−β)²+(2r+γ)²)` — two
Lorentzians of width `1−β` centered at `r=±γ/2`. The functional-equation partners
`1−ρ, 1−ρ̄` (present for **every** zero — this is `ζ(s)=χ(s)ζ(1−s)` reflection alone, no
RH input) contribute two more of width `β` at the same centers. So at each `γ`, the phase
density carries `pairDensity β (γ/2) r := lorentzian(1−β,γ/2,r) + lorentzian(β,γ/2,r)`
where `lorentzian(w,c,r) := w/(w²+(r−c)²)`.

- `lorentzian_nonneg`, `pairDensity_nonneg`: Ward, the sign half — `0≤β≤1` alone (de la
  Vallée Poussin's zero-free region in disguise) gives positivity, no RH needed. Matches
  226's measured `d(r)≥0`, now a theorem for the pair-density model.
- `lorentzian_self`, `pairDensity_at_center`: the peak value, exactly `1/β+1/(1−β)`.
- `peak_height_excess`: **new content** — the peak-height excess over the on-line value
  `4` is EXACTLY `(2β−1)²/(β(1−β))`, a closed form not previously stated in the ledger.
- `peak_height_ge_four`, `peak_height_eq_four_iff`: the width anomaly is strict and exact
  — `1/β+1/(1−β) ≥ 4`, equality **iff** `β=1/2`. This is Krein's shape half, quantified:
  an off-line pair is not just "different," it is detectably taller at its own peak by a
  computable positive amount whenever `β≠½`.

None of this touches `weilForm`'s actual `primeComb`/`archKernel` — that connection is
Weil's explicit formula (the citation already underlying `weil_criterion_windows` in
`WeilForm.lean`), a deep classical theorem not in Mathlib and not re-derived here. Part 2
is exactly what the geometry can supply on its own: pointwise, single-pair, single-center
rigidity. It is the mathematically honest content of "Krein pair/width bookkeeping."

## Part 3 — `scattering_route_pinning_lemma` (the one `sorry`)

**Statement:** `StabilityHypothesis` verbatim (`WeilForm.lean:113-118`) — `∀ x>1, ∀ g,
IsWindow x g → 0 ≤ weilForm x g`. No softened form; the strongest honest statement, full
quantifiers, project vocabulary, `sorry`'d rather than weakened.

**Why Parts 0–2 don't reach it — what's missing, named exactly.** Part 2 gives a
POINTWISE excess at one center `r=γ/2`, one pair. Closing `StabilityHypothesis` needs an
INTEGRATED, UNIFORM-IN-WINDOW statement: for every `x>1` and every window `g`, the
`cosTransform g`-weighted total of every off-line pair's excess, summed over the whole
comb of zeros up to the window's truncation, is dominated by what `weilForm`'s pole and
prime terms can absorb (Part 1's floor). This is exactly the Slepian-reduction pinning
lemma already in the ledger (proof.md, 2026-07-01: "the E-map/Weil perturbation of the
prolate ladder is smaller than half the interlacing gaps, uniformly in λ") — receipt
226b's genuinely unresolved finding (`_out/226b_boosted_pairing_gate.json`: truncation-
sensitive, "NO conclusion about the corrected identity can be drawn from this instrument
at these parameters") is this same content, hit from the direct Fourier-analysis side.

**Why tonight's scattering/geodesic route cannot supply it (the two breaks):**

- **BREAK 1 (wrong geometric class).** The only theorems that pin resonance location by
  pure dynamics — Naud, *Ann. Sci. ÉNS* (2005); Dyatlov & Zahl, *Geom. Funct. Anal.* 26
  (2016); Bourgain & Dyatlov, *Ann. of Math.* 187 (2017), all via the fractal uncertainty
  principle or transfer-operator spectral gaps — require `Γ` **convex-cocompact**: no
  cusps, limit-set Hausdorff/Patterson–Sullivan dimension `δ<1` (the trapped set is thin).
  Every `Γ₀(N)` (167 included, and every level up the golden-prime tower) has cusps and
  `δ=1` (finite covolume ⟹ full-measure limit set, ergodic geodesic flow on the compact
  core — the *opposite* dynamical regime from non-trapping). The hypothesis fails
  identically at every level; the tower does not approach the applicable regime as `N→∞`
  (cusp count grows, it does not shrink). Lax & Phillips' own automorphic scattering
  theory (*Scattering Theory for Automorphic Functions*, Annals of Math. Studies 87,
  1976 — `PSL(2,Z)` is their flagship example) establishes meromorphic continuation,
  the functional equation `φ(s)φ(1−s)=1`, and resonance existence, but is explicitly not
  built to supply resonance-location control (completeness is proved via Selberg/Roelcke
  spectral completeness of Eisenstein series, not a dynamical estimate).

- **BREAK 2 (right class of theorem, wrong term — provable outright, no dynamics
  needed).** In the Selberg trace formula (Iwaniec, *Spectral Methods*, Thm 10.2; Hejhal
  Vol. 1, Thm 6.9), the geometric side splits into disjoint conjugacy-class summands
  `I(h)+E(h)+H(h)+P(h)`. `H(h)` (hyperbolic classes = closed geodesics) is where the
  geodesic selection rule lives (`13_engagements_open_conclusions/chapter.md` §13.1.15:
  the trace-`3`, discriminant-`5` geodesic is absent from `Γ₀(167)` because `(5∣167)=−1`).
  `P(h)` (parabolic/cusp classes) is the **unique** place `φ'/φ` — hence `ζ'/ζ` — enters
  (Ch13 §13.1.16's own table already says this: "[P(h)] contains ζ'/ζ directly via the
  scattering determinant `φ₁₆₇(s)`"). These are disjoint summands **by the trace
  formula's own definition** as an orbital-integral sum over `Γ = {1}⊔Elliptic⊔
  Hyperbolic⊔Parabolic`. So: no fact about `Hyperbolic(Γ₀(167))` — however arithmetically
  exact, however unique the `(5∣167)=−1` mechanism is to 167 — can alter `P(h)`. Ch13
  §13.1.16 already notes `H(h)` is independently positive from non-negative Brandt walk
  counts, with the geodesic blocking only *enhancing* an already-positive quantity — this
  attack's contribution is showing that enhancement, however real, is structurally unable
  to reach the one sign-indefinite term. (Even granting BREAK 1 somehow resolved: the
  number of `Γ₀(N)`-classes of one fixed trace is a Hurwitz–Kronecker-type class number,
  `O(N^{1/2+ε})` — a single finite correction to `H(h)`, negligible against the
  exponentially-growing full length spectrum the Prime Geodesic Theorem counts — itself
  proved via the same `φ(s)` machinery, a circularity worth flagging on its own.)

- **The framework's own strongest tool is orthogonal here.** Every place the project
  successfully uses Ramanujan/Deligne/Krein `8>7`-type bounds (`|a_p|≤2√p`, Selberg's
  `λ₁≥3/16` [*Proc. Symp. Pure Math.* VIII, 1965] and its tower refinements) is a theorem
  about the **discrete cuspidal** spectrum. proof.md's own Krein anchor (read in full for
  this dispatch, lines 1805-1815) already says why that can't transfer: "ζ is **not**
  cuspidal... the finite-cuspidal→ζ blindness is a **feature**." Phillips & Sarnak,
  *Invent. Math.* 80 (1985), corroborates from the opposite direction — generic
  (non-arithmetic) deformation of a cofinite Fuchsian group dissolves cusp forms into
  resonances, i.e. whatever discrete-spectrum rigidity `Γ₀(N)` enjoys comes from
  arithmeticity (Hecke operators), not dynamics — the same conclusion BREAK 1 reaches for
  the continuous/resonance side, now independently true for the discrete side too. This
  closes a loop proof.md's own epistemology already anticipated (2026-07-01, "the gap,
  stated once": "Rodgers–Tao Λ≥0 ... only exact structures ... can close a zero-margin
  statement. Estimates are structurally excluded.") — a non-trapping resonance-free-strip
  theorem, wherever it applies, IS a quantitative dynamical estimate; BREAK 1 shows
  independently, via the convex-cocompact/cusped mismatch, that this exact *kind* of tool
  cannot be brought to bear here at all.

**Verdict.** Two independently-cited classical routes — the direct explicit-formula
Fourier analysis already in the ledger (226/226b) and this scattering/geodesic route —
land on the identical open content: uniform, integrated width rigidity of the
zero-Lorentzian comb. Two routes landing on the same joint from unrelated classical
literatures is evidence the joint is real. Nothing here closes `StabilityHypothesis`; the
one `sorry` in `ScatteringRigidity.lean` marks it exactly, with the two breaks above
recording, precisely, why the route attacked tonight cannot fill it.

## Tier summary

| claim | tier |
|---|---|
| Channel unitarity / Ward floor (Part 0) | theorem-grade, pure-trio Lean (imported, not reproved) |
| `weilForm` pole-term positivity/decomposition (Part 1) | theorem-grade, pure-trio Lean |
| Hadamard-product width mechanism; peak-height rigidity (Part 2) | theorem-grade, pure-trio Lean (new — the exact `(2β−1)²/(β(1−β))` closed form is new to the ledger) |
| Level-`p` hand matrix = Iwaniec's `Γ₀(N)` scattering matrix | identification-grade (shape match, elementary algebra both sides) |
| Selberg trace formula 4-term disjoint structure; BREAK 2 | theorem-grade (cited standard structure; disjointness argument is definitional) |
| Convex-cocompactness requirement (Naud; Dyatlov–Zahl; Bourgain–Dyatlov); BREAK 1 | theorem-grade citations, checked against `Γ₀(N)`'s classical invariants (cusps present, `δ=1`) |
| Class-number negligibility corollary | identification-grade (qualitative shape solid; bound recalled, not re-derived) |
| Phillips–Sarnak orthogonality corroboration | theorem-grade citation; identification-grade for the "orthogonality" reading |
| `scattering_route_pinning_lemma`'s missing content | identification-grade — names the target precisely; does not construct the bound |
