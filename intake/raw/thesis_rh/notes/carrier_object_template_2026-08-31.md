# Carrier-object template — does HJO's method offer one for the pinning lemma?

*Reading-and-mapping dispatch, 2026-08-31. No computations, no Lean edits, no file
touched besides this one. Sources read whole (not sampled, not synthesized from a
prior summary): `Refs/_inbox/2608.15219v1.pdf` (Huang–Lau–Ono–Paule, "Algebraic
Geometric Framework of Rogers–Ramanujan Identities," 21 pp, all pages, including the
computer-algebra transcript in §6 and the reference list); `proof.md` lines
2627–2990 ("The gap, stated once"/the eight-part mechanism/the Slepian
reduction/the finish's drafted skeleton), 21380–21860 (THE WIRING SEALED through
THE DRIVE, CONTINUED — the full night of 2026-08-30/31: the linear-square
circularity obstruction, the phase-measure/226 seal, the Ch13→Ch14 anchor swap, the
sorry census, weld step-1 attempt #2, LEMMA A ATTACKED, THE BRIDGE ATTACKED, the
scattering channels derived by hand); `lean_rh_final/RiemannHypothesis/
ScatteringRigidity.lean` (243 lines, whole); its companion
`notes/attack_tower_limit_scattering_2026-08-31.md` (201 lines, whole); and — per a
mid-dispatch update from the coordinator — `lean_rh_final/RiemannHypothesis/
TowerLimitClosed.lean` (420 lines, whole, landed since the scattering file), which
sharpens the target this note must aim the requirement list at. Everything below is
tiered; nothing here is a ledger entry or a registered instrument — it is a map.*

**Rebuild-rule search, done before writing (terms shown, absence confirmed).**
Searched `lean_rh_final/SpherePacking/` (all subdirectories) and
`lean_rh_final/.lake/packages/mathlib/Mathlib/` for: `Quot scheme`/`QuotScheme`,
`Hilbert scheme`/`HilbertScheme`, `holonomic`/`Holonomic`, `OreAlgebra`/`Ore
algebra`, `q-shift`/`qshift`, `prolate`/`Prolate`, `Slepian`, `numerical
semigroup`/`NumericalSemigroup`, `adele class`/`AdeleClass`. Zero hits for
`Quot scheme`, `Hilbert scheme`, `prolate`, `Slepian`, `numerical semigroup`,
`adele class` anywhere in the corpus or Mathlib at this toolchain. The
`holonomic`/`OreAlgebra` query returned a handful of files
(`Dim24/Inequalities/AppendixA/.../RemainderBound.lean`,
`.../BleadingNumDecomp.lean`, four Mathlib files) but inspection shows these are
case-insensitive substring false positives (the letters "ore" inside unrelated
words), not the noncommutative-Gröbner-basis/D-finite machinery the HJO paper's
§6 actually uses. **No corpus file can be named for any of the six terms because
none exists — confirmed absence, not unsearched absence.** This note is therefore
built from the paper itself and the project's own ledger, not a corpus reduction —
consistent with `ScatteringRigidity.lean`'s own finding the same night (no
automorphic scattering theory in the corpus either). The one prior corpus fact this
note leans on without re-deriving: `ChannelUnitarity.lean`'s exact, zero-margin
level-`p` scattering identity (imported by `ScatteringRigidity.lean` Part 0), and
`TowerLimitClosed.lean`'s own audit trail (rebuild-rule search for `explicit
formula`/`spectral measure`/`weak convergence`/`zero-counting`/`autocorrelation` —
also confirmed absent in the corpus, the Cohn–Elkies LP bound noted as the
structurally-parallel-but-non-substitutable analogue already on record).

---

## Part 0 — the target, sharpened (read before anything else)

The dispatch was framed against `StabilityHypothesis`/`scattering_route_pinning_lemma`
(the one `sorry` in `ScatteringRigidity.lean`). Since that file landed,
`TowerLimitClosed.lean` (420 lines, read whole for this note) has compressed the
*entire* open content of the tower-limit/stability/four-legs family into one named
statement. This note's requirement list targets **that** statement, not the older,
looser framing — the coordinator's instruction, folded in mid-dispatch, and correct:
a sharper target makes a sharper requirement list.

**What `TowerLimitClosed.lean` proves, unconditionally (all pure trio, no citation,
no axiom):**

1. **The exact price.** `TowerLimit.TowerLimitIdentity x ↔ ∀ g, IsWindow x g →
   0 ≤ weilForm x g` (`towerLimitIdentity_iff`) — the "limit of certified
   nonnegatives" dressing is free; a constant sequence is a legal witness. So
   `tower_limit_identity_2026`, `stability_theorem_2026`, and
   `FourLegsHypothesis` are — audited, machine-checked — **the same assumption**.
2. **The level reduction** (`weilForm_eq_of_le`, `towerLimitIdentity_of_natLevels`) —
   real, new, unconditional content: a level-`x` window's truncated Weil form does
   not move at any higher level `y ≥ x` (the extra comb teeth are killed by the
   window's own support), so the identity along ANY unbounded set of levels — in
   particular **integer levels alone** — gives it everywhere. The "for all real
   `x > 1`" quantifier is bookkeeping, not content.
3. **The witness factory** (`fourLegsOfSeq`) — given ONE nonnegative sequence
   `Q → weilForm x g`, all four legs of `FourLegs x g` are mechanically constructed;
   three of the four legs (`eisLeg`, `ellLeg`, `idLeg`) carry no independent content.
4. **The concrete witness — `AtomicZeroSide`, the module's one open statement:**

   ```
   ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
     ∃ γ : ℕ → ℝ, IsCriticalOrdinate γ ∧
       Tendsto (fun k => 2 * ∑ i ∈ Finset.range k, cosTransform g (γ i) ^ 2)
         atTop (nhds (weilForm x g))
   ```

   where `IsCriticalOrdinate γ` means every `1/2 + iγ(i)` is a nontrivial zero of
   `riemannZeta` (receipt 173's "atomic identity," measured at machine zero). The
   witness `zeroSide g γ k := 2·Σ_{i<k} cosTransform g (γ i)²` is nonnegative FOR
   FREE — a sum of squares, no factorization, no certificate — so the *entire* open
   content has been moved off the inequality and onto a pure **convergence
   identity**: that summing only over on-line ordinates reconstructs `weilForm`
   exactly, for every window at every level.

**The file's own honest price tag (quoted, not paraphrased):** *"This sorry is NOT
weaker than the axiom it replaces. It implies `StabilityHypothesis`... and it is
implied by [explicit formula + RH], so it sits at RH strength, like every complete
witness must."* Its stated gain is entirely structural: nonnegativity discharged,
the sequence named rather than existentially quantified, the statement measured
(173) and hence falsifiable. No claim of progress beyond that is made in the file,
and none is made here.

**Why this reframing sharpens the carrier-object question.** `AtomicZeroSide` is a
depth-graded (`k → ∞`) convergence statement whose summands are manifestly
nonnegative by construction. What a carrier object must supply is no longer "a
positivity certificate" (that part is free now) — it is a reason, structural rather
than estimated, that **restricting the sum to on-line ordinates loses nothing**:
that off-line zeros, if any existed, could not carry any part of `weilForm`'s mass
that on-line zeros fail to supply. This is the requirement list's actual target
below.

---

## Part 1 — the HJO paper's method, anatomized

**Read whole, corrected against a loose first impression.** The dispatch's own
framing describes the paper as closing the gap "by finding a new carrier object —
the Quot scheme of the torus-knot singularity." Having read all 21 pages, this is
half right and worth stating precisely, because the imprecision matters for the
transplant question: the Quot-scheme *definition* (Theorem 1, due to a companion
paper [10], Huang–Jiang–Oblomkov, "in preparation," not re-derived in this paper)
supplies the *object* and its exact combinatorial shape; the paper's actual *proofs*
of Theorem 6 (the four new identities, `b = 4, 5, 7, 8`) are, cases `b=4,5,7`, pure
elementary `q`-series algebra, and case `b=8`, a *different* structural device — a
noncommutative-Gröbner-basis/holonomic-closure certificate — not a direct geometric
argument re-invoking the Quot scheme. Three distinct structural devices are at work,
in a definite order, and only the first is "the Quot scheme" as such.

**Device A — the geometric PD-form-on-a-cone (Theorem 1 + [8]).** `Z_{a,b}(q)` is
*defined* as a point-count on the variety `M_n(F_q)` of nilpotent matrix pairs
`(A,B)` with `A^a = B^b` on the singular curve `x^a = y^b` — not chosen for
convenience but forced by the geometry of commuting-nilpotent-pair moduli. This
geometric origin fixes, exactly and rigidly:
- the quadratic form `Q(n) = Σ_{i,j∈G} U(j−i) n_i n_j` on the numerical-semigroup
  gap set `G`, proved **positive definite with an explicit, uniform floor**
  `Q(n) ≥ ‖n‖² / |G|²` for every `n` in the cone `C_ℝ` at once — not per-`n`
  estimated, an algebraic bound holding on the whole cone by construction (cited to
  Huang's separate paper [8], "A quadratic form generalization of rational dinv");
- the exact charge function `r_{a,b}(i) = min{a,b,dist(ai,(a+b)ℤ)} − 1 + 1_{(a+b)ℤ}(i)`
  on the product side, which the paper notes *by inspection of the definition*
  obeys the reflection `r_{a,b}(i) = r_{a,b}(a+b ± i)` — a structural involution
  about the level `a+b`, present because of *how the charge is defined*, not proved
  case by case. (This is the direct analogue, arithmetically, of the classical
  numerical-semigroup Frobenius symmetry `j ↦ f − j` on the gap poset `G`, `f = max G`,
  which the paper also uses explicitly, e.g. in Lemma 10's proof.)

**What Device A buys that an estimate could not:** convergence of `Z_{a,b}(q)` is
not proved by bounding tails — it follows because `Q` is *provably* bounded below by
an explicit quadratic on the *entire* cone simultaneously, and the reflection
symmetry that the eventual identity needs is *automatic* in the object's definition,
not something to be separately verified at every `(a,b)`.

**Device B — the sum-to-sum refinement (Conjecture 5).** The paper does not attack
the original sum-to-product identity (Conjecture 2/the HJO conjecture) directly.
It states a *finer* identity with extra free parameters `r_1 ≥ r_2 ≥ ⋯ ≥ r_k ≥ 0`
(a depth `k`, tied to `b` via `k = ⌈b/3⌉`-type bookkeeping) which (i) is shown, by a
"straightforward" summation over `r_1,…,r_k` using cited identities of Warnaar, to
*imply* the original conjecture, and (ii) is what actually gets proved. This is the
paper's real methodological move: **refine until the identity is depth-uniform and
tractable**, then prove the refinement, then discharge the original by summation —
exactly the shape of the project's own repeated "witness coordinates" attempts.

The `q = 1` specialization of the refinement (Theorem 7) is proved by an explicit
**depth-uniform bijection** (Lemma 10): nested sets `R_ℓ ⊆ R_{ℓ−1} ⊆ ⋯ ⊆ R_1`
of prescribed sizes, biject with tuples `(M_1,…,M_ℓ)` satisfying an inclusion chain,
for *every* `ℓ ≥ 1` at once, by one inductive construction — not a per-`ℓ` estimate,
a single combinatorial machine parameterized by the depth.

**Device C — holonomic/Ore-algebra closure (the `b=8` fallback, where Device B's
elementary trick provably fails).** Remark 11 states this in so many words: the
`q`-Vandermonde/`q`-absorption chaining that closes `b = 4, 5, 7` (each step
"miraculously" collapses the leftover quadratic form to depend on the summed
variables only through the new bound variable — an algebraic coincidence *forced*
by Device A's specific `Q`) **does not work in general**: "already for `b = 8` and
`b = 10` no ordering produces the correct power required by `Q_{3,b}`." For `b = 8`
the paper substitutes a genuinely different carrier: both sides of the target
identity (`S_4`, `S_2`, quadruple and double sums) are recognized as elements of a
common **D-finite (holonomic) module** over the noncommutative algebra of `q`-shift
operators. Recurrences are found for each summand via `q`-WZ theory (`qMultiSum`,
Riese's implementation of Wilf–Zeilberger/Zeilberger's algorithmic proof theory,
[16],[21],[22]); these are converted to explicit `q`-shift operators in an Ore
algebra; a **noncommutative Gröbner basis** of the left ideal generated by the
found annihilators is computed (Koutschan's `HolonomicFunctions`, [12]); and
**ideal-membership** (`OreReduce`) certifies that the operator annihilating one side
also annihilates the other. This reduces an *infinite family* of identities
(one per `(r_1,r_2,r_3)`) to a **finite** boundary-value check (values on two
diagonals, `R_1 ≥ R_2 ≥ 0` and a subdiagonal, checked by induction via a found
order-3 recurrence that also handles the `r_3 + 1 → r_3` reduction). Section 6.3.3
stresses the certificate is *independently verifiable* by elementary means
(cofactor identities `P = Σ c_k·g_k`, checked by direct operator-algebra expansion)
— the computer-algebra machinery produces a certificate, not an unauditable oracle
claim.

**Order and dependency, stated plainly:** Device A (geometry) supplies the object
and its floor + reflection; Device B (refinement) restates the target so a
depth-uniform proof becomes conceivable; Device C (holonomic closure) is the
fallback used exactly where B's elementary route is *proved* to fail, and it works
because both sides are honestly, unconditionally well-posed proper-`q`-hypergeometric
objects — holonomic closure is a closure property of the **function class**, not a
locational or existential claim about anything. **Remark 4** notes that after this
paper was finished, two of the same authors [13] proved the HJO conjecture for
*every* `b` coprime to 3 by a different argument that works by "verifying Conjecture
5" in general — i.e. the depth-uniform refinement (Device B), not case-by-case
machinery, is the actual master key; Devices A and C are what closed the four cases
that could be closed by hand before the general refinement was found.

**Tier marks:** Theorem 1/Conjecture 2/Device A — theorem-grade (published, [10]
cited as the source, this paper does not re-derive it). Theorem 6/Lemma 15/Device C
— theorem-grade, computer-algebra-assisted, independently auditable per §6.3.3 (and
now further checked by AxiomProver's Lean certificate, §8 — an external, independent
formalization this paper itself flags as new practice, cross-checking Theorem 3/6/7
against [19]). Theorem 7/Lemma 10/Device B at `q=1` — theorem-grade, elementary
bijection. The Remark-4 general closure — theorem-grade by citation, not read here
(the paper [13] itself is not in the inbox; its method is described only at the
level of "verifies Conjecture 5 in general," not detailed).

---

## Part 2 — the template question, aimed at `AtomicZeroSide`

### 2.1 The primary axis: depth grading × involution symmetry

The two structural ingredients that did the actual work in Part 1 — Device A's
depth-graded, uniformly-floored quadratic form, and its built-in reflection
`r_{a,b}(i) = r_{a,b}(a+b±i)` — are the axis this section scores every candidate
against, because they are precisely the two things `AtomicZeroSide` currently lacks
structurally and needs:

- **Depth grading required.** `AtomicZeroSide` is already depth-graded by
  construction — `k` (the ordinate-sum truncation) plays Q(n)'s role, and
  `zeroSide_nonneg`/`zeroSide_monotone` (both proved, `TowerLimitClosed.lean`) give
  a monotone, manifestly-nonnegative partial-sum ladder at every `k`, matching
  Device A's "positive at every point of the cone, uniformly" shape *for the part
  that's already free*. What is **missing** is the analogue of `Q(n) ≥ ‖n‖²/|G|²`
  as a *ceiling*, not a floor: a proof, from the carrier's own structure, that the
  `k → ∞` limit of the on-line-only partial sums **cannot fall short of**
  `weilForm x g` — i.e., that no positive mass is hiding in points the carrier's own
  definition excludes. Device A's floor is a *lower* bound that guarantees
  convergence; the analogous requirement here is closer to a *completeness* or
  *spectral-exhaustiveness* bound: the carrier's on-line locus must be provably
  “all there is,” uniformly in the window `g` and the level `x`.
- **Involution symmetry required, structurally, not verified.** HJO's reflection
  `r_{a,b}(i) = r_{a,b}(a+b±i)` holds *because of how the charge is defined* — any
  point of the object automatically respects it; nothing is checked after the fact.
  The project's analogous involution is the functional-equation/Fricke reflection
  `s ↦ 1−s` (equivalently `u ↦ x/u` on the window's log-coordinate, confirmed
  numerically to commute with the truncated Weil form at ~1e-14, script 75; and the
  Atkin–Lehner cusp swap `0 ↔ ∞` sitting literally inside the level-`p` scattering
  matrix, "THE DRIVE, CONTINUED," proof.md 2026-08-31). **The requirement, sharp
  version:** a carrier object whose points are *by definition* the fixed locus (or
  the self-paired orbits) of this reflection — so that "the ordinate is on the
  critical line" is not a property to be separately established for each `γ(i)`
  but is instead what it *means* to be a point of the carrier. HJO's `r_{a,b}(i)`
  never has to be checked against the reflection; it is built from a `dist(ai,
  (a+b)ℤ)` construction whose symmetry is visible on sight. The corresponding
  demand on any RH-side candidate: an object whose defining data makes "off-line
  zero" not merely false but *not a well-formed point of the object at all* —
  the same way `r_{a,b}` never has an off-reflection value to rule out.

### 2.2 The ledger's dead routes and survivors, restated against `AtomicZeroSide`

**Dead routes (established, not to be re-attempted as closers):**
- **No linear-square witness family, of any size.** The 2026-08-31 "TOWER LIMIT,
  ASSEMBLY ATTEMPT №1" hand-proof (proof.md 21444–21464): any `c = T·g` witness with
  `lim Q_k = ⟨c, S̃c⟩` requires `TᵀS̃T = W` as quadratic forms, which exists **iff**
  `W ⪰ 0` — the witness family is *equivalent* to the goal, not a route to it, at
  any size. `TowerLimitClosed.lean` records this explicitly as a route not walked
  ("Routes not walked," citing this exact obstruction) and builds `zeroSide` instead
  from the *spectrum* (values of `ĝ` at named ordinates), which is the
  re-coordinatization the obstruction itself named as the one that survives.
- **No family-eigenvalue-square witness** (225's measured size obstruction and the
  2026-08-30 family-constant `μ_f` argument) — also explicitly listed as not
  attempted in `TowerLimitClosed.lean`.
- **No naive discrete-cuspidal-spectrum transfer.** The project's own Krein anchor
  (proof.md, quoted again in the companion note, lines 166–168): "ζ is **not**
  cuspidal... the finite-cuspidal→ζ blindness is a **feature**." Ramanujan/Deligne
  bounds, Selberg's `λ₁ ≥ 3/16`, and every place the project uses `8 > 7`-type Krein
  bounds are theorems about the discrete cuspidal spectrum; Phillips–Sarnak (1985)
  corroborates from the opposite direction that whatever rigidity `Γ₀(N)`'s discrete
  spectrum enjoys comes from arithmeticity (Hecke operators), not from dynamics —
  so it does not transfer to the continuous/Eisenstein spectrum where `ζ`'s zeros
  actually live.
- **No non-trapping/resonance-location dynamical estimate** (BREAK 1, companion
  note): Naud (2005), Dyatlov–Zahl (2016), Bourgain–Dyatlov (2017) all require
  `Γ` convex-cocompact — no cusps, limit-set dimension `δ < 1`. Every `Γ₀(N)` has
  cusps and `δ = 1`; the golden-prime tower does not approach this regime as
  `N → ∞` (cusp count grows, not shrinks).
- **No fact about the hyperbolic/geodesic term reaching the parabolic term**
  (BREAK 2, companion note): in the Selberg trace formula the geodesic-selection
  data (`Γ₀(167)`'s blocked trace-3 class) lives in `H(h)`, disjoint by the trace
  formula's own conjugacy-class partition from `P(h)`, the unique home of `ζ'/ζ`.
  However arithmetically exact the geodesic-blocking mechanism is, it cannot alter
  `P(h)` — a definitional fact, not an estimate that might someday be sharpened.

**Survivors (established, theorem/computation-grade, available to build on):**
- **Deligne positivity per level** — `|a_p| ≤ 2√p`, the discrete-spectrum tool that
  works everywhere the project has used it, but is precisely the tool BREAK 1/2
  above show is orthogonal to the continuous/Eisenstein sector `AtomicZeroSide`
  needs.
- **The exact level trace identity** — `LevelTraceIdentity167` (named in "THE WIRING
  SEALED," proof.md 2026-08-30, as one of the two kernel bricks alongside
  `DirichletCancel` that let `riemann_hypothesis_closed_ours` collapse to the one
  axiom).
- **The KM toolkit** — `km_log_potential_formula` (proved); "THE DRIVE, CONTINUED"
  shows the level-`p` local scattering denominator `p^{1+2ir} − 1` IS the KM Euler
  factor — the proved KM calculus is the local piece of the tower's scattering
  measure.
- **Channel unitarity** — `ChannelUnitarity.channel_unitarity`/`.ward_floor`/
  `.ward_floor_pos` (Lean, pure trio): at every level `p > 1`, every angle,
  `|(p−1) ± 2i√p sin θ|² = (p−1)² + 4p sin²θ`, strictly positive, zero margin. This
  is `ScatteringRigidity.lean` Part 0, imported not reproved.
- **The Krein pair structure** — `pairDensity`, `peak_height_excess =
  (2β−1)²/(β(1−β))` (Lean, new closed form): an off-line pair's Lorentzian peak
  exceeds the on-line value `4` by an exact, computable amount, strictly positive
  iff `β ≠ 1/2`. Pointwise, single-pair, single-center — exactly rigorous where it
  reaches, and exactly the reach it lacks (see 2.3).
- **The `ζ(−1)` paid mode** — `mass_is_zeta_value` (`Σⱼ 1/wⱼ = (1−p)·ζ(−1)`, pure
  trio, both at `p=167` and `p=251`, plus the tower-general identity), and the
  independent finding (203 SEALED, proof.md 17542–17620) that the geometric measure
  carries **exactly one** negative weight, `H(0) = −1/12 = ζ(−1)`, at the spectral
  edge — a fully-priced, isolated archimedean/pole boundary term, not an estimate.

### 2.3 The disanalogy that matters (the honest finding of this note)

HJO's zero-margin gap and `AtomicZeroSide`'s zero-margin gap look identically
shaped from a distance — "a sum equals a product/limit, with no evident reason it
should" — but they differ in a way that bears directly on whether a Quot-scheme-style
carrier transplants.

**In HJO, both sides of every identity attacked are honestly, unconditionally
well-posed before the proof starts.** `S_4(r_1,r_2,r_3)` and `S_2(r_1,r_2,r_3)` are
both convergent sums over an explicit, geometrically-defined cone with a proven
positive floor; the open question is *combinatorial complexity* — does one
particular rearrangement/telescoping/holonomic-closure argument show they're equal —
never *whether the objects summed over exist or are what they claim to be*. This is
exactly why Device C (holonomic closure) works: D-finiteness is a closure property
of the *function class* (proper `q`-hypergeometric multisums), established by
Zeilberger/WZ theory unconditionally, and it can certify an identity between two
already-legitimate objects without knowing anything else about them.

**`AtomicZeroSide` is not that shape.** Weil's explicit formula (unconditional, no
RH needed) already identifies `weilForm x g` with a sum over **every** nontrivial
zero of `ζ`, on-line or off, each weighted by a term that is only of the pure
`cosTransform(g,γ)²` form when `β = 1/2` for that zero; an off-line zero's true
contribution to the unconditional sum has a different (exponentially growing or
decaying, not simply cosine-transform) shape. `IsCriticalOrdinate` restricts the
existential quantifier in `AtomicZeroSide` to on-line ordinates *by fiat*. So the
statement is not "does a known identity between two well-posed sides hold" — it is
close to "do the off-line zeros, if any exist, fail to contribute anything the
on-line sum doesn't already supply" — which is most of RH's own content, restated.
`TowerLimitClosed.lean`'s own docstring says this precisely: the statement "is
implied by [explicit formula + RH]" and "sits at RH strength."

**Consequence for the transplant question.** A carrier object that merely organizes
an identity between two pre-existing, already-legitimate quantities (Device A/C's
role in HJO) cannot by itself close this gap, however elegant — because the
"two sides" here are not both innocently well-posed; one of them (the on-line-only
zero side) is well-posed only if the thing being proved is already true. What is
needed instead is closer to Device A's *other* function in HJO — not "organize an
identity" but "constrain, by the object's own definition, what points can exist at
all" (the way membership in `M_n(F_q)` forces `A^a = B^b` identically, no separate
check). The candidates below are scored on whether they do that.

### 2.4 Candidates assessed

**(a) The adele class space (Connes).** *Depth axis:* present and quantified — `λ`
(prolate truncation) with an explicit rate on `k̂_λ → Ξ` (Fact 6.4,
`c·λ^{−(1/2−α)}(1−2α)⁻¹`, proved classically). *Involution axis:* the evenness of
the minimizer is exactly Tom's reading of the `κ`-symmetry condition, but the
adele class space's own definition does **not** force it — it is precisely §6.6(i),
the open step, and the project's own high-precision numerics (74–76) show it
measured true only at low resolution (`x=5`) with margins that do not obviously
persist as depth grows (Connes' own letter needed `1e-55` precision at higher `λ`).
So: excellent depth grading, but the involution is the thing still needing proof,
not something inherited from the object. *Circularity:* none found — a real,
independent program. **Verdict: partial fit, weak on the axis that matters most.**

**(b) Quot/Hilbert schemes of the modular curve, or of the quaternion order's
ideal classes.** This is the most literal transplant of HJO's own template — and
the project already *has* the corresponding object: `S = D^{−1/2}B₂D^{1/2}`,
real-symmetric at every level by the Eichler identity, "zero margin needed" (the
"framework-native close" entry, proof.md 2026-07-01). *Depth axis:* excellent —
exact at every level `p`, uniform, zero-estimate, exactly matching Device A's
uniform floor in spirit. *Involution axis:* excellent and structural — the
Atkin–Lehner/Fricke involution `W_p` (cusp swap `0 ↔ ∞`) is built into the level-`p`
scattering matrix's own definition (`ScatteringRigidity.lean` Part 0/"THE DRIVE,
CONTINUED" item 1), exactly the "no separate check needed" property Device A has.
*But:* BREAK 2 (companion note, §Part 3) proves this object's data lives entirely
in the Selberg trace formula's hyperbolic term `H(h)`, disjoint by definition from
the parabolic term `P(h)` where `ζ'/ζ` — and hence any zero, on-line or off — lives.
**Verdict: the single best-structured object in the project's toolkit, and
provably the wrong sector.** A "Quot scheme of the cusp itself" or of the
Eisenstein constant-term data, living natively in `P(h)`, would be the fix — no
such classical object is named in this note's reading; flagged as speculative
synthesis, not a citation.

**(c) The prolate-spheroidal operator family (Connes–van Suijlekom).** *Depth
axis:* the strongest of any candidate — Slepian–Pollak (1961, classical, 60 years
old) gives a SIMPLE, strictly-ordered eigenvalue ladder `1 > ν₀ > ν₁ > …` at every
`λ`, by the operator's own definition, no estimate. *Involution axis:* also the
strongest — the ladder's eigenfunctions have **alternating parity**
(`h_{n,λ}`, parity `(−1)ⁿ`) built into the classical theorem, not verified after
the fact. Proof.md's own 2026-07-01 "Slepian route" entry already recognized this:
"§6.6(i) reduces to ONE LEMMA... the E-map/Weil perturbation of the prolate ladder
is smaller than half the interlacing gaps, uniformly in `λ`." *The catch:* that one
lemma — the perturbation bound — is not supplied by Slepian–Pollak; it is a
restatement, in the prolate family's own coordinates, of the same open content.
**Verdict: best-fitting candidate on both axes simultaneously, but it reduces the
gap to its sharpest known form rather than closing it** — proof.md's own "CAUTION,
do not corner the lemma" entry (2026-07-01) already says as much.

**(d) The Lax–Phillips semigroup.** Directly assessed and rejected, BREAK 1: their
own automorphic scattering theory (1976) establishes meromorphic continuation, the
functional equation `φ(s)φ(1−s) = 1` (a real involution, matching the free/Ward
half), and resonance existence for groups like `PSL(2,ℤ)`, but is explicitly not
built for resonance-*location* control — that needs the non-trapping theorems,
which require convex-cocompactness, which `Γ₀(N)` never has. *Depth axis:* wrong —
the depth parameter that would need to shrink (`δ`, trapped-set dimension) does not
shrink along the tower; cusp count *grows*. **Verdict: rejected, already disproved
as tonight's route (BREAK 1), no new argument here changes that.**

**(e) The project's own crystal tower / level-`p` scattering channels** (the object
"THE DRIVE, CONTINUED" derived by hand). Restates (b) in the project's native
language; same verdict — excellent depth grading (`ward_floor_pos`, exact at every
`p`, Lean-proved) and a real structural involution (the Atkin–Lehner split inside
`channel_unitarity`), but BREAK 2 places it in `H(h)`, disjoint from `P(h)`.

**(f) A "holonomic closure" analogue (Device C, methodological transplant, not an
object).** Assessed per §2.3's disanalogy: Device C works in HJO because both sides
are unconditionally well-posed before the certificate runs — holonomicity is a
closure property of a friendly function class, agnostic to existence/location
questions. `weilForm x g` and `zeroSide g γ k` restricted to *on-line* `γ` are not
both unconditionally well-posed in that sense (see 2.3); no evidence in this
reading that either satisfies a finite-order recurrence in `k` or `x` independent
of RH. **Verdict: does not transplant as stated — flagged as the paper's real
methodological lesson (refine, then find a closure property) rather than a specific
object, and the disanalogy is exactly why it doesn't close this particular gap.**

### 2.5 Summary table

| candidate | depth axis | involution axis | circularity | verdict |
|---|---|---|---|---|
| Adele class space (Connes) | strong, rate-quantified (Fact 6.4) | absent — is the open step | none found | partial; weak on the axis that matters |
| Quot/Hilbert scheme of quaternion ideals / modular curve | exact, zero-margin, every level | exact, structural (Atkin–Lehner) | none found | best-structured, wrong sector (BREAK 2) |
| Prolate-spheroidal family (Connes–van Suijlekom) | exact, classical (Slepian–Pollak) | exact, classical (parity ladder) | none found | best-fitting on both axes; restates rather than closes the gap |
| Lax–Phillips semigroup | wrong axis (`δ` doesn't shrink on the tower) | present (functional equation) but only the free half | none found | rejected (BREAK 1) |
| Project's own crystal tower | exact, zero-margin, Lean-proved | exact, structural | none found | same as quaternion-ideal case; wrong sector |
| Holonomic/Ore-algebra closure (methodological) | n/a (not an object) | n/a | disanalogy makes it RH-adjacent if forced | does not transplant as stated |

No candidate assessed is RH-circular in the sense of assuming the zeros' location to
derive the location — each failure mode above is a *structural* mismatch (wrong
trace-formula term, or the involution/completeness step left open), not a hidden
appeal to RH. The one place circularity would enter is exactly the disanalogy of
2.3: any attempt to *assume* `IsCriticalOrdinate` is exhaustive as part of an
object's definition, rather than deriving exhaustiveness from the object's
structure, would smuggle RH into the carrier's construction. None of the six
assessed here do that; it is named as the trap to avoid in any next attempt.

---

## Part 3 — verdict and proposed next steps

**Verdict, three sentences.** HJO's method supplies a genuine, importable
*template* — depth-graded object with a provable uniform floor, plus a structural
(not verified-after-the-fact) involution, refined until a closure property
(bijection or holonomicity) becomes available — but no classical object assessed
here satisfies both halves of that template *and* lives in the continuous/Eisenstein
sector `AtomicZeroSide` actually needs: the project's own crystal tower and its
quaternion-ideal analogue of HJO's Quot scheme nail both axes but are proved
(BREAK 2) to sit in the wrong Selberg-trace-formula term, while the
prolate-spheroidal family sits in the right analytic neighborhood and nails both
axes classically but only restates the open convergence identity in sharper
coordinates rather than closing it. The deeper obstruction, surfaced by reading
HJO closely rather than by assumption, is a disanalogy: HJO's carrier objects
organize identities between two sides that are honestly well-posed before the proof
starts, whereas `AtomicZeroSide`'s restriction to on-line ordinates is not yet
known to be well-posed independent of RH, so a carrier here must do more than HJO's
did — it must make "off-line points don't exist, or don't matter" a structural
fact of its own definition, not an identity to be matched.

**Two proposed next steps (proposals only — no runs, no Lean edits):**

1. Register an instrument (in the project's existing style — hypotheses fixed
   before running, per the ledger's own discipline) that asks, numerically, whether
   the prolate-spheroidal ladder's parity involution (candidate c) is *provably*
   inherited by the E-map/Weil-form perturbation at the SAME resolution the project
   already has data for (76's `x = 5` even-vs-odd margins, `×61`/`×70`) — i.e.,
   treat candidate (c) not as a closer but as the sharpest available restatement,
   and measure whether the margin *grows* or *shrinks* as depth increases along the
   integer-level tower `TowerLimitClosed.lean` just proved suffices
   (`towerLimitIdentity_of_natLevels`) — a depth-uniform version of 76's single-`x`
   measurement, now targeted precisely at `AtomicZeroSide`'s `k`-indexed structure
   rather than the older `StabilityHypothesis` framing.
2. Name, explicitly and honestly (as a registered open question, not a claim), what
   object — if any — would play Device A's role *inside* the parabolic/Eisenstein
   term `P(h)` specifically: i.e., search (rebuild-rule discipline: mathematical
   names, not project names) for a moduli-theoretic or holonomic-closure
   description of Eisenstein-series constant-term data / scattering-determinant
   zeros at level `p`, in the same spirit as HJO's moduli of commuting nilpotent
   pairs, before assuming none exists — this note's own search was scoped to the
   vendored corpus and Mathlib (confirmed absent there) and to the six named
   candidates, not to the wider classical literature on Eisenstein-series moduli.
