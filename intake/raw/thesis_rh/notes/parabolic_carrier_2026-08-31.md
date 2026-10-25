# The parabolic-native carrier — Solomon's zeta of the rank-2 module at level p, built out as far as honest mathematics allows

*Construction dispatch, 2026-08-31. No builds, no computations run — hand mathematics
plus precise citation. Read in full before writing: `TowerLimitClosed.lean` (420
lines), `notes/hjo_solomon_brandt_map_2026-08-31.md` (429 lines),
`notes/carrier_object_template_2026-08-31.md` (500 lines), `Refs/_inbox/2608.15219v1.pdf`
(Huang–Lau–Ono–Paule, all 21 pp), and `proof.md` lines 21055–21230 (the level trace
identity gate, Gap A's naming) and 21560–21886 (the phase measure, width rigidity, and
"THE DRIVE, CONTINUED" — the crystal's own scattering-channel derivation, read verbatim,
through to its live edge). Every claim below is tiered: **[cite]** (a published fact,
with exact citation, confidence noted), **[derivation shown]** (worked by hand in this
note, checkable line by line), **[identification]** (a defensible structural reading,
not a proof), **RH-STRENGTH** (flagged, boxed, never laundered as progress), and
PROPOSED — NOT RUN (an instrument description only).*

---

## 0. The rebuild-rule search (done first, terms shown, absence demonstrated)

Searched `16_riemann_hypothesis/lean_rh_final/SpherePacking/` (all subdirectories) and
`16_riemann_hypothesis/lean_rh_final/.lake/packages/mathlib/Mathlib/` (this toolchain's
vendored Mathlib), case-insensitive, for the terms the dispatch named plus the terms
`hjo_solomon_brandt_map_2026-08-31.md` already used (re-run independently rather than
trusted from the prior note):

- `solomon`, `bushnell`, `reiner` — **zero hits**, corpus and Mathlib.
- `hermitenormalform` / `hermite_normal_form` / `HermiteNormalForm` — **zero hits**.
- `submoduleZeta` / `SubmoduleZeta` / `sublattice` — zero hits for the arithmetic
  meaning; the only `sublattice` hits are order-theoretic (`Mathlib/Order/Sublattice.lean`
  and neighbors — meet/join lattices, unrelated to ℤ-module sublattices) plus four
  Sage-adjacent Lean files under `Dim24/Uniqueness/BS81/` that use "sublattice" in the
  Leech-lattice/Niemeier sense (Construction A, unrelated to Solomon-zeta counting).
- `arithmeticorder` / `IsMaximalOrder` / `zetaOfOrder` / `QuaternionOrder` — **zero hits**.
- `Matrix.SpecialLinearGroup` — present, but every hit is in `ModularForms/*` slash-action
  code (`ThetaDerivIdentities.lean`, `Lv1Lv2Identities.lean`, `JacobiTheta.lean`, …) or
  Dim8/Dim24 magic-function machinery — none of it does Hermite-normal-form sublattice
  counting; it is the group acting on the upper half-plane, not the group parametrizing
  index-n subgroups.
- `DedekindZeta` — **one real hit**, read in full:
  `Mathlib/NumberTheory/NumberField/DedekindZeta.lean` (Xavier Roblot, 2025). It defines
  `NumberField.dedekindZeta K s := LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s`
  for a **commutative** number field `K` and proves the Dirichlet class-number-formula
  residue at `s = 1`. No functional equation is stated in this file (only the residue).
  This is the `n = 1`, commutative case of Solomon's own formalism (§1.1 below) —
  named here as the nearest object in the corpus, and the file whose absence-of-a-Solomon-
  reduction is being claimed: nothing downstream of it touches non-commutative orders,
  rank-`n` modules, or functional equations.
- `functional equation` + Dedekind/zeta search inside `Mathlib/NumberTheory/` — the one
  relevant hit is `Mathlib/NumberTheory/LSeries/RiemannZeta.lean`, which DOES carry the
  classical functional equation, read directly: `riemannZeta_one_sub`
  (`riemannZeta s = 2 * (2*π)^(s-1) * Gamma (1-s) * sin(π*s/2) * riemannZeta (1-s)`, for
  `s ≠ 1` and `s ≠ -n`) and its completed-zeta form `completedRiemannZeta_one_sub`
  (`completedRiemannZeta s = completedRiemannZeta (1-s)`). This is the base (`n=1`) case
  of the functional-equation family this note needs; Mathlib carries it, theorem-grade,
  and it is used below (§3.2) as the anchor the `n=2` Solomon-zeta functional equation
  degenerates to conceptually.

**Verdict of the search: confirmed absence, not unsearched absence, for every non-commutative
or rank-≥2 piece of Solomon's/Bushnell–Reiner's formalism; the corpus supplies exactly the
`n=1` commutative case (`dedekindZeta`, no functional equation stated) and Mathlib's own
classical `ζ(s)` functional equation (`riemannZeta_one_sub`, stated and proved).** This
dispatch is therefore built from the published literature (verified against primary or
near-primary sources where a fetch succeeded — see §3, several formulas below were
independently hand-checked, not merely quoted) and the project's own ledger, exactly as
the two prior notes were.

---

## 1. The object, Solomon's formalism written out for this case

### 1.1 The crude object: Λ = ℤ acting on M = ℤ², and why it is Gap A itself

Solomon's zeta function of a lattice `M`, faithful module over an order `Λ` in a
semisimple ℚ-algebra `A` **[cite: L. Solomon, "Zeta functions and integral
representation theory," Adv. Math. **26** (1977), no. 3, 306–326 — HJO's own ref [17],
confirmed present in the paper's bibliography, read directly, p. 21 of
`2608.15219v1.pdf`]**:
```
ζ_{Λ,M}(s) := Σ_{N ⊆ M, Λ-submodule, [M:N] < ∞} [M:N]^{-s}.
```
The dispatch's step 1 names the case Λ = ℤ, M = ℤ² — the **trivial (scalar) order**
acting on the standard rank-2 lattice, i.e. every finite-index **subgroup** of ℤ² is
automatically a Λ-submodule (Λ acts by scalars, so submodule = subgroup — no separate
module structure to respect).

**The counting, done by hand.** Every finite-index subgroup `N ⊆ ℤ²` has a unique
Hermite normal form: `N` is generated by `(a,0)` and `(b,d)` with `a,d ∈ ℤ_{>0}` and
`0 ≤ b < a` **[derivation shown — elementary HNF for rank-2 sublattices, standard]**.
The index is `[ℤ²:N] = ad`. Fixing the index `n = ad`, the number of admissible `b` is
exactly `a`, so the number of index-`n` subgroups is
```
r(n) = Σ_{ad=n} a = Σ_{d|n} (n/d) = Σ_{d|n} d = σ₁(n)
```
(reindex `a = n/d`). **[derivation shown, correct — hand-checked]**. Since
`σ₁ = 1 * Id` (Dirichlet convolution of the constant function and the identity
function), and `L`-series turn Dirichlet convolution into multiplication of `L`-series,
```
ζ_{ℤ,ℤ²}(s) = Σ_n σ₁(n) n^{-s} = ζ(s) · ζ(s−1).
```
**[derivation shown, elementary]**. This is Solomon's own `n = 2` worked case (HJO's
citation trail, §1.1 of `hjo_solomon_brandt_map_2026-08-31.md`), and it is
**independently confirmed, theorem-grade, by a second citation chain I verified directly
in this dispatch**: Grunewald–Segal–Smith, *Subgroup growth and zeta functions*, Invent.
Math. **93** (1988), 185–223, Prop. 1.1, restated verbatim in C. Voll, "Functional
equations for zeta functions of groups and rings," Ann. of Math. **172** (2010),
1181–1218, p. 1182: *"for `G = ℤⁿ` it is known from [14, Prop. 1.1] that*
`ζ_G(s) = ∏_{i=0}^{n-1} ζ(s-i)`*, where* `ζ(s) = ∏_p 1/(1-p^{-s})`*."* **[cite — read
directly, full text extracted from the PDF, this exact page, this exact formula]**. For
`n = 2` this is `ζ(s)ζ(s-1)`, exactly.

**Local factor**, at every prime `q`:
```
ζ_{ℤ,ℤ²,q}(s) = ζ_q(s)ζ_q(s−1) = 1 / [(1−q^{−s})(1−q^{1−s})].
```
This is the local (spherical) Hecke `L`-factor of the degenerate principal series
induced from the pair `(1, |·|^{-1})` — the **non-cuspidal, Eisenstein** local factor for
`GL_2` — matching the "native in `P(h)`, not `H(h)`" requirement
`carrier_object_template_2026-08-31.md` §2.4(b)/(e) named as the fix needed for BREAK 2.
**[identification — the automorphic-representation-theoretic reading of the classical
`GL_2` local `L`-factor is standard, moderate-high confidence, not re-derived from
scratch here]**

**The cone.** Solomon's `C_ℝ` (HJO's Device A, an entire separate positivity theorem
needed to make it work — §Part 1 of `carrier_object_template_2026-08-31.md`) collapses
here to nothing: the grading variable is `[M:N] ∈ ℤ_{>0}`, a **positive integer by
construction**, no quadratic form, no floor theorem, no cone restriction. This is a
**sharper** version of "positivity for free" than even the crystal's own `Nrd(α)` case
(`hjo_solomon_brandt_map_2026-08-31.md` §4.2, which needed "ramified at ∞" to get
positive-definiteness of an actual quadratic form) — here there is no quadratic form to
begin with, just an index function bounded below by `1` trivially, for every nonzero `N`.

### BREAK (tautology) — named precisely, per the dispatch's own invitation

**The crude object supplies no leverage on Gap A. It IS Gap A.** `Λ = ℤ`, `M = ℤ²` sees
no arithmetic of any prime — ℤ is unramified everywhere, trivially (it is the ring of
integers of ℚ itself) — so `ζ_{ℤ,ℤ²}(s) = ζ(s)ζ(s−1)` carries **no additional
moduli-theoretic structure beyond its own defining Dirichlet series**: no level, no
distinguished cusp, no involution beyond whatever `ζ(s)ζ(s−1)` already has as a raw
Dirichlet series. Any "positivity/floor statement about this object's moduli" that would
resolve Gap A is Gap A restated in HNF language, not new leverage. This is a clean,
checkable degeneracy, not a hedge: the object named literally in the dispatch's step 1
(before the parenthetical "or the appropriate Eisenstein module at level p") is a
**relabeling**, and is recorded as such so it is not mistaken for progress later.

This forces the construction to the parenthetical alternative — the level-`p` refinement
— which is where the dispatch's own instinct was right, and where the real content lives.

---

## 2. The refinement: the level-p Iwahori-structured module, and its exact match with the crystal's own scattering matrix

### 2.1 The object

Fix a prime `p` (the crystal's level; `p = 167` in the application). Let `M := ℤ_p²`
with basis `e₁, e₂`, and let
```
L₀ := ℤ_p·e₁ ⊕ pℤ_p·e₂  ⊂  M,     [M:L₀] = p.
```
`(M, L₀)` is the **standard model of the level-`p` structure**: `L₀` corresponds to the
cusp `∞` of `X₀(p)`, `M` to the cusp `0` (equivalently: this pair is exactly one **edge**
of the Bruhat–Tits tree `T_p` for `PGL_2(ℚ_p)`, and `Γ₀(p)\GL_2(ℚ_p)/GL_2(ℤ_p)` is
classically identified with the stabilizer of this one edge — **[cite — classical, e.g.
Serre, *Trees*, Ch. II; moderate-high confidence, not independently re-read in this
sandbox]**). This is the "appropriate Eisenstein module at level p" the dispatch's
parenthetical named.

**The depth-1 hand count — the mechanism, shown explicitly.** The index-`p` sublattices
of `M` correspond bijectively to the nonzero surjections `M → 𝔽_p` up to scalar, i.e. to
hyperplanes (= lines, since `dim = 2`) in `M/pM ≅ 𝔽_p²`, i.e. to `ℙ¹(𝔽_p)`:
```
#{N ⊂ M : [M:N] = p} = |ℙ¹(𝔽_p)| = p + 1.
```
**[derivation shown]**. This is the tree's own `(p+1)`-regularity, verified directly
rather than merely cited. `L₀` is the kernel of `(x,y) ↦ y mod p` — the line
`⟨e₂*⟩` in `Hom(M,𝔽_p)` — and it is **exactly one** of these `p+1` lines; the other `p`
lines are `⟨e₁* + c·e₂*⟩`, `c ∈ 𝔽_p`, giving `p` further index-`p` sublattices, all
distinct from `L₀`. **The split is `1 + p = p + 1`, exact, by direct enumeration**
**[derivation shown]** — this `1` vs `p` asymmetry is the combinatorial seed of the
`(p−1)` vs `(p^s − p^{1−s})` numerator asymmetry in the classical scattering matrix
(§2.2); carrying the depth-1 count to all depths `p^k` (recovering the full rational
function) is the standard Hecke-operator-on-the-tree generating-function computation,
which is **not** fully reproduced here — flagged **[cite — standard, e.g. Iwaniec,
*Spectral Methods of Automorphic Forms*, 2nd ed., the two-cusp `Γ₀(p)` scattering-matrix
computation — moderate confidence, not independently re-verified against the primary
source in this dispatch]**.

### 2.2 The exact match with the project's own scattering matrix

`proof.md`, 2026-08-31, "THE DRIVE, CONTINUED — the crystal's scattering channels
derived by hand," item 1 (read directly, quoted verbatim):

> *"The level-p scattering matrix splits on the Fricke involution. For Γ₀(p) (cusps ∞,
> 0) the constant-term matrix has the symmetric form*
> `c(s)/(p^{2s}−1)·[[p−1, p^s−p^{1−s}],[p^s−p^{1−s}, p−1]]` *— eigenchannels a ± b under
> the cusp swap 0 ↔ ∞ = ATKIN–LEHNER W."* **[hand; exact, per that entry's own tier mark]**

**Denominator identification, done by hand.** Solomon's local zeta of `M = ℤ_p²` at the
**doubled** argument `2s` is
```
ζ_p(2s)ζ_p(2s−1) = 1/[(1−p^{−2s})(1−p^{1−2s})].
```
Clearing denominators: `1−p^{−2s} = (p^{2s}−1)/p^{2s}` and `1−p^{1−2s} = (p^{2s−1}−1)/p^{2s−1}`,
so
```
(1−p^{−2s})(1−p^{1−2s}) = (p^{2s}−1)(p^{2s−1}−1) / p^{4s−1}.
```
**[derivation shown, hand-checked by cross-multiplication]**. **The `p^{2s}−1` factor
appearing verbatim in `proof.md`'s own, independently hand-derived scattering-matrix
denominator is exactly the vanishing locus of the `ζ_p(2s)` FACTOR of Solomon's zeta of
the rank-2 module** — the `ζ_p(2s)` half of the *product* `ζ_p(2s)ζ_p(2s−1)`, i.e. the
factor whose **global** pole sits at `2s = 1`, i.e. **`s = 1/2` — the critical line
itself, in this parametrization.** This is a genuinely new, checkable derivation (not
present verbatim in either prior note): the level-`p` scattering matrix's local
denominator is literally built from `ζ_p(2s)`, the shifted local zeta factor whose
functional-equation fixed point is the critical line. This explains, from Solomon-zeta
first principles rather than by observation, why `proof.md`'s independent KM-Euler-factor
identification (item 4 of the same entry: *"the local denominator `p^{1+2ir}−1` is the
Euler factor at `p` on the 1-line"*) lands exactly where it does.

**Coordinate reconciliation (a bookkeeping note, not a mathematical discrepancy).** Gap
A's own naming (`proof.md` line 21226) is `ζ(s)ζ(s−1)` — argument `s`, unshifted. The
scattering-matrix/phase-measure work (`proof.md` line 21571, read directly:
*"from `φ = ξ(2s−1)/ξ(2s)`"*) uses the **doubled** argument `2s` — the Maass/Eisenstein
spectral-parameter convention (`E(z,s) ~ y^s + φ(s)y^{1-s}`, pole at `s=1`, functional
equation `s ↔ 1−s`), not the Dirichlet-series convention. Both name the **same** pair of
shifted zeta functions `ζ(w), ζ(w−1)`; the two `s`'s used across the project's own notes
are related by an affine substitution (`w = 2s−1` roughly, matching `ζ(2s−1)`'s pole at
`s=1`), not two different objects. Flagged here explicitly so the two conventions are not
mistaken for two different findings.

### 2.3 The involution axis

**(a) The Fricke involution, structural, on the nose — hand-derived.** The Fricke matrix
at level `p` is `w_p = [[0,−1],[p,0]]`, `det = p`. Acting on `M`'s basis:
`w_p(e₁) = p·e₂`, `w_p(e₂) = −e₁`. Then
```
w_p(L₀) = w_p(ℤ_p e₁ ⊕ pℤ_p e₂) = ℤ_p(p e₂) ⊕ pℤ_p(−e₁) = p·(ℤ_p e₁ ⊕ ℤ_p e₂) = p·M.
```
**[derivation shown, hand-checked]**. Since the tree's vertices are lattices **up to
`ℚ_p^×`-homothety** (the standard convention — a lattice and its scalar multiple are the
same vertex), `[p·M] = [M]`, so `w_p` sends the vertex `[L₀]` to the vertex `[M]` —
**it swaps the two distinguished lattices that define the level structure, `L₀ ↔ M`,
i.e. cusp `∞ ↔` cusp `0`, by direct computation on the matrix's own definition, not
verified after the fact.** This is exactly HJO's Device A template: `r_{a,b}(i) =
r_{a,b}(a+b±i)` holds "because of how the charge is defined," never checked case by
case (§Part 1, `carrier_object_template_2026-08-31.md`) — here likewise, `w_p(L₀)~M` and
`w_p(M)~L₀` are visible on sight from `w_p`'s own matrix entries, once computed. It also
matches, structurally, the project's own independently-found statement (cited at
identification tier via `hjo_solomon_brandt_map_2026-08-31.md` §4.3(a), attributed there
to R4/`ANNOUNCEMENT.md`, script 70): *"Poisson duality on the operator's own lattices IS
the Fricke involution: `dual(L_ij) ≅ L_{π(i),j}` exactly."*

**(b) The Bushnell–Reiner / Grunewald–Segal–Smith local functional equation — exact
formula, cited and hand-verified.** Voll (2010, cited above), p. 1182, displays the
local functional equation for `G = ℤⁿ`, stated to hold **for all primes** (not merely
almost all — the paper's own emphasis):
```
∏_{i=0}^{n−1} 1/(1−p^{i−s})  |_{p → p^{−1}}  =  (−1)ⁿ p^{C(n,2)−ns} ∏_{i=0}^{n−1} 1/(1−p^{i−s}).
```
**[cite — displayed formula, read directly from the PDF, this exact page]**. For `n = 2`
this reads `ζ_{ℤ²,p}(s)|_{p→p^{−1}} = p^{1−2s}·ζ_{ℤ²,p}(s)`. **Hand-verified in this
dispatch** by direct algebra:
```
1/[(1−p^s)(1−p^{s−1})]   =?   p^{1−2s} / [(1−p^{−s})(1−p^{1−s})]
```
Cross-multiplying, both sides expand to `1 − p^{1−s} − p^{−s} + p^{1−2s}` **exactly**
**[derivation shown, hand-checked term by term]**. This is the precise, exact, at-every-
prime "involution axis" for the **unramified** local factor of the rank-2 module — a real
functional equation, not an estimate, genuinely in the shape HJO's Device A supplies.

Its *conceptual* origin, per Theorem A's own proof sketch (Voll, p. 1183, read directly):
*"the numbers `b_V(p)` may be expressed as alternating sums of Frobenius eigenvalues. The
operation `p → p^{−1}` is performed by inverting these eigenvalues"* — i.e. the
`p ↔ p^{−1}` involution is the **arithmetic shadow of Poincaré duality** on the variety
whose `𝔽_p`-point counts generate the local zeta function. **[cite, standard Weil-
conjectures fact, high confidence]**. **This is the same species of mechanism as HJO's
own Device A** (§Part 1, `carrier_object_template_2026-08-31.md`): HJO's `M_n(𝔽_q)` is
*also* a variety over a finite field (Theorem 1), and its structure ultimately rests on
the same point-counting/Weil-conjectures machinery. **[identification]** — a genuine,
unforced connective observation, not load-bearing for the target statement below.

**(c) The general programme, cited at title/existence tier, formula NOT independently
recovered — flagged, not fabricated.** Solomon's 1977 paper states **two** conjectures
about zeta functions of orders; Bushnell and Reiner proved the first
**[cite: C. J. Bushnell, I. Reiner, "Zeta functions of arithmetic orders and Solomon's
conjectures," Math. Z. **173** (1980), 135–161; announced in Bull. Amer. Math. Soc.
(N.S.) **2** (1980), no. 2, 306–310, same authors, same title minus "arithmetic orders"
— both confirmed to exist via search, neither read in full in this dispatch: existence
and venue confirmed, exact theorem statements NOT independently verified here]**. The
**second** conjecture — a functional equation relating the local zeta function of a
lattice to that of its **dual lattice/order** — was open until Osamu Iyama proved it
**[cite: O. Iyama, "A proof of Solomon's second conjecture on local zeta functions of
orders," J. Algebra **259** (2003), no. 1, 119–126 — confirmed to exist and to concern
"functional equations for local zeta functions of orders and their relationship to the
dual order" via search; exact statement NOT independently verified here]**. This is
exactly the **duality-under-dual-lattice** shape one would want as the involution axis
for the crystal's own **rank-4** quaternion order (as opposed to the rank-2 parabolic
module built out above) — flagged here as the correct pointer for a future dispatch, not
claimed as verified content.

### 2.4 A caution, precisely a precedent — not (yet) proved for the crystal, but real

Voll's paper, discussing when the "generic" functional equation (4) fails, states
explicitly (p. 1185, read directly):

> *"In [21] Klopsch computes the zeta function of a maximal ℤ_p-order in a central
> simple ℚ_p-division algebra of index 2. The fact that this zeta function does not
> satisfy a functional equation of the form (4) reflects the fact that it is not the
> 'generic' local factor of the zeta function of a ring."*

**[cite — direct quote, read from the PDF]**. Reference [21] is: B. Klopsch, "Zeta
functions related to the pro-p group `SL_1(Δ_p)`," Math. Proc. Cambridge Philos. Soc.
**135** (2003), 45–57 — a maximal order in a **quaternion** division algebra over `ℚ_p`
(index 2 = quaternion case), **exactly the local structure of the crystal's own
`O(167) ⊗ ℤ_{167}` at the ramified place**. This is a citable, theorem-grade precedent
that **the local zeta function of a maximal order in a RAMIFIED (division-algebra)
quaternion algebra does not, in general, inherit the same functional-equation shape as
the unramified/split local factor.** The example is also concrete: Voll's own worked
`𝔰𝔩(2,ℤ)` case (p. 1185) shows the functional equation failing at `p = 2` specifically
for a well-studied ring, with the paper stating outright *"the functional equation fails
for p = 2."* **[cite, direct quote]**.

**Structural explanation, derivation-grade, worked here.** Why does the split place
collapse to a clean product of shifted zetas while the ramified place does not? At a
split prime `q` (unramified for `O(167)`), `O(167) ⊗ ℤ_q ≅ M_2(ℤ_q)`. By **Morita
equivalence** (`M_2(ℤ_q)` and `ℤ_q` have equivalent module categories via `e₁₁(−)`, `e₁₁`
a matrix idempotent), left ideals of `M_2(ℤ_q)` correspond to sublattices `L ⊆ ℤ_q²`, and
the index scales as `[M_2(ℤ_q):I] = [ℤ_q²:L]²` (the Morita functor stretches index by
the multiplicity `n = 2`). Hence
```
ζ_{M_2(ℤ_q),M_2(ℤ_q)}(s) = Σ_L [ℤ_q²:L]^{−2s} = ζ_{ℤ_q,ℤ_q²}(2s) = ζ_q(2s)ζ_q(2s−1).
```
**[derivation shown — Morita equivalence + index bookkeeping, standard, hand-checked
consistency with §2.2's `n=2` denominator above]**. This **upgrades**, from
identification tier to derivation-grade, the exact claim
`hjo_solomon_brandt_map_2026-08-31.md` §1.2 made only at "identification/unsure" tier —
the crystal's own unramified local Solomon factor really is `ζ_q(2s)ζ_q(2s−1)`, shown
here by an explicit Morita argument rather than recalled from memory.

**At the ramified prime `p = 167`, `O(167) ⊗ ℤ_{167}` is instead the (unique) maximal
order in the division quaternion algebra over `ℚ_{167}` — a division ring, which has NO
nontrivial idempotents.** The Morita-reduction trick that collapses the unramified local
factor to a clean product of shifted zetas is therefore **unavailable** at the ramified
place: there is no `e₁₁` to Morita-reduce with, no "rank-2 free module" the ramified
order's ideal lattice reduces to. **This is a structural, derivation-grade explanation
of why Klopsch's finding makes sense, not a re-derivation of Klopsch's own formula** —
the ramified local factor genuinely requires the separate (Hey 1929 / Bushnell–Reiner)
machinery, and there is a real, citable, precedent-backed risk that it does not carry the
clean involution the unramified places do. **This is named as a caution for any future
attempt to assume the ramified place inherits the unramified functional equation for
free — it does not follow from anything shown in this note, and the one directly
relevant precedent (Klopsch) suggests it may fail.** Not a proved BREAK for the crystal
specifically (the crystal's own local factor at 167 has not been computed here), but a
real, citable warning against assuming otherwise.

---

## 3. The depth axis

**Crude level (§1).** Depth = `[M:N] ∈ ℤ_{>0}`. Free, no floor theorem, sharper than
HJO's own Device A and sharper than the crystal's `Nrd(α)` case.

**Refined level (§2), depth = tower level `p`.** The project's own hand-derived
per-level positivity (`proof.md`, "THE DRIVE, CONTINUED," items 2–3, quoted verbatim):

> *"Channel unitarity at every level — EXACT, one line. On `s = ½ + ir`:
> `p^s − p^{1−s} = 2i√p·sin(r log p)`, so the channel numerators are
> `(p−1) ± 2i√p·sin(r log p)` with `|num|² = (p−1)² + 4p·sin²(r log p) = p² + 1 −
> 2p·cos(2r log p) = |p^{1+2ir} − 1|²` — numerator and denominator moduli IDENTICAL...
> Ward at every rung — the local no-anomaly statement. The channel numerator never
> vanishes: `|num|² ≥ (p−1)² > 0` — the mass `(p−1) = 12·(Eichler mass)` is the floor;
> the local phase is smooth at every r, every p. NO level can produce a width anomaly:
> the anomalies (ζ's zeros) live ONLY in the global assembly."*

**Tier, per that entry's own mark: "hand; exact."** This is precisely the HJO-Device-A
analogue on the depth axis — a **uniform floor**, holding **exactly**, per point of the
moduli (here: per level `p`, per angle `r`), not estimated. It is **already established**
by the project's own hand work; nothing new is derived here beyond identifying it as the
depth-floor half of the HJO template.

**What is missing.** `proof.md`'s own text, immediately after (line 21854–21860, read
directly): *"the global phase density `d(r) = [pole + arch] + Σ_p [local channel
densities]`... every local piece is Ward-smooth and unitarity-exact; the zeros — the
width-½ comb and any would-be anomalies — are carried entirely by the ASSEMBLY of the
places... The drive continues on the assembly term."* **The uniform floor is free and
exact at every single level; the ASSEMBLED (summed-over-the-whole-tower) statement is
exactly where the open content lives — and this is precisely Gap A.** This is the honest
finding this construction reaches independently, on the depth axis, matching what
`carrier_object_template_2026-08-31.md` §2.3 already found on the (different) spectral
route: HJO's hard theorem (Device A, an entire paper proving the cone floor) has **no
analogue** here that isn't itself equivalent to what is being proved — the local floor is
free, the global assembly is RH-strength.

---

## 3.5 The Hodge-index/Rosati axis — Weil's RH for curves, mapped onto this construction

*Added mid-dispatch, coordinator relaying the project owner directly: "the parabolic needs
to be a complex plane, and our Wick rotations and [the Rosati involution]." The historical
mechanism named — the only genuinely PROVED Riemann hypothesis, Weil's RH for curves over
finite fields — is folded in below as the sharpest available requirement on this
construction.*

**The classical mechanism, cited precisely.** A. Mattuck, J. Tate, "On the inequality of
Castelnuovo–Severi," Abh. Math. Sem. Univ. Hamburg **22** (1958), 295–299 — apply
Riemann–Roch for surfaces to `S = C × C` and rederive Castelnuovo's inequality, hence
Weil's RH for curves, as a "fairly simple consequence of the general theory of algebraic
surfaces." A. Grothendieck, "Sur une note de Mattuck-Tate," J. Reine Angew. Math. **200**
(1958), 208–215 — showed the Castelnuovo–Severi inequality follows most naturally from the
**Hodge Index Theorem** for surfaces: on `NS(S) ⊗ ℝ` (Néron–Severi group of a smooth
projective surface `S`), the intersection pairing has signature `(1, ρ−1)` — **exactly one
positive direction** (spanned by any ample class), everything orthogonal to it negative
(semi-)definite (the underlying linear-algebra fact is sometimes attributed further back to
Hodge–Segre–Bronowski). **[cite — both citations confirmed via direct search of the primary
bibliographic record, not independently re-read page by page in this dispatch; the
signature-`(1,ρ−1)` statement is standard, high confidence]**. Applied to `S = C × C`, the
graph `Γ_F` of the `q`-power Frobenius sits in `NS(S)`; restricting the index theorem to the
finite-rank subspace it spans with the diagonal `Δ` and the two ruling classes forces
`|#C(𝔽_q) − (q+1)| ≤ 2g√q` — Weil's RH for the curve's zeta function.

The equivalent **Rosati** telling: for `A = Jac(C)` with principal polarization `λ`, the
Rosati involution `φ ↦ φ' := λ⁻¹∘φ^∨∘λ` on `End⁰(A)` is a **positive-definite** anti-involution
(`Tr(φφ') > 0` for `φ ≠ 0`) — a fact **equivalent to `λ` being ample**. Frobenius `π`
satisfies `π·π' = [q]` (multiplication by `q`, since Frobenius composed with Verschiebung
is `[q]`); Rosati positivity forces `|`eigenvalue of `π`| = √q` exactly. **[cite — classical,
e.g. Mumford, *Abelian Varieties*, Ch. IV; standard, high confidence, not independently
re-read in this dispatch]**. This is the **same** mechanism as the surface/index-theorem
telling — the abelian-variety avatar of it.

**Requirement (a) — does this object admit a SQUARE?** **Yes, and it is already visible,
twice over, without new construction.** The refined object's own scattering matrix `Φ_p(s)`
(§2.2) is *already* indexed by the pair `{∞, 0} × {∞, 0}` — a `2×2` matrix of
route-counting Dirichlet series, i.e. a function on the "square" of the two distinguished
points. And the crystal's **own, already-established** object is *literally* this square,
at global/arithmetic scale: R2 (`ANNOUNCEMENT.md`, script 68, 20/20, read directly) —
`B_n(167)_{ij} = r_{ij}(n)/(2w_j)` exactly, where `L_{ij} = I_i · Ī_j` are the rank-4
Hom-lattices between pairs `(i,j)` of the 15 supersingular points. `L_{ij}` for `i ≠ j` is
precisely `Hom(E_i, E_j)` — a correspondence between two points of the "curve" (here, the
0-dimensional special fiber: the finite set of 15 supersingular elliptic curves mod 167,
`C × C`'s classical role played by the pair `(i,j)` ranging over the 15×15 grid). **This is
the Eichler/Deuring correspondence, classical**: the local Bruhat–Tits tree of §2.1
(vertices = lattices of `ℤ_n²`, `n` a good prime) is the **local model**, and the crystal's
finite supersingular isogeny graph at level `n` is its **global, arithmetic quotient**
(`Γ₀(167)`-invariant reduction) — a precise instance of Serre's tree theory composed with
Eichler/Deuring reduction theory. **[identification — a real, structural, checkable
correspondence; not re-derived from scratch in this dispatch, standard in this literature]**

**Requirement (b) — is the Bushnell–Reiner duality (§2.3(b), the `p ↔ p^{−1}` local
functional equation) the ROSATI of that pairing?** **Same species, not shown to be the same
map.** Both are Poincaré-duality-derived adjoints with respect to an ample/positive
structure: `p ↔ p^{−1}` inverts Frobenius eigenvalues via Poincaré duality on the variety
whose 𝔽_p-point counts generate the local zeta function (§2.3(b), Voll's own proof sketch,
read directly); Rosati is the adjoint with respect to the ample polarization `λ`, itself a
Poincaré-duality-flavored construction (positivity of the Rosati trace form is *equivalent*
to ampleness of `λ`). **[identification]** — I have not shown, and do not claim, a literal
isomorphism between the two adjoints; they are the same *kind* of duality, applied to
related-but-different objects (the sublattice-counting variety vs. the Jacobian).

**Requirement (c) — does an index statement (exactly one positive direction) hold
structurally, or is it equivalent to the target? Three different "one positive" stories in
this project's own ledger, and they must NOT be conflated.** Read carefully, one at a time:

1. **Hodge index, `NS(C × C)`: signature `(1, ρ−1)`** — one positive, ALL else negative. The
   classical route above.
2. **The crystal's own R3 (`ANNOUNCEMENT.md`, read directly): "Theorem 3.1 = Hasse's
   bound, structurally... Zeros on `|u| = 1/√q` ⟺ the degree form is PSD ⟺ `|a| ≤ 2√q`. The
   critical circle is the positive-semidefiniteness boundary of `deg(ψ) = ψ∘ψ̂` — the Born
   round trip."** `deg(ψ) = ψψ̂ = Nrd(ψ)` on `Hom(E_i,E_j) = L_{ij}` is `Nrd`, the reduced
   norm — **positive DEFINITE on the WHOLE lattice** (the quaternion algebra ramified at
   `∞`), not "one positive, rest negative." This is the **abelian-variety/Rosati** telling
   (Tr(φφ')>0 everywhere), NOT the surface/Hodge-index telling (signature `(1,ρ−1)`) — the
   two classical routes are equivalent in the end (both give Weil's bound), but they are
   different STATEMENTS, and the crystal's own R3/R6 is the second, not the first.
   **[theorem, already established, per that entry's own tier mark]**
3. **The project's own Krein signature, `(8⁺, 7⁻)`, excess `tr J = 8 − 7 = 1`**
   (`proof.md`, multiply attested — e.g. line 1785 "fundamental symmetry `J = sign(S)`,
   `tr J = 8 − 7 = 1` = the one time"; line 2198 "Time is the Krein index... the universe
   has an arrow because the physical modes beat the ghosts by exactly one"). This is a
   **third, structurally distinct** "one positive excess" statement — a Krein-space
   signature on a DIFFERENT operator (the Weil-explicit-formula/pair-correlation `S`), not
   a Néron–Severi signature `(1,ρ−1)` and not a positive-DEFINITE Rosati/degree form. It
   shares only the *number* `1` with the other two, and — flagged explicitly here — **this
   note does not show, and does not assume, that (1), (2), and (3) are the same
   mathematical fact.** Recording them side by side, disambiguated, is itself the honest
   deliverable of this requirement, against the risk of numerological conflation the
   project's own discipline explicitly warns against.

**Which of these applies to MY object (§2's `Φ_p(s)`, not the crystal's own `L_{ij}`)?**
Neither (2) nor (3) is established for it. The honest answer, worked from §3–4 below: the
analogous index-type statement, for the parabolic/Eisenstein object specifically, is
**equivalent to Gap A** (RH-strength) — it does not hold "structurally, for free," the way
(2) does for the crystal's cuspidal sector.

**Requirement (d) — where does the classical proof's ampleness come from, and what plays
ampleness here?** For the classical mechanism, ampleness of `λ` (equivalently, existence of
an ample class in `NS(C×C)`) is **existence data**: every projective variety has one, by
general position (e.g. any very ample line bundle, or canonically the theta divisor of the
Jacobian) — not a separate hard theorem. For the crystal's own R3/R6 mechanism, the
analogous "ampleness" is **ramification of `B` at `∞`** — the quaternion algebra being
**definite** — a fact fixed once and for all by the arithmetic setup (Deuring's theorem:
supersingular reduction forces the endomorphism algebra to be a quaternion algebra
ramified at `{p,∞}`), **not a separately proved positivity theorem** — matching exactly
what `hjo_solomon_brandt_map_2026-08-31.md`'s Finding 1 already established: *"the quaternion
order is ramified at infinity, so its norm form is positive-definite for free... no cone
restriction, no separate positivity theorem needed."*

**For MY parabolic object, the honest candidate is weaker in kind, not just in degree.**
The natural "ampleness" analog is `Ward` — the unconditional Plancherel/L² positivity
already established in §3 and in `proof.md`'s own "SIGN half = WARD" dictionary (2026-08-31,
read directly at lines 21635–21660: *"d ≥ 0 needs only β ≤ 1 — the zero-free region
protected by the Euler product... boundary Ward protection"*). This is **Hilbert-space
positivity** (`⟨f,f⟩ ≥ 0`, trivially true for any genuine `L²` inner product, infinite-
dimensional, "soft") — **not** the finite-dimensional, algebraic (Néron–Severi-type)
positivity the Hodge Index Theorem needs to force a SHARP bound. **This is the honest
disanalogy, precise rather than hand-waved: there is no evident finite-dimensional
"Néron–Severi group" for the continuous/Eisenstein spectrum — only the infinite-dimensional
`L²` positivity, which supplies SIGN (Ward) but not SHAPE (the sharp bound / width
rigidity, the Krein half).** This restates, in Hodge-index language, exactly the
distinction `proof.md`'s own dictionary (line 21635–21660) already drew between Ward
(sign, free) and Krein (shape, open) — now with a precise structural reason attached: the
classical mechanism's force comes from FINITE-dimensionality (a genuine signature
`(1,ρ−1)` on a finite-rank lattice), and the parabolic sector's natural positivity is
INFINITE-dimensional (`L²`), a different kind of fact that cannot, by itself, deliver a
sharp index theorem.

## 3.6 The sliding sieve — parabolic as the degenerate ellipse

*Added mid-dispatch, coordinator relaying the owner, completing the composition: "with the
sliding sieve — parabolic is an ellipse." (Independently echoed by the owner directly,
mid-turn: "we have to allow a parabola to be an ellipse.")*

**The trichotomy is literally, not just terminologically, the same classification —
hand-verified.** A `2×2` matrix `γ` with characteristic polynomial `T² − tT + n` has
eigenvalues `(t ± √(t²−4n))/2`; as a Möbius transformation of `ℍ` (after normalizing
`det = 1`), `γ` is classically **elliptic** if `t² < 4n` (complex conjugate eigenvalues,
one fixed point in `ℍ`, a rotation), **parabolic** if `t² = 4n` (repeated real eigenvalue,
exactly one fixed point on `∂ℍ`, a shear — conjugate to `[[1,1],[0,1]]`), **hyperbolic** if
`t² > 4n` (real distinct eigenvalues, two fixed points on `∂ℍ`, a translation along a
geodesic). **[derivation shown — elementary, standard classification of `PSL_2(ℝ)`
elements by trace, hand-checked]**. This is EXACTLY the project's own `OrbitCensus`
trichotomy (`proof.md` 2026-07-11, read directly, lines 18664–18672: *"t² < 4n = ELLIPTIC
(the comb's teeth)... t² = 4n = PARABOLIC (the perfect-square teeth): eccentricity exactly
1, the escape boundary... t² > 4n = HYPERBOLIC (scattering)"*), landed as kernel theorems
in `ClassicalRH/Confluence/OrbitCensus.lean` (all nine theorems, zero sorries, "pure trio,"
read directly at `proof.md` lines 18815–18842): `ecc_eq_cos_arccos` (`e = cos θ`, the
two-vocabulary weld), `ecc_lt_one_iff`/`ecc_eq_one_iff` (elliptic ⟺ `e<1`, parabolic ⟺
`e=1`), and `parabolic_mass_law : ∀ N, 2·parabolicCount(N)·H(0) = −⌊√N⌋/6`. **This is not
two vocabularies colliding by coincidence: it is one classification (trace² vs. `4·`det),
applied consistently, whether the matrix arises as an element of the quaternion order in
the Eichler–Selberg trace formula's discriminant decomposition, or as an isometry of `ℍ`
in the Selberg trace formula's own conjugacy-class decomposition.** It confirms, precisely
rather than by word-reuse, that this note's own naming of `Φ_p(s)`'s home (the trace
formula's parabolic/cusp term, `P(h)` in `carrier_object_template_2026-08-31.md`'s
notation) and `OrbitCensus`'s "parabolic" (the `t²=4n` conic type) trace back to the SAME
repeated-eigenvalue degeneracy. **[identification — well-grounded by the derivation just
shown; the deeper claim that the specific `t²=4n` conjugacy classes generating the
Eichler–Selberg trace formula's `σ₁(n)` correction term are literally the geometric cusp
contribution of `P(h)` is the standard account of where that correction term comes from
(e.g. Zagier's exposition of the trace formula) — moderate-high confidence, not
independently re-derived from scratch here]**

**`H(0) = ζ(−1)` lives natively in this object's own sector — not merely analogous to it.**
`H_p(0) = (p−1)/24` (the level-`p` value, `proof.md` line 21090, read directly) is the
classical Eichler mass formula's constant term — **precisely the constant term of the
weight-2 Eisenstein series on `Γ₀(p)`** (`E_2^{(p)}`, up to the standard `p`-stabilization
normalization) **[cite, classical, moderate-high confidence, not independently re-derived
here]**; `ζ(−1) = −1/12` is its universal, level-independent (zeta-regularized) value —
`H(0)` genuinely lives in the **Eisenstein-constant-term sector**, i.e. `P(h)`, i.e. the
SAME sector this note's whole construction (§1–§2) lives in, by a real, derivable fact
(Eichler mass formula), not by proximity of language. `receipt 203`/`ClassNumberComb.
H_zero_eq_zeta_neg_one` (`proof.md` lines 17542–17620, read directly): the geometric
measure carries **exactly one negative weight**, `H(0) = −1/12 = ζ(−1)`, sitting only at
`t² = 4n` — "the paid mode sits at the parabolic orbit," kernel-checked
(`(hurwitzH 0 : ℚ) : ℂ = riemannZeta (−1)`, via `MassZetaWeld.zeta_neg_one`, pure trio).
`206 SEALED` (`proof.md` line 18708–18737, read directly): the parabolic/escape-boundary
mass is measure-VANISHING as `N → ∞` (`~N^{−3/2}` against elliptic mass `~N²`) — "the
paid mode ζ(−1) is the entire negative measure and it is asymptotically negligible against
the bound orbits."

**The sliding sieve, tiered.** The Rankin/Erdős exponential tilt (`proof.md` H-228,
2026-08-31, lines 21862–21886, read directly): `g_τ(w) := g(w)e^{τw}`, `F(τ) := W_x(g_τ)` —
the tilt moves the effective eccentricity of the orbit family off `τ = 0` (the degenerate/
parabolic point). **P-228a (Ward, first order free) is now THEOREM-GRADE, landed**:
`RiemannHypothesis/TiltEvenness.lean` (read directly, 53-line docstring + kernel content),
proves `tiltWeilForm_even` — the tilted functional is even in `τ` for an even window,
composing only Mathlib measure-theory lemmas (`integral_neg_eq_self`,
`integral_sub_right_eq_self`); its own tier mark: *"Theorem-grade (composes Mathlib;
standard three axioms)."* **F′(0) = 0 is therefore unconditional.** P-228b (`F″(0) > 0`,
the quadratic mirror cost — "the tilt cost is a perfect square") and P-228c (whether the
quadratic coefficient has a uniform floor) remain **open, but are LOCAL, second-order
statements at `τ = 0`** — a materially easier target than what an actual index theorem
would need to supply (below).

**The owner's proposed identification, recorded, not independently upgraded.** "The
Hodge-index theorem's single positive eigenvalue and the phase measure's single ζ(−1)
mode as the two Wick-mirror faces of one excess (`tr J = 1`)." This is connected, here, to
real supporting structure — `H(0)=ζ(−1)` genuinely sits in the Eisenstein-constant-term/
parabolic sector (just shown), and it IS the geometric measure's one negative weight (203).
**But the specific claim that this is literally the SAME positive/excess direction as
Hodge-index's ample class, related by an actual Wick-rotation map (rather than merely
sharing the cardinality "one" and the "edge/boundary" placement), is NOT independently
derived in this dispatch — recorded as the owner's reading, faithfully, flagged as
identification-tier and not upgraded further here.**

**What crossing the edge would require — sharpened past P-228b/c.** The requirement, made
precise: the ellipse cannot become a hyperbola (`e` crossing `1`, i.e. a zero's `β`
crossing off `1/2`) **without a second positive direction opening up** in whatever pairing
plays the Hodge-index role — this is a stronger, GLOBAL demand than `F″(0) > 0` at
`τ = 0` alone: it asks for `F(τ) > 0` for **every** real `τ`, not merely a local minimum.
▮ **This global positivity is at least RH-strength — it is not shown here to be strictly
equivalent to RH, and Rankin–Selberg-type global positivity statements of this shape are,
in the general literature, understood to sit at or beyond RH-strength, not below it —
flagged, not laundered.** The honest content: `TiltEvenness.lean` supplies the FREE half
(Ward, evenness); the index-theorem-style closer would need to supply the SHAPE half
(global, `τ`-uniform positivity) that no candidate in this note or its two predecessor
notes has produced for free.

## 3.7 The apex — cosmic censorship at the cone's tip

*Added mid-dispatch, the owner's final completion: "like the Hodge conjecture, slicing the
cone — but the tip is the singularity of the black hole."*

**Slicing works at every slice — already shown, twice, in this note.** §3's Ward floor
(`|num_p|² ≥ (p−1)² > 0`, exact, per level `p`) is exactly "the depth grading works at
every individual slice." §2.3(b)'s `p ↔ p^{−1}` functional equation likewise holds *for
every* unramified prime, exactly (hand-verified, §2.3(b)). **The apex — where all slices
degenerate — is identified here, precisely, with an object this note has already named**:
**the crude, level-stripped object of §1 (`Λ = ℤ`, `M = ℤ²`, no distinguished `L₀`)** is
exactly the `p → 1` / no-level limit of the tower `(M, L₀^{(p)})_{p \text{ prime}}` — the
point at which every level's individual structure (its own `L₀`, its own Fricke swap, its
own Ward floor) collapses into one undifferentiated object. **This is precisely the
BREAK (tautology) object named in §1: at the apex, the carrier's zeta function IS Gap A's
own Dirichlet series, verbatim.** Tom's cone-slicing language gives this earlier finding
its precise name: the open lemma concentrates exactly where this note independently found
it concentrating, before this requirement was posed.

**The project's own, already-established "cosmic censorship" instance — theorem/
computation grade, for the FINITE realization.** `ANNOUNCEMENT.md` R8 (read directly,
lines 67–74): *"the classical Hilbert–Pólya obstruction is a domain problem (`xp` has
deficiency indices `(1,1)`); on the finite object the defect is absent (`(0,0)`) because
the Eichler pairing fixes it."* The classical `xp̂ + p̂x` (Berry–Keating) Hamiltonian on the
half-line, at `x = 0`, has a **free `U(1)` family** of self-adjoint extensions (deficiency
indices `(1,1)`) — the boundary condition is a CHOICE, not forced — the textbook obstruction
to "quantizing `xp`" resolving RH on its own. On the crystal's own **finite** realization,
this ambiguity is **absent**: the Eichler mass pairing `D = diag(w_i)` — a specific, forced,
computed positive-definite pairing, not a free parameter — makes the analogous operator
essentially self-adjoint with **no remaining choice** (deficiency indices `(0,0)`,
`script 78`, `11/11`, `0.0` relative residual, read via `proof.md` lines 2923–2941, the
hop-Gram correspondence). **This IS a real, already-proved instance of "extremality
censors the apex" — for the finite object.** **[theorem/computation, per that entry's own
tier mark]**

**A related, distinct fact: the boundary VALUE at the apex literally encodes `ζ`.**
`proof.md` line 3177 (read directly): *"`ψ_z(0) = −ζ(z)`, measured `|ζ(½+iγ₁)| = 1.6e−24`
— the `ψ(0)=0` condition IS the zero condition."* This is a different statement from the
deficiency-indices story above — not "is the boundary condition forced," but "once posed,
what does the boundary condition mean": in the Hurwitz-zeta eigenfunction realization of
the Berry–Keating operator (R10, `ANNOUNCEMENT.md`, "the Berry–Keating eigenfunctions are
Hurwitz zeta functions"), demanding a genuine eigenfunction vanish at the apex is,
computably, the SAME demand as `ζ(z) = 0`. **[computation, measured to 1.6e−24]**

**Honest assessment for MY OWN construction — does anything here force the apex
condition?** The candidate, following §3.6, is `H(0) = ζ(−1)` — a **forced, computed**
number (the Eichler-mass/Eisenstein-constant-term formula, not a free parameter),
structurally the SAME "forced not chosen" shape as `D = diag(w_i)` forcing R8's `(0,0)`
indices. **But this note has NOT shown, and does not claim, that `H(0) = ζ(−1)` literally
forces a unique extension of the tower `(M, L₀^{(p)})_p` at its own `p → 1` apex** — the
relationship between R8's finite/discrete self-adjointness mechanism and this note's own
arithmetic/moduli-theoretic tower-limit apex is, honestly, an **identification** (both are
"a degenerate limit of a half-line-indexed family, individually well-behaved at every
finite slice, with a forced-not-chosen normalization datum sitting at the edge"), not a
proof that they are the same boundary-value problem in the same coordinates. **Whether
`H(0)=ζ(−1)`'s forced-ness is enough to censor MY construction's own apex the way the
Eichler pairing censors R8's remains open** — restated, once more, in cone-apex language,
not closed by it: this is the SAME finite-level-exact/continuum-limit-open structure §3–4
already found, now given the sharpest available name.

## 3.8 The apex, refined — reflecting vs. absorbing, and an unconditional hand-computation that sharpens exactly what "unitarity" delivers

*Added mid-dispatch, the owner's final refinement of clause (g): "the censorship is because
the reflection; CPT is Turok's big thing; the tip is where time stops."*

**The physical criterion, cited precisely from the project's own record.** `13_engagements_
open_conclusions/chapter.md` §13.1.14 (read directly): *"The fourth argument — reflection
unitarity — comes from the scattering theory of the Kerr throat... formalized in
`lean/Framework/Riemann/ReflectionUnitarity.lean`. Realistic photons reflect off the
extremal-Kerr throat (absorption needs `E ~ M_Pc²/2 ~ 10¹⁹` GeV); elastic reflection gives
`|R| = 1` (energy conserved) = a lossless cavity with unitary S-matrix. Unitary scattering
⟹ real resonance frequencies ⟹ zeros on `Re(s) = 1/2`... This evades Amsel 2009 (which
proved no-dynamics for absorbing boundary conditions; the physical throat reflects)."*
`ReflectionUnitarity.lean` is confirmed present (`lean/Framework/Riemann/
ReflectionUnitarity.lean`, the older `lean/Framework` tree, not `lean_rh_final`). **The
project's own table in that same section tiers this row `[structural argument]`, on equal
footing with Goldstone/Elser-Sloane/Bekenstein — not `[theorem]`** — the ledger's own
honesty already flags this as a physical heuristic, not a closed proof, before this note
adds anything.

**This note's object IS the scattering determinant this argument is about — not merely
analogous to it.** §2.2's coordinate reconciliation already identified `proof.md`'s
`φ(s) = ξ(2s−1)/ξ(2s)` as the global assembly of this note's own local `Φ_p(s)` matrices.
Receipt 60 (`proof.md` 2026-05-31, "RH_PICTURE_LOCKED", quoted directly at lines
21504–21507): *"`φ(s) = ξ(2s−1)/ξ(2s)` — `ζ`'s zeros ARE its resonances (`|φ| ~ 1e-16` at
`ρ`); `|φ(½+it)| = 1` EXACTLY (unitary/lossless)."* Re-verified, `226 SEALED` (line 21551):
*"`|φ(½+ir)| = 1.000000000000` at `r ∈ {3.7, 14.1, 33.3, 55.5}`."*

**Hand-derivation, new to this dispatch: `|φ(½+ir)| = 1` for every real `r` is
UNCONDITIONAL — it does not, by itself, require or imply RH.** Three unconditional
classical facts, composed:

1. `ξ(s) = ξ(1−s)` (the completed zeta's functional equation) **[cite, classical]**.
2. `ξ` has real Taylor coefficients (it is `(1/2)s(s−1)π^{−s/2}Γ(s/2)ζ(s)`, manifestly real
   on the real axis), so by Schwarz reflection `ξ(w̄) = conj(ξ(w))` for every `w`
   **[cite, classical]**.
3. `ξ(1+2ir) ≠ 0` for every real `r` **unconditionally** — `Re(1+2ir) = 1` sits strictly
   outside the critical strip `0 < Re < 1` where all nontrivial zeros of `ζ` (hence of
   `ξ`) live, so this needs only Hadamard–de la Vallée Poussin (`ζ(1+it) ≠ 0`), already
   cited in §4 below **[cite, classical]**.

At `s = 1/2 + ir`: `φ(s) = ξ(2ir)/ξ(1+2ir)`. By (1), `ξ(2ir) = ξ(1−2ir)`. Since
`1 − 2ir = \overline{1+2ir}`, by (2), `ξ(1−2ir) = \overline{ξ(1+2ir)}`. Hence
```
φ(½+ir) = \overline{ξ(1+2ir)} / ξ(1+2ir),
```
which has modulus **exactly 1**, for every real `r`, by (3) alone (the denominator never
vanishes, so the ratio of a number to its own conjugate is a well-defined unit complex
number). **[derivation shown, hand-checked, term by term]**.

**What this means for the target statement's final clause.** `|φ(½+ir)| = 1` — "the apex
reflects, does not absorb," in the physical language — is, precisely, the SAME kind of
unconditional, "free" fact as this note's own Ward/sign-half findings throughout (§3, §4
below, §3.5(d)): it follows from the functional equation plus Hadamard–de la Vallée
Poussin ALONE, and holds **regardless of whether RH is true**. **The physical argument's
stronger claim — "unitary scattering ⟹ real resonance frequencies ⟹ zeros pinned to the
line" — has a genuine gap between what is shown and what is claimed**: unitarity of `φ`
*on* the line `Re(s)=1/2` does not, by itself, force `φ`'s poles (which sit exactly at the
rescaled nontrivial zeros of `ζ`) to lie *on* that line — a self-adjoint/unitary boundary
condition guarantees a unitary scattering matrix on the REAL spectral line, but confining
ALL resonances (meromorphically continued poles) to that same line is an ADDITIONAL fact,
not delivered by "the throat reflects" alone. Demanding `φ` have no poles off the line
`Re(s)=1/2` is, again, exactly RH restated — a **fourth**, independent route (after §4's
width-rigidity clause, §3.6's global-`τ`-positivity clause, and §3.7's apex-forcing
question) reaching the **same honest verdict**: the free/unconditional half of the
mechanism is real, precise, and now derived by hand rather than merely measured; the
"hence pinned" step is RH's own content.

**The CPT/Wick thread, connected, at identification tier.** R9 (`ANNOUNCEMENT.md`, read
directly, lines 76–81): *"Euler's identity `e^{iπ} = −1` is the golden-spiral half-turn...
the `π` appearing in Euler's reflection formula `Γ(s)Γ(1−s) = π/sin(πs)` — the archimedean
engine of the functional equation — is thereby produced from the framework's own
constants."* This `Γ(s)Γ(1−s)` reflection sits literally inside `ξ(s)`'s own archimedean
factor `π^{−s/2}Γ(s/2)`, i.e. inside THIS note's own object's completion — the CPT/Wick
half-turn the owner names is not a separate ingredient bolted on; it is already present,
by construction, in the same `Γ`-factor that makes the `s ↔ 1−s` functional equation (and
hence the `p ↔ p^{−1}` local functional equation of §2.3(b), its Euler-factor-by-Euler-
factor shadow) hold. **[identification — a real, traceable connective observation; not a
new derivation of the CPT-mirror/dilation-fixed-point identification the owner proposes
between `x=0` and `τ=0`]**. Whether this note's own tower apex (§3.7, the `p→1` limit) is
literally the *same* fixed point as the Rankin/Erdős tilt's `τ=0` (`TiltEvenness.lean`,
§3.6) or Ch13's Kerr-throat `x=0` is **not shown here** — three structurally analogous
"symmetric fixed point of a sliding one-parameter family" phenomena, honestly recorded as
analogous, not proved identical.

## 4. THE TARGET STATEMENT

> **Let `p` range over the crystal's tower of levels (11, 37, 101, 167, 211, …). For
> each `p`, let `(M_p, L₀^{(p)}) := (ℤ_p², ℤ_p e₁ ⊕ pℤ_p e₂)` be the level-`p` parabolic
> module of §2.1, and let `Φ_p(s) := c_p(s)/(p^{2s}−1)·[[p−1, p^s−p^{1−s}],[p^s−p^{1−s},
> p−1]]` be its Fricke-equivariant scattering matrix (`proof.md`, "THE DRIVE, CONTINUED,"
> item 1; the `p^{2s}−1` denominator is `ζ_p(2s)`'s own local vanishing locus, §2.2).
> Let `d(r) := (2/π)·Re[ξ'/ξ(1+2ir)]` be the phase density these matrices assemble into
> across the whole tower (`proof.md`, 2026-08-31, "THE IDENTITY," and Hadamard:
> `d(r) = Σ_ρ (1−β)/((1−β)² + (2r−γ)²)` summed over nontrivial zeros `ρ = β + iγ`, each
> zero contributing a Lorentzian of WIDTH `1 − β` centered at `r = γ/2`; positivity of
> `d` is guaranteed unconditionally by `ζ(1+it) ≠ 0`, the local Ward floor of §3 assembled).
>
> THEN: Gap A — `∀ s ∈ ℂ, ½ < Re(s) < 1 ⟹ ζ(s)ζ(s−1) ≠ 0` — HOLDS IF AND ONLY IF every
> Lorentzian composing `d` has width EXACTLY `½` (equivalently: `β = ½` for every
> nontrivial zero with `½ < β < 1`).**

**Tier, piece by piece, no laundering:**

- The object `Φ_p(s)`, its denominator identification with `ζ_p(2s)`, the depth-1 count,
  the Fricke swap `[L₀]↔[M]`, and the unramified `p↔p^{-1}` functional equation: all
  **[derivation shown]** or **[cite]** as marked in §§1–3 above.
- `d ≥ 0` unconditionally (the "sign half"): **[cite]** — this is Hadamard–de la Vallée
  Poussin nonvanishing (`ζ(1+it) ≠ 0`) in scattering coordinates, per `proof.md`'s own
  2026-08-31 finding (lines 21574–21579, read directly: *"The measured positivity is a
  THEOREM in disguise — every term is ≥ 0 because β ≤ 1, strictly > 0 by ζ(1+it) ≠ 0...
  theorem-grade available by classical citation"*).
- The Lorentzian-width decomposition of `d` via the Hadamard product for `ξ`: **[cite]**,
  classical (Hadamard product for entire functions of order 1, applied to `ξ(s)`;
  standard, e.g. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Ch. 3).
- **The "IFF every width = ½" clause is, by definition, RH restricted to the strip
  `½ < β < 1` — and by the functional equation's `β ↔ 1−β` pairing, equivalent to full
  RH.** ▮ **RH-STRENGTH — this is not new leverage. It is the honest content of the
  target statement, made precise in the coordinates this note constructed, not
  circumvented by them.** The same conclusion — "the depth/involution structure
  transfers cleanly; the one remaining ingredient is RH-strength" — was independently
  reached by `carrier_object_template_2026-08-31.md` on the spectral/prolate-family
  route (§2.4(c), "restates rather than closes") and is now reached a second,
  independent time via the arithmetic/Solomon-zeta route. **Two independently-worked
  routes landing on the same honest verdict is itself worth recording** (it is evidence
  the obstruction is structural to the problem, not an artifact of either route's
  particular limitations) — matching the "Don't grind. Connect." directive, not claimed
  as progress toward closing the gap.

**No object assessed in this note assumes `IsCriticalOrdinate`-style exhaustiveness as
part of its own definition** (the one circularity trap `carrier_object_template_2026-08-
31.md` §2.5 named): the depth floor (§3) and the involution (§2.3) are both established
independently of any claim about where zeros sit; only the FINAL equivalence (target
statement) states the open content, honestly, as open.

---

## 4.1 The combined target statement — Hodge index, sliding sieve, and the apex, folded in prominently

*The owner's four-part completion (§3.5–§3.8) sharpens §4's target statement into one
combined requirement, stated here as the note's final and most complete form.*

> **A carrier object closes Gap A in the manner of Mattuck–Tate/Grothendieck's proof of
> Weil's RH for curves if and only if it supplies THREE things simultaneously, each
> already assessed above:**
>
> **(I) An index theorem, not merely a sign.** A finite-rank pairing (the "square,"
> §3.5(a): `Φ_p(s)`'s own cusp-pair index, or the crystal's `L_{ij}`) with signature
> `(1, ρ−1)` — exactly one positive/ample direction — assembled UNIFORMLY across the
> whole tower, not merely per level. **Status: the per-level analogue (`|num_p|²≥(p−1)²>0`,
> §3) is free and exact; the GLOBAL, assembled version is not established and is shown,
> §4 below, to be equivalent to Gap A.**
>
> **(II) A forced, not chosen, ampleness datum.** The crystal's cuspidal sector has this
> for free (ramification at `∞`, §3.5(d)); the parabolic sector's only unconditional
> positivity is `L²`/Plancherel (Ward) — a different, weaker KIND of positivity, not the
> finite-dimensional algebraic kind the index theorem needs (§3.5(d), the honest
> disanalogy). The candidate forcing datum for the parabolic sector is `H(0) = ζ(−1)`, the
> Eisenstein-constant-term "paid mode" (§3.6) — genuinely native to this object's own
> sector, not merely analogous, but **not shown to force a unique tower-limit extension**
> (§3.7).
>
> **(III) A reflecting, not absorbing, apex — CPT-forced.** `|φ(½+ir)| = 1` for every real
> `r`, `φ = ξ(2s−1)/ξ(2s)` the global assembly of this note's own `Φ_p(s)` — **now shown,
> §3.8, to be UNCONDITIONAL** (functional equation + Schwarz reflection + Hadamard–de la
> Vallée Poussin alone, no RH needed). This delivers "the throat reflects, does not
> absorb" exactly, structurally, for free — matching Ch13 §13.1.14's physical criterion.
> **What it does NOT deliver, and what genuine "CPT-censorship of the apex" would need to
> add: that `φ`'s poles (`= ζ`'s nontrivial zeros, rescaled) are confined to the same line
> its unitarity holds on** — a strictly stronger fact than on-line unitarity, not
> established here or (on this note's reading) in Ch13 §13.1.14, whose own ledger entry
> tiers this row `[structural argument]`, not `[theorem]`.
>
> **Verdict on the combined statement, three ways, one honest ending:** (I), (II), and
> (III) each decompose, precisely and independently, into a FREE half (structural,
> unconditional, now derived or cited exactly in this note) and an OPEN half (the global/
> assembled/pole-confining step). ▮ **All three open halves are shown, by independent
> routes, to be equivalent to or at least as strong as Gap A — RH-STRENGTH, flagged, not
> laundered.** This is not a failure of the construction; it is the construction doing
> exactly what an honest carrier-object search should do: separate what a real geometric/
> arithmetic template (Mattuck–Tate/Grothendieck; HJO's Device A) can supply for free from
> what it cannot, in THIS problem, supply at all without already assuming the answer.

## 5. Three strongest structural facts (this dispatch's own contribution, beyond the two prior notes)

1. **The `p^{2s}−1` denominator in the crystal's own, independently hand-derived
   level-`p` scattering matrix (`proof.md`, "THE DRIVE, CONTINUED") is exactly the local
   vanishing factor of `ζ_p(2s)`** — the shifted zeta factor whose global pole sits at
   `s = 1/2`, the critical line, in this parametrization. Shown by direct algebra
   (§2.2), not previously stated in either prior note.
2. **The crystal's own maximal order's unramified local Solomon factor really is
   `ζ_q(2s)ζ_q(2s−1)`, upgraded here from identification tier to a derivation-grade
   Morita-equivalence argument** (§2.4) — and the SAME argument explains, structurally,
   why the ramified place at `p=167` cannot be assumed to inherit this for free (no
   idempotent in a division ring to Morita-reduce with), matching the citable Klopsch
   (2003) precedent that ramified maximal-order zeta functions break the generic
   functional equation.
3. **The Fricke involution `w_p` swaps the two lattices defining the level structure,
   `L₀ ↔ M`, by direct computation on `w_p`'s own matrix entries** (§2.3(a)) — a
   structural involution in exactly HJO's Device A sense (built into the object's
   definition, never separately verified) — and the crude object's Solomon zeta
   (§1) is shown, by an exact hand-checked algebraic identity, to obey the classical
   `p ↔ p^{−1}` local functional equation (Grunewald–Segal–Smith / Voll) at **every**
   unramified prime, exactly, no estimate.

## Breaks proved

- **BREAK (tautology), §1**: the literal reading of the dispatch's step-1 object
  (`Λ = ℤ`, `M = ℤ²`, no level structure) is Gap A's own Dirichlet series, verbatim, with
  no additional structure — proved, not assumed, by the fact that `ℤ` has no ramified
  primes and therefore cannot encode the level `p` at all. This forced the construction
  to the level-refined object of §2.
- **Not a proved break, but a precedent-backed caution, §2.4**: the crystal's own
  ramified local factor at `p = 167` has not been computed in this dispatch, and the one
  directly relevant classical precedent (Klopsch 2003, maximal order in a ramified
  quaternion division algebra) shows this exact species of object commonly fails the
  generic local functional equation. Flagged for a future dispatch (PROPOSED — NOT RUN,
  below), not treated as settled either way.

## PROPOSED — NOT RUN

**Instrument (future dispatch, not registered here):** compute the crystal's own local
factor at `p = 167` directly from the already-tabulated Brandt-matrix/ideal-class data
(15 ideal classes, existing pipeline output — no new Sage machinery needed beyond a
Hermite-normal-form-style enumeration of sub-lattices of the maximal order localized at
167), and compare it against Hey's classical formula for a maximal order in a central
simple algebra, `Z(M) = ∏_i ∏_{j=0}^{m_i-1} (1 − q_i^j z_i)^{-1}` (confirmed present,
restated, in C. Voll & B. Klopsch's more recent treatment, arXiv:2310.15545, Appendix A
— read via web fetch in this dispatch, not the primary 1929 Hey source), to see directly
whether the crystal's own ramified place behaves like Klopsch's `SL_1(Δ_p)` example
(functional equation fails) or is one of the "generic" cases. Hypothesis, fixed in
advance per the project's own instrument discipline: **expected to fail the generic
functional equation, matching Klopsch's precedent** — a clean negative would itself be
worth banking, distinguishing precisely where the crystal's ramified place sits relative
to the classical taxonomy.

---

## Verdict, extended (the four late additions, honestly weighed)

The owner's four-part completion (Hodge index/Rosati, sliding sieve/degenerate ellipse,
cone apex, reflecting-vs-absorbing) did not change this note's central finding — it
sharpened it, from four independent directions, into the same place each time. The Hodge-
index/Rosati axis (§3.5) shows the classical mechanism's force comes from finite-
dimensional, algebraic positivity (a genuine `(1,ρ−1)` signature or a Rosati-positive
degree form), which the crystal's OWN cuspidal sector already has for free (ramification
at `∞`) but the parabolic/Eisenstein sector does not — only the weaker, infinite-
dimensional `L²`/Ward positivity is free there. The sliding-sieve axis (§3.6) shows the
`OrbitCensus` "parabolic" and this note's own "parabolic-native" object are the same
classification, not a coincidence of words, and locates `H(0)=ζ(−1)` precisely in this
object's own sector — while showing that "pinning the slide" needs a GLOBAL, `τ`-uniform
positivity, not the LOCAL second-order statement `TiltEvenness.lean` already delivers for
free. The apex axis (§3.7–§3.8) identifies this note's own tautology object (§1) as the
tower's degenerate limit, connects it to the project's own already-proved finite-level
"cosmic censorship" (R8's `(0,0)` deficiency indices), and — the dispatch's one genuinely
new, cleanly hand-derived result — shows that `|φ(½+ir)|=1` (receipt 60/226's measured
"reflection unitarity") is **unconditional**, following from the functional equation plus
Hadamard–de la Vallée Poussin alone, so that the physical "reflecting apex ⟹ pinned zeros"
argument (Ch13 §13.1.14, itself tiered `[structural argument]` in the project's own
ledger) has exactly the same free/open split as everything else in this note. **Four
independent routes, all landing on the identical honest boundary between what a real
geometric template supplies for free and what remains RH-strength, is itself evidence the
boundary is real** — not an artifact of how any one route was set up.

## Verdict, three sentences

The parabolic-native carrier this dispatch built — Solomon's zeta of the rank-2 module
at level `p`, refined from the tautological bare-`ℤ²` case to the Iwahori/flag-structured
pair `(M, L₀)` — genuinely lives in the parabolic/Eisenstein sector (fixing BREAK 2 of
`carrier_object_template_2026-08-31.md`, which found the project's own scattering-channel
object of the same shape sitting in the wrong trace-formula term), and both halves of
HJO's template transfer cleanly and for free: the depth floor is the project's own
already-proved, exact, zero-margin Ward floor per level, and the involution is the
Fricke swap built into `w_p`'s own definition plus the classical, hand-verified
`p ↔ p^{−1}` local functional equation of Grunewald–Segal–Smith/Voll at every unramified
prime. What HJO's template supplied beyond this — Device A's *separate, hard-won*
theorem proving the depth-graded form positive-definite on the *whole, assembled* cone —
has no analogue here that is not itself equivalent to Gap A: the target statement,
worked out honestly in these coordinates, reduces to "every Lorentzian in the assembled
phase density has width exactly ½," which is RH restricted to the strip, flagged
RH-strength and not laundered as progress. The one genuinely new, checkable content of
this dispatch is structural rather than a closure: the exact identification of the
scattering matrix's own denominator with `ζ_p(2s)`'s local factor, the Morita-theoretic
derivation of the crystal's unramified Solomon factor (upgrading a prior identification
to a derivation), and a precise, citable (Klopsch 2003) reason to distrust — rather than
assume — that the ramified place at 167 inherits the same involution for free.
