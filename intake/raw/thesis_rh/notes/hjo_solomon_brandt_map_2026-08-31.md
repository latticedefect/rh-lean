# Does the crystal have its own HJO-type identity? — mapping Huang–Lau–Ono–Paule (2608.15219) onto B₂(167)

*Reading-and-mapping dispatch. No computations run, no files touched besides this one.
Read in full before writing: the paper (all 21 pp, arXiv:2608.15219v1), `Refs/_inbox/
2608.15219_READ.md`, `16_riemann_hypothesis/publication/ANNOUNCEMENT.md` (§R1–R10, focus
R2/R4), and `proof.md` lines 20950–21400 (the level-trace-identity gate 224/224b/224c and
its three-channel corollary, entries dated 2026-08-30). Every claim below is tiered:
**[cite]** (a published/classical fact, cited as best as memory allows, flagged **unsure**
where I cannot verify against the primary source from inside this sandbox), **[computation]**
(a number this project has actually measured, with its receipt named),
**[identification]** (a defensible structural reading, not a proof), or **PROPOSED — NOT
RUN** (an instrument description only; running it requires ledger registration by the main
session, per standing rule).*

---

## 0. The rebuild-rule search (done first, terms shown, absence demonstrated)

Per CLAUDE.md: *"Before any build, derivation, or agent dispatch: (1) search the corpus
under MATHEMATICAL names ... (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened."* This dispatch does not build or
derive anything (reading-and-mapping only), but the search was run anyway because the
question — "does a Solomon-zeta / order-zeta formalism already sit in the vendored corpus"
— is exactly a rebuild-rule question.

**Corpora searched:** `16_riemann_hypothesis/lean_rh_final/SpherePacking/` (829 `.lean`
files, all subdirectories) and `16_riemann_hypothesis/lean_rh_final/.lake/packages/mathlib/`
(the vendored Mathlib under this toolchain).

**Terms searched (case-insensitive grep, whole corpus):** `solomon`, `zeta.*order` /
`order.*zeta`, `DedekindZeta` / `dedekindZetaFunction` / `IdealZetaFunction` /
`ArithmeticZeta`, `QuotScheme` / `Quot_scheme` / `quot.*scheme`, `qCatalan` / `q_Catalan` /
`Catalan`, `CohenLenstra` / `Cohen-Lenstra`, `Bushnell`, `Reiner`, `NumericalSemigroup` /
`numerical semigroup`, `FiniteIndex`, `QuaternionAlgebra`, `brandt`, `eichler`,
`DedekindEta` / `EtaQuotient`, `HilbertScheme`, `TorusKnot` / `torus knot`.

**Results, named:**
- `Solomon` — **zero hits** anywhere in the corpus. (Two false positives elsewhere in the
  repo, outside the corpus: a co-author surname "Solomon" in an unrelated GPU-autodiff
  citation in `Refs/_inbox/HMCet3.md`, and "Reed–Solomon" codes in `Refs/_inbox/
  2603.28846v2.md`. Neither is L. Solomon the number theorist.)
- `zeta.*order` / order-zeta / `IdealZetaFunction` / `ArithmeticZeta` — **zero hits**.
- `DedekindZeta` — **one real hit**:
  `Mathlib/NumberTheory/NumberField/DedekindZeta.lean` (Xavier Roblot, 2025). Read in full
  (60 lines shown here suffice: the file). It defines `NumberField.dedekindZeta` as the
  `L`-series of `n ↦ #{I : Ideal (𝓞 K) | absNorm I = n}` for a **commutative** number field
  `K`, and proves the Dirichlet class-number-formula residue at `s=1`. This is the
  **commutative, rank-1** case only — no order in a non-commutative (quaternion) algebra,
  no notion of an order acting on a higher-rank module. It is the *nearest* object in the
  corpus and is named here as the file whose absence-of-reduction is being claimed: nothing
  downstream of it touches quaternion orders.
- `QuotScheme`/`Catalan`/`Bushnell`/`Reiner`/`NumericalSemigroup`/`Brandt`/`Eichler`/
  `TorusKnot`/`HilbertScheme`/`CohenLenstra` — **zero hits** for the mathematical objects in
  question (the `Catalan` hits are all the ordinary 1-parameter Catalan numbers
  `Mathlib/Combinatorics/Enumerative/Catalan.lean`, `RingTheory/PowerSeries/Catalan.lean`,
  unrelated to the rank-`n` `q,t`-Catalan generalization). `QuaternionAlgebra` exists
  (`Mathlib/Algebra/Quaternion.lean`, `Algebra/QuaternionBasis.lean`,
  `Analysis/Quaternion.lean`) as the algebraic structure only — no arithmetic-order theory,
  no ideal class counting, no Brandt matrix, built on top of it anywhere in this Mathlib
  snapshot.

**Verdict of the search:** confirmed absence, not unsearched absence. **No file in the
corpus reduces or contains any part of Solomon's zeta-function-of-an-order formalism, the
HJO Quot-scheme machinery, or a Brandt-matrix / quaternion-order zeta theory.** This entire
question sits outside the vendored corpus; everything below is drawn from general
number-theory literacy (flagged **unsure** where precision matters) plus the project's own
already-computed results.

---

## 1. What is classically known about ζ_Λ(s) for an order in a quaternion algebra

**1.1 Solomon's own framework, and what HJO actually cite it for.**
HJO's ref [17] is L. Solomon, *Zeta functions and integral representation theory*, Adv.
Math. **26** (1977), 306–326. **[cite — moderate confidence, not independently re-verified
against the primary text; flagged unsure on exact statement wording]** My recollection of
this paper: for a lattice `M` that is a faithful module over an order `Λ` in a semisimple
`ℚ`-algebra `A`, Solomon defines
```
ζ_{Λ,M}(s) := Σ_{N ⊆ M, Λ-submodule, [M:N]<∞} [M:N]^{-s}
```
and shows it factors as a finite Euler product over the primes dividing `disc(Λ)` times a
product of local factors at good primes that are **rational functions in `p^{-s}`**
determined by the local structure of `Λ⊗ℤ_p` acting on `M⊗ℤ_p`. Two extreme special cases
recover classical objects exactly:
- `Λ = 𝓞_K` (ring of integers of a number field), `M = Λ` itself: `ζ_{Λ,Λ}(s)` is the
  **Dedekind zeta function** `ζ_K(s)` (ideal counting) — this is Mathlib's
  `dedekindZeta` above, the `n=1`, commutative case.
- `Λ = ℤ`, `M = ℤ^n` (`Λ` acting by scalars, so *every* subgroup is automatically a
  submodule): `ζ_{ℤ,ℤ^n}(s) = ζ(s)ζ(s−1)⋯ζ(s−n+1)` — the classical
  "sublattice-index" zeta function of `ℤ^n`. **[cite, believed correct — this identity is
  the standard opening example of the subgroup-growth literature (Grunewald–Segal–Smith,
  *Subgroup growth and zeta functions*, 1988, which generalizes Solomon's construction to
  arbitrary f.g. nilpotent groups and explicitly credits Solomon 1977 for the `n=2`
  quadratic-form-counting case) — flagged unsure on the precise attribution, confident on
  the formula itself]**

HJO's `Z_{a,b}(q)` is explicitly billed (their §1, second paragraph, and Theorem 1) as "the
rank-`n` invariant is a lattice zeta function in the sense of Solomon [17], counting
finite-index submodules of a rank-`n` torsion-free module" over the (non-normal, singular)
coordinate ring `Λ = ℂ[x,y]/(x^a−y^b)` of the torus-knot curve. So HJO sit **strictly
between** Solomon's two extreme classical cases: `Λ` is commutative (unlike a quaternion
order) but **singular** (unlike `𝓞_K`), and the interesting content is entirely in that
singularity.

**1.2 The genuinely non-commutative case — orders in quaternion (and central simple)
algebras — is much older than Solomon 1977, and Solomon's paper cites it as a motivating
example.** **[cite — flagged unsure: I recall this from general history-of-the-subject
literacy, not from re-reading Solomon 1977 or Hey's thesis, and could not locate either in
this sandbox to verify.]** K. Hey's 1929 Hamburg dissertation, *Analytische Zahlentheorie
in Systemen hyperkomplexer Zahlen*, defines and studies zeta functions of orders in
quaternion algebras (and more general central simple algebras) directly — essentially the
non-commutative analogue of Hecke's ideal-theoretic zeta function, predating Tate's thesis
and prefiguring the Godement–Jacquet zeta function of `GL_n`. This "Hey zeta function" is
the natural object one would call `ζ_O(s)` for `O` a maximal order in a definite quaternion
algebra `B` ramified at `{p, ∞}` — exactly the project's `O(167)`. Bushnell and Reiner wrote
a subsequent series making Solomon's general local-factor machinery precise and computing it
explicitly for orders in central simple algebras (I recall titles resembling *Zeta functions
of arithmetic orders and Solomon's conjectures*, Math. Z., 1980s), proving among other
things that the local factor at a **split** prime (`B⊗ℚ_p ≅ M_2(ℚ_p)`) is the ordinary
`GL_2` local factor — `(1−p^{1-2s})/((1−p^{-s})(1−p^{1-s}))`-type, i.e. it recombines into
**`ζ_p(s)ζ_p(s−1)`**, the local factor of the `n=2` case above — while the local factor at a
**ramified** prime (`B⊗ℚ_p` a division algebra) is a *different* rational function reflecting
the absence of proper zero-divisors. **This is a real, structurally exact statement I am
reasonably confident of on general grounds** (it follows from Bruhat–Tits building
combinatorics: `PGL_2(ℚ_p)` acts on a tree, the maximal-order case's ramified analogue acts
on the tree's fixed vertex only, collapsing the local zeta to a single term), but I have not
verified the exact rational function and flag the whole paragraph **unsure pending a real
literature check** — Tom should treat it as a pointer to chase, not a citable fact yet.

**1.3 How the project's own object already sits inside this picture — this part IS
computation-grade, already in the ledger.** The level-trace-identity gate (`proof.md`
2026-08-30, scripts `224`/`224b`/`224c`, receipt `_out/224c_gross_form_verify.json`, 407/407
cells exact on seven primes) proves, in this project's own notation:
```
Tr B_p(n) = Σ_{s²≤4n} H_p(4n−s²),   H_p(0)=(p−1)/24,   H_p(N)=H(N)·(1−χ_p(−N))/2  (N>0)
```
tiered there **"Computation-grade EXACT (407/407); Theorem-grade available by citation —
this IS Eichler's trace formula for Brandt matrices (Eichler; Gross, *Heights and the
special values of L-series*, §1)."** This is exactly a **partial Solomon-style zeta
statement at the level of traces**: `Σ_n Tr B_p(n)/n^s` decomposes into a class-number
(Hurwitz–Kronecker) piece, a Kronecker-symbol-twisted piece, and (per the corollary two
entries later) an Eisenstein/`σ₁` piece and a `λ`-piece that is `O(x/p)`. The `proof.md`
2026-08-30 entry at line 21225 independently names `ζ(s)ζ(s−1)` as **"Gap A's own object
(EichlerSelbergHypothesis)"** arising from `(Λ∗σ₁)(q) = log q`. **That `ζ(s)ζ(s−1)` is, per
§1.1–1.2 above, exactly the *unramified* local-factor product of a Solomon-type zeta
function of a rank-4 order/module** — i.e. the project has, independently and without using
Solomon's name, already isolated the unramified piece of what a Solomon zeta of `O(167)`
would look like, and named the ramified-at-167 remainder ("Gap A") as its own open object.
**[identification — a real structural match between two independently-derived objects, not
yet checked algebraically against each other]**

---

## 2. The exact structural parallel and the exact mismatches: `Z_{a,b}` vs a hypothetical `Z_crystal`

| | HJO `Z_{a,b}(q)` | Hypothetical `Z_crystal` (B₂(167)) |
|---|---|---|
| Ambient ring/order `Λ` | Commutative, **singular**: `ℂ[x,y]/(x^a−y^b)` (torus-knot cusp) | Non-commutative, **maximal** (unramified locally except at `{167,∞}`): the quaternion order `O` |
| Module counted | Finite-index submodules of a **rank-n** torsion-free `Λ`-module, `n→∞` limit taken | Rank-4 `ℤ`-lattices `L_{ij}=I_i·Ī_j` (Hom-lattices between the 15 ideal classes) — R2: `B_n(167)_{ij}=r_{ij}(n)/(2w_j)` exactly, `r_{ij}(n)`=shell counts |
| Grading of the `q`-series | `Q(**n**)`, a quadratic form on `ℤ^G` (`G`=semigroup gaps, `|G|=(a−1)(b−1)/2`), PD **only on the cone `C_ℝ`** — a hard theorem (their ref [8]) | `Nrd(α)`, the reduced-norm quadratic form on the rank-4 lattice `L_{ij}` itself — PD **everywhere**, automatically, because `B` is ramified at `∞` (definite) — no cone restriction, no separate positivity theorem needed |
| The "product side" | `P_{a,b}(q) = ∏(1−q^i)^{-r_{a,b}(i)}`, a product of **`(a−1)(b−1)/2` modular units of level `a+b`** — **weight 0** functions | The natural product-side candidate would be a weight-0 object; but the actual classically-modular object attached to `L_{ii}` is the **theta series `Θ_i(τ)=Σ_n B_{ii}(n)q^n`, a weight-2 form for `Γ_0(167)`** (Eichler correspondence) |
| Status of the "does the graded count equal something modular" question | **Open until now** for `a>2`; proved here for `(3,4),(3,5),(3,7),(3,8)` by hard combinatorics (`q`-Vandermonde/absorption for `b=4,5,7`; RISC `qMultiSum`+`HolonomicFunctions` Gröbner-basis machinery, computer-assisted, for `b=8`) | **Already closed, classically, since the 1950s**, by a completely different and much more elementary route: Eichler/Hecke theory of theta series of positive-definite quaternary quadratic forms is automatically modular of weight 2 (Siegel's theorem on theta series suffices; no combinatorial semigroup argument, no cone-positivity theorem, no Gröbner basis needed) |

**Where the PD-form-on-a-cone mechanism does and does not transfer.** HJO's hard content is
entirely the fact that `Q(**n**)` — an *a priori* indefinite-looking quadratic form on the
infinite lattice `ℤ^G` — becomes positive-definite once restricted to the cone `C_ℝ` cut out
by the semigroup's containment order `≼`. This mechanism is doing real work because the
**ambient module is singular** (the coordinate ring `ℂ[x,y]/(x^a−y^b)` is not a domain-free
Cohen–Macaulay ring of finite global dimension; its module category has genuinely
non-obvious positivity behavior, which is why it took the HJO papers plus this one plus a
computer-algebra system to nail down). **The crystal's analogous quadratic form (`Nrd` on
`L_{ij}`) needs no such theorem: `B` is a division algebra (ramified at `∞`), so `Nrd` is
positive-definite on the nose, on the whole lattice, no cone, no proof required beyond
"quaternion algebras ramified at the real place are definite."** This is the single largest
mismatch: **HJO's hard theorem is a substitute for a positivity that the crystal gets for
free from being ramified at infinity.** The mechanism genuinely does not need to transfer,
because the crystal never needed it in the first place — its "HJO-type identity" (PD
quadratic form ⟹ modular object) is not open; it is closed, and closed more cheaply, by
Eichler's classical theta-series argument rather than by anything resembling HJO's route.

**Second mismatch, weight.** HJO's product side is **weight 0** (modular units — functions
on the modular curve, no zeros/poles in `ℍ`). The crystal's natural modular object (`Θ_i`) is
**weight 2**. Weight-0 eta-quotient products of the HJO type are special and rare *precisely
because* weight-0 forces the product's divisor to vanish identically, which is why they are
called "units" — a genuinely restrictive condition. A weight-2 cuspidal object like `Θ_i`
essentially never has a clean eta-quotient/unit-style product expansion (weight-2 cusp forms
of prime level typically do not factor as products of eta functions at all, except in
isolated low-level or CM cases) — so **there is no reason to expect, and every reason not to
expect, an HJO-style explicit product formula for `Θ_i` itself.** If a crystal-side analogue
of HJO's *specific* achievement (an explicit product formula, not just modularity) is wanted,
it would have to live one level up — e.g. as a product formula for a ratio of two `Θ_i`'s
(weight 0), which is closer in spirit to R4's Fricke-involution duality than to HJO's
theorem. **[identification]**

---

## 3. Proposed instruments (PROPOSED — NOT RUN; require ledger registration by the main session before anything executes)

**Instrument A — the maximal order's own Solomon zeta, numerically.** Define
`ζ_O(s) := Σ_{Γ⊆O, [O:Γ]<∞} [O:Γ]^{-s}` for `O` = the maximal order of `B_2(167)` (a
concrete rank-4 `ℤ`-lattice with an explicit multiplication table already on hand from the
project's Brandt pipeline). A Sage run would enumerate finite-index sub-`ℤ`-modules of `O`
via Hermite Normal Form up to index `X` (standard: HNF matrices with fixed determinant `≤X`,
`4×4`, tractable), sum `[O:Γ]^{-s}` numerically for real `s` in the convergent range, and
compare against the predicted Euler product `ζ_O(s) = ζ(s)ζ(s−1)ζ(s−2)ζ(s−3) · L_{167}(s) ·
(\text{unit-group correction})`, where `L_{167}(s)` is the conjectural ramified local factor
from §1.2. **Hypothesis (falsifiable): the empirical ratio `ζ_O(s)/[ζ(s)ζ(s−1)ζ(s−2)ζ(s−3)]`
converges, as more terms are included, to a rational function of `167^{-s}` alone** (i.e. the
ramification is confined to one Euler factor, as classical local-zeta theory predicts). This
would either confirm the textbook local-factor mechanism concretely on the project's own
number, or (more interestingly) show a residual global correction the textbook mechanism
does not predict. **Cost/risk note:** `O` has `ℤ`-rank 16 as a lattice inside `M_2` after
scalar extension conventions vary — the exact rank-4-over-`ℤ` vs rank-16 bookkeeping needs to
be pinned down carefully before this is registered; flagged here, not resolved.

**Instrument B — per-ideal-class partial zeta vs the Hecke eigenform decomposition.** For
each of the 15 ideal classes `i`, define `ζ_i(s) := Σ_n B_{ii}(n)/n^s` (already
computable from existing Brandt-matrix data — no new Sage machinery needed, only a Mellin
sum over already-tabulated `B_n(167)` entries). Decompose `Θ_i` in the Hecke eigenbasis of
`S_2(Γ_0(167))⊕Eis` (partially done already via the 224 gate's channel decomposition) and
compare `ζ_i(s)` term-by-term against the sum of shifted `L`-function values
`Σ_f c_{i,f} L(f, s)` (Eichler/Jacquet–Langlands guarantees this decomposition exists; the
`c_{i,f}` are the eigenform's coefficients in the theta expansion, not yet measured
numerically). **Hypothesis: the "gap" analogue — values of `n` at which `B_{ii}(n)=0`
identically, if any exist — are governed entirely by the local factor `(1−χ_{167}(−n))/2` of
the 224 identity (i.e. `χ_{167}(−n)=1`, "split," forcing `H_{167}(n)=0` and hence, on
non-square-`n` cells where 224b already found the identity exact, forcing `B_{ii}(n)=0`
whenever the *entire* sum `Σ_s H_p(4n−s²)` vanishes)**. This directly tests whether the
crystal has anything resembling a "gap set" `G` in HJO's numerical-semigroup sense, or
whether (as expected from §2's positivity argument) the quaternary form represents every
sufficiently large `n` and there are no true gaps, only local zero-cells. Most likely
outcome, stated in advance per the no-prebaked-conclusions rule: **no genuine gap
structure — the rank-1/rank-4 disanalogy (§2) predicts this instrument returns a clean
negative**, which is itself worth banking as a registered negative distinguishing the two
objects precisely.

**Instrument C — transplant the `a,b`-charge reflection to the 15-class index, long-shot,
flagged HIGH RISK OF FORCING.** Define, purely formally, `r_{167}(i) := min{h,
dist(167·i, h·ℤ)} − 1 + 1_{h·ℤ}(i)` for `h=15` (playing the role of `a+b`), and the formal
product `P_{167}(q):=∏_{i≥1}(1−q^i)^{-r_{167}(i)}`, then Sage-compare its `q`-expansion
against the Eisenstein contribution isolated in the 224 corollary
(`(p/12)·[n=□] − λ(n)/2`) or against the mass-normalized edge weight `(12/(p−1))·2H_p(0)=1`
named in the 2026-08-30 "witness coordinates fixed" entry. **This is flagged explicitly as
the weakest of the three and the one most likely to be numerology**: `h=15` is not literally
`a+b` for a coprime pair `(a,b)` with `gcd(a,b)=1` in any canonical way (candidates like
`(4,11)` or `(2,13)` are arbitrary choices with no derivation forcing them), and nothing in
§1–§2 supplies a reason the semigroup-gap combinatorics should appear at all in a rank-4,
everywhere-PD setting. Recommend running only as a quick, cheap falsification pass (if run
at all) with the explicit expectation of a clean negative, not as a serious candidate
identity.

---

## 4. The modulus-5 face — and the new primary axis: depth of `q`, and the involutions

### 4.1 The founding case's level is `S`

HJO's founding cases (`a=2`, Andrews–Gordon/Rogers–Ramanujan) live at level `a+b=5` — the
same `5` this project calls `S`, the golden anchor. `READ.md`'s own framing (already banked,
2026-08-31): *"a zero-margin identity family, founded at modulus 5 = S (the RR continued
fraction is φ's)."* The `(2,3)`-torus-knot singularity `x²=y³` (their §1, "the cusp
singularity") is the level-5 case's underlying curve. This subsection maps what, if
anything, connects that founding case to the project's own golden structure — at
**identification** tier throughout, per the explicit instruction not to force it.

### 4.2 THE DEPTH — what `Q(**n**)` (HJO) and `Nrd(α)` (crystal) each grade

**HJO's `Q(**n**)`.** From the paper (eq. 3, p. 3): `U(x) = 1_{x≥0} − 1_{x≥a} − 1_{x≥b} +
1_{x≥a+b}`, and `Q(**n**) = Σ_{i,j∈G} U(j−i)n_in_j`. Working out `U` directly (assuming
`a<b` WLOG): `U=+1` on `[0,min(a,b))`, `U=0` on `[min(a,b),max(a,b))`, `U=−1` on
`[max(a,b),a+b)`, `U=0` on `[a+b,∞)` — a signed step function, symmetric under
`x↦a+b−x` up to the sign flip built into the reflection (consistent with the charge
identity `r_{a,b}(i)=r_{a,b}(a+b±i)` on p. 4). Under the `q=1` combinatorial bijection
(Theorem 7's proof, §4): `Q(**n**)` counts, via Lemma 10's nested-sets bijection, the total
size of a **flag of nested subsets** `X_1⊆⋯⊆X_ℓ`, `Y_1⊆⋯⊆Y_ℓ⊆T` built from the Young
diagram `Y` (the sub-Young-diagram / rectangular-Dyck-path picture of p. 2). This is a
**module-length / colength statistic**: in the Hilbert-scheme-of-points language the paper
opens with (§1, "encodes the geometry of the Hilbert scheme of points on the singular curve
`x^a=y^b`"), `Q(**n**)` is (up to the paper's own normalization) **the colength — the
`ℂ`-dimension `dim_ℂ(Λ/N)` — of the finite-index submodule configuration indexed by `**n**`**,
generalized to the rank-`n` refinement by tracking `k` nested submodules at once rather than
one. It is the paper's own "depth of `q`": each unit increase in `Q` is one more box of the
Young diagram, one more dimension of colength, exactly analogous to the `n²` in the
classical Rogers–Ramanujan `q^{n²}` (a single partition's "energy"), refined to the
two-generator combinatorics.

**The crystal's `Nrd(α)`.** In `B_n(167)_{ij}=r_{ij}(n)/(2w_j)`, the grading variable `n` **is
already, literally, a quadratic form value**: `n = Nrd(α)` for `α∈L_{ij}=I_i·Ī_j`, and
`r_{ij}(n)` is the shell count of that rank-4 lattice at norm `n` — i.e. **the crystal's `Θ_i`
is already, by construction, graded by a quadratic form on a rank-4 lattice**, with no
combinatorial bijection needed to see it as one (unlike HJO's `Q(**n**)`, which starts life
as a bilinear form on an *infinite-dimensional* space `ℤ^G` and only becomes a rank-`n`
finite-dimensional PD form after the cone restriction and the `q,t`-Catalan machinery).
**The depth comparison, stated plainly: HJO must WORK to produce a PD quadratic form (their
ref [8] is an entire separate paper proving `Q(**n**)≥(1/|G|²)‖**n**‖²` on the cone) from
combinatorics that does not obviously carry one; the crystal's `Nrd` IS a quadratic form from
the day the quaternion algebra is written down — depth is handed to it for free by being
definite.** This is the same asymmetry as §2's positivity point, restated at the level of
the grading variable itself rather than the modularity conclusion: HJO's `q`-exponent is an
*emergent*, hard-won depth (a colength statistic requiring proof of positive-definiteness);
the crystal's `q`-exponent (`n=Nrd`) is a *native* depth (a norm form, PD by ramification at
`∞`, no proof required). **[identification]**

### 4.3 THE INVOLUTIONS — three candidate pairings, tiered individually

**(a) The `a,b`-charge reflection `r_{a,b}(i)=r_{a,b}(a+b±i)` ↔ the Fricke involution.**
Stated in the paper (p. 4, immediately after defining the charge): *"It is worth noting that
`r_{a,b}(i) = r_{a,b}(a+b±i) ≥ 0`... `P_{a,b}(q)^{-1}` is a product of `(a−1)(b−1)` modular
units of the form `ϑ_{i;a+b}(q)=(q^i,q^{a+b−i};q^{a+b})_∞`."` **[cite — direct quote,
theorem-grade as stated in the paper]** This is a reflection of the *exponent index* `i`
about the center `(a+b)/2` of the level-`(a+b)` fundamental domain — the combinatorial
shadow, at the level of an eta-quotient's exponent bookkeeping, of the geometric Fricke
involution `w_{a+b}: τ↦−1/((a+b)τ)` on `Γ_0(a+b)`, which is classically known to act on
eta-quotients `∏η(dτ)^{r_d}` by swapping the divisor pair `d↔(a+b)/d` — i.e. reflecting
exponents in exactly this shape. **[cite — the general eta-quotient-under-Fricke fact,
standard, moderate confidence]** **Project partner: R4** (`ANNOUNCEMENT.md`, script 70,
10/10): *"Poisson duality on the operator's own lattices IS the Fricke involution:
`dual(L_{ij}) ≅ L_{π(i),j}` exactly ... `π` = the Fricke permutation."* Both are, in shape,
"reflect the index/exponent coordinate under the level's own Fricke involution." **The
precise correspondence is NOT yet checked**: HJO's involution acts on the integer `i`
indexing eta-quotient exponents in `ℤ/(a+b)ℤ`-like coordinates; R4's acts on the **ideal-class
index** `j∈{1,…,15}` via the permutation `π`. These are different index sets (a divisor/level
coordinate vs. an ideal-class coordinate) that happen to both carry an involution with the
same name. **Tier: identification for the shape-match; NOT claimed as the same map, only the
same species of map (both = "Fricke acting on an exponent/index coordinate").**

**(b) The symmetric-numerical-semigroup duality `x↦f−x` (`f=ab−a−b`, Sylvester's Frobenius
number) ↔ a functional equation.** Two-generator numerical semigroups are always
**symmetric** (Kunz's classical characterization): `x∈Γ ⟺ f−x∉Γ`, for every integer `x`.
**[cite, believed correct, standard — flagged unsure only on exact attribution to Kunz vs.
folklore, not on the mathematical content]** Symmetric numerical semigroups are exactly
those whose semigroup ring `ℂ[Γ]` is **Gorenstein** — the commutative-algebra statement
behind the reflection, giving a palindromic-type duality on the associated Hilbert/Poincaré
series about the center `f/2`. Structurally this is the same *shape* of statement as a
functional equation `s↦(\text{fixed point})−s` swapping membership/non-membership — the
combinatorial-algebra analogue of `ζ(s)↔ζ(1−s)` or `L(f,s)↔ε·L(f,2−s)`. **Candidate project
partner: NOT R4 this time** (R4 is the Fricke/index reflection, already claimed for (a)) —
the better candidate is the crystal's own analytic functional equation on the weight-2
`L`-functions attached to `S_2(Γ_0(167))`, `L(f,s)=ε_f·L(f,2−s)`, and/or the project's `θ`
involution (R6: "quaternion conjugation = Rosati = Atkin–Lehner = Wick," reflecting `s↦1−s`
on the completed zeta side per the 2026-07-01 confluence architecture). **This is flagged
explicitly as a SHAPE-parallel only, not an identity-parallel**: the semigroup side is
discrete combinatorics on gaps of `Γ=⟨a,b⟩⊂ℤ`; the crystal side is analytic symmetry of a
Dirichlet series. No algebraic map between them is proposed here — the honest reading is
"both are instances of the general phenomenon *Gorenstein/self-dual grading ⟺ reflection
symmetry*," which is a real mathematical commonality but not a bridge between these two
specific objects. **Also flagged: no rank-4 analogue of "gap" was found** (§3, Instrument B's
predicted negative) — since the quaternary form represents essentially all sufficiently
large `n` with no true gaps, the crystal likely has **no literal numerical-semigroup-of-gaps
object at all**, which weakens (b) as a genuine structural bridge rather than a
family-resemblance. **Tier: identification, weak — flagged as the least load-bearing of the
three involutions.**

**(c) The residue-class swap `{1,4}` (mod 5) `↔` `{2,3}` (mod 5) under `Gal(ℚ(√5)/ℚ)` ↔ the
project's own `θ = √5→−√5` involution.** This is the strongest of the three, because both
halves are already independently established (one classical, one already in the ledger) and
the chain connecting them requires no forcing.
- **Classical half [cite, standard quadratic Gauss-sum theory, confident]:** `(ℤ/5ℤ)^×`
  splits into quadratic residues `{1,4}` and non-residues `{2,3}`. `ℚ(√5)` is the unique
  quadratic subfield of `ℚ(ζ_5)` cut out by this splitting: `Gal(ℚ(ζ_5)/ℚ)≅(ℤ/5ℤ)^×`, and the
  index-2 subgroup `{1,4}` (residues) is exactly `Gal(ℚ(ζ_5)/ℚ(√5))`, fixing `√5`; the coset
  `{2,3}` sends `√5↦−√5`. RR's `G(q)` (exponents `≡±1`, i.e. residue class `{1,4}`) and
  `H(q)` (exponents `≡±2`, class `{2,3}`) are therefore **graded exactly by the two cosets of
  `Gal(ℚ(√5)/ℚ)` inside `Gal(ℚ(ζ_5)/ℚ)`** — a precise, checkable, classical fact.
- **Project half [already banked in the ledger, identification tier, multiply attested]:**
  `proof.md` states, repeatedly and independently across the 2026-06 sessions (lines 1751,
  1906, 1959, 2097, 2108, 2231, 2403–2404, 2821 — a representative sample, not exhaustive):
  *"Wick rotation ≡ Galois `√5 → −√5` ≡ Connes `J` ≡ Atkin–Lehner `W` ≡ C-conjugation
  (matter↔antimatter)"* and *"`disc(orbit-a) = 5 = S` ... `= the Wick Galois twist `√5→−√5`.`"*
  Orbit-a's polynomial `T²+T−1` has roots `{1/φ,−φ}` (line 2384), and `1/φ=(√5−1)/2`,
  `−φ=−(1+√5)/2` are exchanged exactly by `√5↦−√5` — a direct check, not an assumption.
- **The chain:** RR's `{1,4}`↔`{2,3}` swap under `Gal(ℚ(√5)/ℚ)` **is a Galois automorphism of
  the same field, `ℚ(√5)`, that the ledger's `θ` already names** (Wick = Connes' `J` =
  Atkin–Lehner `W`). Both the RR residue split and the orbit-a root split are, independently,
  graded by the same order-2 Galois group. **This does not prove they are "the same"
  involution in any stronger sense than sharing a Galois group** — RR's residues live in
  `ℤ/5ℤ` (an exponent-congruence datum) while orbit-a's roots live in `ℚ(√5)` itself (an
  eigenvalue datum) — but the shared field and the shared already-multiply-identified name
  (`θ`) make this the **best-grounded of the three involution pairings**, resting on a
  classical fact plus an existing ledger identification rather than on a fresh guess.
  **Tier: identification — real and well-grounded, but stop short of claiming RR's `{1,4}`/
  `{2,3}` split literally *is* an instance of `θ` acting on the crystal; state only that both
  are governed by the same Galois group `Gal(ℚ(√5)/ℚ)`, which the ledger already calls `θ`.**

---

## 3 strongest findings and honest verdict

**Finding 1.** The crystal already has an HJO-type statement — "PD quadratic form graded
`q`-series ⟹ modular object" — and it is **closed, not open**, via a route entirely
different from and much older than HJO's: Eichler/Hecke theta-series theory (1950s),
because `B_2(167)`'s quaternion order is **ramified at infinity**, so its norm form is
positive-definite for free (no cone restriction, no separate positivity theorem needed —
unlike HJO's ref [8], an entire paper devoted to proving positive-definiteness on a cone).
The interesting HJO-style hard work (cone positivity, `q`-Vandermonde/Gröbner machinery) is
a substitute for a positivity the crystal never had to fight for.

**Finding 2.** `Gap A` in this project's own ledger (`ζ(s)ζ(s−1)`, named 2026-08-30, `proof.
md:21225`, arising from `(Λ∗σ₁)(q)=log q`) **is, structurally, the unramified local-factor
product of a Solomon-type zeta function** (§1.1–1.2: `ζ_{ℤ,ℤ^n}(s)=ζ(s)ζ(s−1)⋯ζ(s−n+1)` is
literally Solomon's own `n=2` example, and the split-prime local factor of any order-zeta of
a quaternion order recombines into exactly this product). This connection was found
independently by the project (naming it "EichlerSelbergHypothesis," no reference to
Solomon) and by this reading of HJO's citation trail — the two independently-derived threads
land on the same object.

**Finding 3.** The strongest of the three candidate involution pairings (§4.3c) is real and
well-grounded without forcing: RR's `{1,4}`/`{2,3}` mod-5 residue split is classically the
splitting of `(ℤ/5ℤ)^×` by `Gal(ℚ(√5)/ℚ)`, and this project's own ledger has *already and
independently*, across half a dozen 2026-06 entries, named `√5→−√5` as `θ` = Wick = Connes'
`J` = Atkin–Lehner `W`, and shown orbit-a's roots `{1/φ,−φ}` are exchanged by exactly this
map. Both RR's exponent grading and the crystal's own golden factor live under the same
Galois group without any new construction being needed to see it.

**Honest verdict: there is something here, but it is not a new open identity to chase — it
is a confirmation, from an unrelated fresh paper's citation trail, that the crystal's
positivity (Finding 1), the ledger's own unexplained `ζ(s)ζ(s−1)` object (Finding 2), and the
ledger's own `θ` involution (Finding 3) all sit inside one classical formalism (Solomon
1977 / Hey 1929 zeta functions of orders) that this project had not previously named.** The
value is in the naming and the citation anchors (§1.2's Hey/Bushnell–Reiner pointer is worth
a real literature check, flagged unsure throughout), not in a new instrument: of the three
PROPOSED instruments in §3, Instrument A (the order's own Solomon zeta, checked against the
classical Euler-product prediction) is the one most likely to sharpen "Gap A" into something
citable; Instrument B is most likely to return a clean, useful negative (no gap structure);
Instrument C is numerology-risk and should be run only as a cheap sanity check, if at all.
No instrument in §3 has been run — all require ledger registration by the main session
before execution, per standing rule.
