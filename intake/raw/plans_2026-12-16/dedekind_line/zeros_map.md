# project-zeros: what it proves and how (reading only)

Source: `dl-alpoge-src/src/Arithmetic/project-zeros/src/`. It has 6,525 files in `P/`, `Q/` and `Statements/`, about 934k lines, on Lean v4.34.1 with Mathlib d13f23b7.

Nothing was built, run, ported or copied. "Proved" below means the file contains a proof term for Lean to check. Whether the Lean kernel accepts it is **unchecked**.

## 0. Scope and honesty

**Markers.**
- **[V]**: I read it in the Lean (a type verbatim or a proof read).
- **[V-h]**: a helper read it and I re-read the type or the import-graph claim.
- **[I]**: inferred, from the shape of the statements or from a helper's reading I did not re-check.

**Hygiene checks, by grep over all 6,525 files [V].**
- None of the following appear: `axiom`, `sorry`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `opaque`, `ofReduceBool`, `debug.skipKernelTC`.
- 8 files define macros, and all are tactic macros (`macro "nb" : tactic => …`).
- No comments, docstrings or text addressed to a reader or an AI were found.
- The three statement files import only Mathlib, so project code cannot redefine what they say.

**Helpers.** Two helper reads ran on opus, one on the Artin chain and one on the core machinery. I re-checked their load-bearing claims: every type quoted below, the cone sizes, and the claim that the analytic chain does not import the core. Their deeper readings are marked [I].

**Tools.** The scripts (python, run with `-I`, reading files as text) are in `/private/tmp/claude-501/s/849481793763/scratchpad/ztools/`:
- `show.py` prints a declaration;
- `graph.py` and `closure.py` give the import graph and import cones;
- `ns.py` gives namespace and vocabulary statistics.

**Cone sizes.** A cone is the transitive closure over **all** imports inside the project, Mathlib excluded. That is what a build needs. A `public import`-only closure is smaller; where it matters it is given separately.

## 1. The three statements [V]

- **ERH** (`Statements/ExtendedRiemannHypothesis.lean`). For every number field F there is an entire Z with Z(s) = (s−1)·`NumberField.dedekindZeta F s` for Re s > 1, and every zero of Z with Re s > 0 has Re s = 1/2.
  - `dedekindZeta` is Mathlib's L-series of ideal counts.
  - So this is GRH for Dedekind zeta functions, including no zeros on Re s ≥ 1 apart from what (s−1) removes.
  - `w493061.w118672 : ExtendedRiemannHypothesis.Statement = w920300.w740790 := rfl`. The same text is also defined as `v648205.w740790` (P/M33870).
- **Artin holomorphy** (`Statements/ArtinHolomorphy.lean`). Take L/K Galois of number fields and ρ an irreducible, nontrivial (∃ g, ρ g ≠ 1) finite-dimensional complex representation of Gal(L/K).
  - Euler factors det(1 − z·ρ(Frob) | V^{I_Q}) exist at every finite place. Frobenius is defined by σx ≡ x^{Nv} mod Q.
  - For any choice of them, the Euler product equals an entire function f on Re s > 1.
  - `w897157 := w920300.v556251.w562178`.
- **Dedekind** (`Statements/DedekindConjecture.lean`).
  - Quotient: ζ_K/ζ_k is entire for every K ⊇ k.
  - Compositum: g·ζ_K·ζ_M = ζ_{K⊔M}·ζ_{K⊓M} with g entire.
  - Both come from `w920300.w696083.w715011` and `.w353361` (P/M72031), which come from Artin holomorphy in the form `w165825`, via `w620515.w778041` and `.w233032` (P/M13345).

## 2. ERH: the chain, top-down

| # | node (file) | statement type, shortened | ordinary mathematics | |
|---|---|---|---|---|
| E1 | `w920300.w591126.w012975` (P/M80051) | `: w740790 := w551064 v648205.v879065.w797686 w883580.w578280` | ERH equals the functional equation plus the zero-free half-plane | V |
| E2 | `w920300.w551064` (P/M05175) is `w930170.w012975` (P/M33739, cone 5 files) | `(w512847 : w230043) (w051453 : w883580.w697485) : w740790` | GRH from the two inputs below (proof below this table) | V |
| E2a | `w230043` (P/M79029, P/M33870), proved by `v648205.w797686 := fun K => w838313.w961512 K` (P/M14008 to P/M44861) | `∀ K, ∃ ξ, Differentiable ℂ ξ ∧ (∀ s, ξ (1 - s) = ξ s) ∧ ∀ s, 1 < s.re → ξ s = s*(s-1)*|discr K|^(s/2) * Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s` | the completed Dedekind zeta is entire and symmetric | V |
| E2b | `w883580.w697485` (P/M87040), proved by `w883580.w578280 := w442776 w257672` (P/M26845, cone 3,377 files) | `∀ K, ∃ Z, DifferentiableOn ℂ Z {1/2 < re} ∧ (∀ s, 1 < s.re → Z s = (s-1)*dedekindZeta K s) ∧ ∀ s, 1/2 < s.re → Z s ≠ 0` | (s−1)ζ_K is holomorphic and zero-free on Re s > 1/2. **This is the whole difficulty.** | V |
| E3 | `w442776` (P/M13249) | `(h : w568843) : w697485 := w085564 fun L … δ … => w979540 (w001988 L) … (w528948 L (w991270 h L) δ …)` | a "core object" gives smoothed Chebotarev bounds, which give the zero-free half-plane | V |
| E4 | `w085564` (P/M58923, cone 81 files); `w645951` (P/M18855, 79 files) | `(h : ∀ L Galois/ℚ, ∀ δ, 0<δ → δ<1/2 → w238839 (w761053 L) (w844987 L) δ) : w697485` | the analytic converse (detail below this table) | V types, I mechanism |
| E4′ | `w238839 sh 𝒬 δ` (P/M29208) | `∃ A ≥ 1, ∀ B, ∃ C, ∀ᶠ x, ∀ q ∈ 𝒬, x^A ≤ q ≤ x^B → ∀ c, ∀ S ⊆ primes, Σ_{p∈S} sh c p · log p · (W(x/p)/x − W(qx/p)/(qx)) ≤ 4/|Γ| · log q + C·x^(−δ)` | a one-sided bound with power saving x^{−δ}, uniform in large split-prime moduli q (definitions below this table) | V |
| E5 | `w979540` (P/M98999) | `w536640 sh 𝒬 δ → w238839 sh 𝒬 δ` | variant: the bound at a shifted x′ ∈ [qx(1−x^{−δ}), qx], with primes up to Z ≥ (qx)², gives the bound for arbitrary prime sets | V |
| E6 | `w528948` (P/M13249, cone 2,684 files) | `(hw : w135404 L) : ∀ δ, 0<δ → δ<1/2 → w536640 (w761053 L) (w844987 L) δ` | from the core object to square-root-saving Chebotarev prime-sum bounds (route below this table) | V type, I reading |
| E7 | `w991270` (P/M66326, 1,222 files) | `(h : w568843) (L) [IsGalois ℚ L] : w135404 L`, where `w135404 L := ∀ c₀, ∃ w : w178017 L, c₀ ≤ w.w809109` | the core object is base-changed to L, with per-prime "Core", digit and Witt-vector data (`WittVector.teichmuller` in P/M72738) and a size parameter as large as wanted | V |
| E8 | `w257672 : w568843` (P/M26845) | `⟨w579531, w505422.degree, w505422.w727006, w505422.w012600, Field.w217933 …⟩` | fields of `structure w568843 : Prop` (P/M66326), listed below this table | V |
| E9 | `w579531` (P/M20829), `w505422` and `w569298` (P/M44547) | `w569298 : w357961.w016441` (= `Nonempty v827334`), from `w357961.v810778.w423685 : w026558` | the core object exists because of a tensor-network lower bound (statement and route below this table) | V statement, V-h route, I meaning |

**E2: how GRH follows from the two inputs [V].**
1. H := ξ·|d|^{−s/2}·Γℝ^{−r₁}·Γℂ^{−r₂} is entire with H(0) = 0.
2. Z := `dslope H 0` = (s−1)ζ_K.
3. By the identity theorem Z agrees with the zero-free Z of E2b on Re s > 1/2.
4. A zero with 0 < Re s < 1/2 gives ξ(s) = 0, because the Gamma factors do not vanish for Re > 0.
5. Then ξ(1−s) = 0, so Z(1−s) = 0 with Re(1−s) > 1/2, a contradiction.

**E2a: how the functional equation is proved [V types, I method]. It is Hecke's theta/Poisson method.**
- `w270045` (P/M45357) splits ζ_K over the ideal classes (via `ClassGroup`) into lattice sums `w801888`: Σ over x ∈ J inside Mathlib's `mixedEmbedding.fundamentalCone` of |N x|^{−s}.
- `w250920` (P/M56506) handles each fractional ideal Λ with a periodic weight mod M and real sign set A. It gives entire E and Ê with:
  - E(s) = u/(N(Λ)·√|d|)·Ê(1−s), where u⁴ = 1;
  - Gamma factor Γℝ(s)^{r₁−|A|}·Γℝ(s+1)^{|A|}·Γℂ(s)^{r₂};
  - values at 0;
  - growth ≤ C·exp(C|s|^{3/2}).
- The theta series is `v384309` in P/M00242: Σ w(a)·∏ signs·exp(−π Σ_v mult·y_v·|a|_v²).
- The same lemma gives continuation of Hecke L-functions of finite-order ray-class characters, `w632576` (P/M54508). Cone 62 files (P/M14008) / 67 files (P/M54508).

**E4: the analytic converse [V types, I mechanism].**
1. Embed K in its Galois closure L (`w723916`).
2. Write the prime part of log ζ_K through Frobenius shares.
3. For each δ, `w510574` (P/M64602), via `w409637` (P/M42408, integrability of |S(t)−ℓ|·e^{σt} for a smoothed integrated prime-counting function) and `w458222` (P/M85263, a Laplace transform), continues Σ_p sh(c,p) log p p^{−w} − 1/(|Γ|(w−1)) to Re w > 1−δ.
4. `w025442` glues the δ → 1/2.
5. `w553426` (P/M15506): if log ζ_K = P + h with P′ = −(G + 1/(w−1)) and G, h holomorphic on Re > 1/2, then (s−1)ζ_K extends holomorphically and zero-free (it is exp of a primitive).
6. `w924064` (P/M18924) supplies enough split primes q (Σ 1/q over [x^A, x^B] ≥ c), from Mathlib's `dedekindZeta_residue_ne_zero`.

This is Landau-type analysis: a power-saving prime-sum bound gives a zero-free half-plane. It needs the bound for **some δ > 0** even to reach any strip, so it cannot cheaply give Re s ≥ 1 on its own.

**E4′: the definitions in the bound [V].**
- W(y) = ∫₀^y (1−(1−u)₊⁴)/u du (`w873176`, `w155627`; P/M40988).
- sh(c,p) (`w761053`) = the share of primes of L over an unramified p whose `IsArithFrobAt` is c.
- 𝒬 (`w844987`) = the primes split completely in L.

**E6: the route inside [V types, I reading].**
- The steps run through the lemmas `w331626` (gives `w903334 L`), `w420295` (`w127755 L`), `w661193` (`w222413 L`), `w694777`/`w020674` (`w416668 L`), `w099663`/`w107639` (`w796216 L`), then `w525077` (P/M62381). They are unconditional; only the last step uses `hw`.
- The parameters are a probability weight on windows of primes (`v052466`), a random residue mod a large q, and bounded-height "lifting" of its P-adic digit expansions (`v753664`).
- The √x comes from m = ⌈√x⌉ digit levels: the error is (log x)^{O(1)}/√x, which beats x^{−δ} for every δ < 1/2 [V in `w525077`].
- [V] This cone does not import the tensor bound (P/M91195), the object construction (P/M27339), or the constant-2000 bound (P/M62211).

**E8: the fields of `w568843` (P/M66326) [V].**
- `arith : ∃ A : v746865, w230002 A ∧ w347031 A`.
- `degree : ∀ A, Nonempty (v622112 A)`, by `w378748` (P/M55384, invariant Hahn–Banach).
- `w727006 : ∀ A d, d.w339979 2000`, by `w256290` (P/M62211, ten lemmas).
- `w012600 : w356041` (rfl).
- `baseChange : w370318`, by `w217933` (P/M43707).

**E9: the tensor-network lower bound [V statement, V-h route, I meaning].**
- `w423685 : w026558` is proved `by_contra`, from `v211985` (P/M22157), whose own cone is 255 files.
- `w026558` (P/M32970, verbatim): `∃ δ C, 0 < δ ∧ ∃ᶠ N in atTop, ∀ J ≤ 2^(δN), ¬ w746401 N J (1/2^(CN)) (1/2^(2CN))`.
- `w746401 N J θ acc`: there are J tensor rings on the 4-cycle with ±1/0 tables, legs in Fin 2^N, bonds 2^p, 2^{N−p}, 2^p, 2^{N−p}, each scaled by 2^{−h}, and an integer tensor Z, with |θ·[x₀=x₂ ∧ x₁=x₃] − Σ_j t_j(x) − Z(x)| ≤ acc for all x.
- In words: approximating the "crossing" tensor mod ℤ by 4-cycle networks needs exponentially many terms.
- From the bound: a planar "Flat" model, then an ultraproduct over `Nat.hyperfilter` (namespace `v174784`), then `v827334`, then `A : v746865`.

**The core objects [V types, I meaning].**
- `v746865` (P/M32461) extends `w058570 ℚ` (P/M35644). It has:
  - a lattice of subspaces of a ℚ-module, closed under ⊓, ⊔, matrix images and preimages, with a relative measure `rel` (`w322504`, `v747052`), normalised to mass 1;
  - a map from ℝ-indexed families of partitions of configuration spaces to filtrations, with a Gaussian-type pair law (`normal`) and finitary-permutation symmetry;
  - for every prime ℓ an "ℓ-adic" metric structure `pl ℓ`, where scaling by q shifts by v_ℓ(q);
  - a product-formula inequality `w626813`: Σ_ℓ log ℓ·(local terms) ≤ the height of an integer matrix;
  - reductions `res P` to the algebraic closure of F_P, Frobenius-invariant by `w347031`.
- `v622112 A` (P/M33392) is a degree function:
  - ≤ 0 on generated subobjects;
  - additive and invariant;
  - ≥ −`binEntropy` on generators;
  - with integer-matrix and "cut" inequalities.
- `w339979 C` bundles ten inequalities, including `goodReduction`, `node`, and an abc-shaped one.
- My reading [I]: an infinite-dimensional "adelic" geometry over Spec ℤ with Arakelov-style degree, built by compactness.

**Sizes.**

| piece | module | files | lines |
|---|---|---|---|
| tensor bound | P/M91195 | 342 | 50.6k |
| object construction | P/M44547 | 1,673 | 241.8k |
| constant-2000 bound | P/M62211 | 426 | 57.2k |
| degree existence | P/M55384 | 380 | 51.7k |
| base change | P/M43707 | 1,029 | 148.5k |
| analytic chain | P/M13249 | 2,684 | 382.5k |
| all of E2b | P/M26845 | 3,377 | 480.6k |

## 3. Artin holomorphy: the chain

| # | node (file) | type, shortened | mathematics | |
|---|---|---|---|---|
| A1 | `v556251.w562178` (P/M13623) | `: w305450 := v527048.w562178 w257672 w314569` | `w305450` (P/M58662) is `ArtinConjecture` verbatim (`w969198` = IsEulerFactor) | V |
| A2 | `v527048.w562178` (P/M86128) | `(h : w568843) (hq : w850815) : w305450 := Classical.w073332 (w442776 h) (w741371 h hq)` | uses ERH for Dedekind zetas plus a second consequence of the core | V |
| A3 | `Classical.w073332` (P/M18124, cone 413 files) | `(w051453 : w697485) (hQ : ∀ L Galois/ℚ, Nonempty (v478720 (w761053 L)) → w285283 (w761053 L)) : w305450 := w831666 w246187 w931557 w797686 w302545 w051453 hQ` | **Artin holomorphy conditional on exactly two inputs: ERH (Re > 1/2) and the bound hQ** | V |
| A4 | `w831666` / `w619974` / `w948377` (P/M20676, 152 files) | all classical inputs as hypotheses; `w619974 : … → w934547` | for every ρ, L(s,ρ)·(s−1)^{dim V^G} extends to an entire f whose zeros with Re > 0 lie on Re = 1/2. This includes GRH for Artin L-functions. For irreducible nontrivial ρ, V^G = 0. | V-h |
| A5 | `w930170.w991658` (P/M29129, 68 files) | `(hH) (hR) (w230043) (w697485) … (hE : ∀ D, … → ∀ γ, w959766 (D.v384309 γ)) (χ = Σ nᵢ Ind ψᵢ) (hpos) (hm) : ∃ f entire, zeros on Re=1/2, exp(log L(χ,s)) = f s/(s−1)^m` | the assembly (steps below this table) | V type, V-h proof |
| A6 | `v478720.w184098` (P/M71019, 78 files) | `(D : v478720 sh) (hq : w285283 sh) (…) (h0 : Σ_σ D.v384309 0 σ = 0) (γ) : w959766 (D.v384309 γ)` | the Heilbronn-type class function is positive definite (definitions and proof below this table) | V type, I mechanism |
| A7 | `w131417` (P/M78042, 58 files) | constructs `Nonempty (v478720 (w761053 M))` | the Frobenius-class prime series = 1/(\|G\|(s−1)) − Σ_k coef(σ,k)·fn_k′/fn_k, where fn_k are Hecke L-functions over subgroups and coefficients come from cyclic-subgroup characters (Deuring reduction). It takes ERH as a hypothesis. | V-h |
| A8 | `w741371` / `w493943` (P/M92361, cone 3,926 files) | `(hw : w135404 L) (hq : w850815) (hD : Nonempty (v478720 …)) : w285283 (w761053 L)` | hQ is proved from the **same core object** as ERH plus `w850815` | V |
| A9 | `w314569 : w850815` (P/M42831, cone 4,611 files) | a long quantitative statement about integer step profiles and `w178017` objects (P/M33881) | per the helper: a Diophantine height bound in the core structure. Too large to unfold (its definition's cone alone is 1,074 files). | V type only |

**A5: the assembly steps.**
1. Brauer: χ_ρ = Σ nᵢ Ind ψᵢ.
2. Each ψᵢ becomes a Hecke character via cyclic class field theory.
3. Hecke L-functions are entire (up to the pole at s=1 for trivial ψ). Their zeros off Re = 1/2 are excluded because L(ψ) divides ζ of a fixed field, which satisfies ERH and the functional equation.
4. Gamma-factor counting gives Σ nᵢ ord ≥ 0 off the line.
5. On the line, Σ nᵢ ord_{1/2+iγ} = ⟨θ_γ, χ⟩ ≥ 0 by positivity (hE).

**A6: definitions and proof.**
- `v384309` (P/M98670): θ_γ(σ) = Σ_k coef(σ,k)·`analyticOrderNatAt` (fn_k)(1/2+iγ).
- `w959766` (P/M41277): Σ_σ θ(σ)·Σ_τ φ(στ)·conj φ(τ) ≥ 0 for all φ.
- The proof is by contradiction. A non-positive θ_γ, put into an explicit formula with a test function, forces a log² term in a prime pair-correlation sum, while hQ caps it at a single log [I].

**Classical inputs to A3 [V-h, types V].**
- `w246187 : w550716` (P/M58902, 28 files): eight finite-group facts, including Brauer induction (`w984174`, proved in `w200920`), positive-definite pairing, and Frobenius reciprocity for invariants.
- `w931557 : w632576` (P/M54508, 67 files): continuation and polynomial growth of Hecke L-functions on Re ≥ −1/2.
- `w797686 : w230043`: the Dedekind functional equation (P/M14008, 62 files).
- `w302545 : w590000` (P/M38374, 224 files): every 1-dimensional character of Gal(L/K) is a ray-class character, with matching Frobenius and infinity data. That is Artin reciprocity, proved in-house as cyclic class field theory (`w507089.w313327 w931557`): the first inequality `w276177` plus an analytic second inequality `w257087` from Hecke L-functions [I for the internals].

**So, how Artin holomorphy is obtained.** Brauer induction and in-house class field theory express L(s,ρ) through Hecke L-functions. Dedekind ERH confines all possible poles to Re s = 1/2. Those poles are then excluded by a Heilbronn-character positivity argument, fed by a pair-correlation-type upper bound on Chebotarev prime sums (hQ). hQ comes from the core machinery, not from ERH. **It is not "Artin from ERH" alone.**

## 4. The method in plain terms

**The shell is classical.**
1. Hecke's theta/Poisson method gives continuation and the functional equation of ζ_K and of Hecke L-functions. This is where the Gamma factors (Γℝ(s)^{r₁}, Γℝ(s+1) at sign places, Γℂ(s)^{r₂}) and |d_K|^{s/2} come from.
2. A Landau/Tauberian converse turns a power-saving bound on smoothed Chebotarev prime sums in the Galois closure into a zero-free half-plane Re s > 1 − δ.
3. The reflection s ↦ 1 − s puts the remaining zeros on the line.

**Not used.** Nothing is an explicit-formula positivity criterion (Weil, Li), a trace formula, or a spectral argument. Explicit formulas appear only on the Artin side, to exclude poles.

**The two ERH inputs.**
- `w230043` is the functional equation and entire continuation of the completed ζ_K.
- `w697485` is "(s−1)ζ_K is zero-free on Re s > 1/2". That is GRH to the right of the line. All the difficulty sits in `w697485`.

**How `w697485` is reached.** Not by analysis. The prime-sum bound with error (log x)^{O(1)}/√x is derived from an abstract arithmetic object:
- an infinite-dimensional measured lattice of subspaces over ℚ with a Gaussian-type structure;
- ℓ-adic metric structures at every prime, linked by a product-formula inequality;
- Frobenius-invariant reductions modulo every prime;
- degree functions that satisfy Arakelov- and abc-shaped inequalities with constant 2000.

The object is base-changed to L. "Digit / lifting on average" lemmas over windows of primes then yield the bound [I]. The object itself is obtained by compactness and ultraproducts from a planar "Flat" model. That model exists because of a lower bound in tensor-network complexity, proved by contradiction: approximating the crossing tensor mod ℤ by 4-cycle networks needs 2^{δN} terms.

Among the options in the brief, this is closest to a height / tensor-geometry argument [I]. I cannot match it to a published method. A GRH proof whose only hard unconditional input is a combinatorial tensor lower bound would be unprecedented. That the kernel accepts it is unchecked.

**Artin holomorphy.** It is Brauer induction plus in-house cyclic class field theory plus Dedekind ERH, which confine poles to the critical line, plus a pair-correlation bound (from the same core), which makes the Heilbronn-type characters positive definite and so excludes those poles.

## 5. Module map

The 6,525 modules split into layers. Each module is assigned to the first layer, in this order, whose import cone contains it. Namespaces are the obfuscated top two levels. Vocabulary is the Mathlib names that are over-represented in the layer. Layers A–I together are the shipped ERH cone (3,707 files / 517k lines).

| layer | files | lines | main namespaces | distinctive vocabulary | what it is |
|---|---|---|---|---|---|
| A. Hecke FE, Hecke L continuation, cyclic CFT | 235 | 27.3k | `v648205` | Ideal, InfinitePlace, FractionalIdeal, Ideal.absNorm, Gal | classical analytic algebraic number theory (theta/Poisson, Artin reciprocity for characters) |
| B. finite-group representation theory | 28 | 2.5k | `w920300` | Subgroup, Representation, LinearMap.trace, FiniteDimensional | Brauer induction, characters, induction |
| C. tensor-network lower bound (+ `Q/`, 35 sorting-network files) | 342 | 50.6k | `w357961.v810778`, `w552359`, `w933934` | SignType, Sum.elim, Val, Fin (2^N) | the combinatorial core, proved by contradiction |
| D. ten inequalities with constant 2000 | 426 | 57.2k | `w357961`, `w883580.v602443` | M.Sub, Matrix, ENNReal, ∫, ⨆, Antitone | consequences of the axioms of the object and degree |
| E. existence of degree functions | 24 | 3.8k | `w357961.w773256` | Real.negMulLog, Matrix.fromBlocks | invariant Hahn–Banach |
| F. Flat / ultraproduct construction of A | 885 | 130.5k | `w357961.w080701` (62k), `w357961.v174784` (40k) | OnePoint, Ultrafilter/Filter, Tendsto, Flat, RatFunc, WittVector | building the adelic object, ℓ-adic structures, digits |
| G. base change of A to Galois L | 26 | 2.5k | `w883580.Field` | Module.Basis, Algebra.norm | |
| H. object → square-root-saving Chebotarev prime-sum bounds (incl. the analytic converse) | 1,673 | 236.0k | `w883580.Field.v690086` (76k), `w883580` (ℚ version, 75k), `w883580.Cone` | ZMod, Nat.Primes, NumberField.house, Indep, Lp, IsGalois | the analytic-combinatorial bridge |
| I. ERH assembly and the Artin-meromorphy pieces the ERH top file also imports | 68 | 7.1k | `w920300.w930170`, `w920300.v335278` | HeightOneSpectrum, Ideal.absNorm, Complex.log | |
| J. Artin: proof of `w850815` (height bound for pair correlation) | 1,926 | 300.3k | `w920300.v468098`, `.Filter`, `.v599355`, `.v307400`, `.w502244`, … | Real.log, Real.sqrt, ZMod, Fintype.card, rpow | heavy real-variable estimates |
| K. Artin: rest (hQ derivation, Heilbronn positivity, assembly, Dedekind) | 773 | 107.5k | `w920300.w541013` (38k), `.w196431`, `.v705012` | NumberField, IsGalois, ∫, Real.exp | |
| L. imported by no `Statements` file | 119 | 9.0k | `v648205.w538264`, `w920300.w842245`, `w883580.w129986` | Ideal.absNorm, Representation | orphans, including `w883580.v524025 : RiemannHypothesis` (Mathlib's RH, P/M98574; own cone 2,469 files) and a Dirichlet-L GRH development |

Total: 6,525 files / 934,104 lines. The shipped ERH top file imports P/M05175, which also holds the Artin-meromorphy theorem `w347739`. So the shipped ERH cone (3,707) is about 260 files larger than the minimal one: P/M33739 ∪ P/M14008 ∪ P/M26845 = 3,443 files / 487.7k lines.

## 6. Smallest liftable pieces

(Counts are all-import cones; public-only counts in brackets where they differ. No LICENSE or README was found in the download, so check the terms before lifting anything.)

### (a) Non-vanishing of ζ_K on Re s ≥ 1, s ≠ 1

- **No lemma in project-zeros proves ζ_K ≠ 0 on the line Re s = 1** [V by grep].
  - I searched for `1 ≤ s.re`, `s.re = 1`, `re ≥ 1` and for `≠ 0` on `dedekindZeta`, `LSeries`, `LFunction` and the Hecke series `w040367`.
  - What exists:
    - `w883580.w404835 {s} (hs : 1 < s.re) : dedekindZeta K s ≠ 0`, in P/M64436, cone **11 files / 1,076 lines**. It is the Euler product. The same file has `w638810` for Hecke L-series, also on Re > 1.
    - The line Re s = 1, together with all of Re s > 1/2, comes **only** from `w883580.w578280 : w697485` (P/M26845): **3,377 files / 480.6k lines** [2,097 public-only].
  - There is no cheap sub-cone. The converse step (`w085564`, 81 files) needs the prime-sum bound `w238839` for some δ > 0 before it gives any zero-free strip. That bound is a zero-free-strip-strength statement, not known classically.
- **ℚ and Dirichlet cases.** The project uses Mathlib's `riemannZeta_ne_zero_of_one_le_re` (P/M74067, P/M78917).
  - Mathlib also has `DirichletCharacter.LFunction_ne_zero_of_one_le_re` [V in rh-lean's Mathlib copy, rev 0df444a, `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:398`; unchecked at d13f23b7].
  - That copy's `NumberField/DedekindZeta.lean` has only the definition, the residue (`dedekindZeta_residue_ne_zero`) and the limit at 1⁺. It has no continuation and no non-vanishing.
- **The cheapest honest route is new work, not a lift.**
  - Take the continuation from `v648205.w797686 : w230043`. That is P/M14008, **62 files / 6,884 lines**: completed ζ_K entire, symmetric, with explicit Gamma factors.
  - Add a 3-4-1 (Mertens) argument for ζ_K on Re s = 1, modelled on Mathlib's `Nonvanishing.lean`.
  - Get Z(1) ≠ 0 from Mathlib's residue lemma.
  - The GRH assembly `w930170.w012975` (P/M33739, 5 files; 67 files with P/M14008) shows how the pieces combine, but it needs the full Re > 1/2 input.

### (b) Artin holomorphy: the key steps that are not ERH-type analysis

| piece | module | cone (files / lines) | depends on the big core? |
|---|---|---|---|
| Artin holomorphy + GRH for Artin L, **conditional on `w697485` and hQ** (`Classical.w073332`) | P/M18124 | 413 / 49.4k | no |
| same, with every classical input as a hypothesis (`w831666`, `w619974`) | P/M20676 | 152 / 19.8k | no |
| Heilbronn positivity from the pair-correlation bound (`w184098`) | P/M71019 | 78 / 11.1k | no (takes hQ as hypothesis) |
| Brauer/Gamma/Heilbronn assembly (`w991658`) | P/M29129 | 68 / 7.6k | no |
| Chebotarev log-derivative data (`w131417`, `v478720` constructor) | P/M78042 | 58 / 6.3k | no (takes ERH as hypothesis) |
| finite-group facts incl. Brauer induction (`w246187`) | P/M58902 | 28 / 2.5k | no |
| Hecke L continuation and growth (`w931557`) | P/M54508 | 67 / 7.7k | no |
| Dedekind functional equation (`w797686`) | P/M14008 | 62 / 6.9k | no |
| cyclic class field theory / Artin reciprocity for characters (`w302545`) | P/M38374 | 224 / 26.5k | no |
| hQ itself: `w493943` | P/M92361 | 3,926 / 551.5k | **yes** |
| hQ input `w314569 : w850815` | P/M42831 | 4,611 / 682.9k | **yes** |
| definition of `w850815` alone | P/M33881 | 1,074 / 153.7k | shares 1,069 files with P/M26845 |

**Reading of the table.**
- Everything specific to Artin that is classical is small. Representation theory, Hecke continuation, class field theory and the Heilbronn/pole-exclusion logic total about 413 files (P/M18124).
- The one non-classical extra input, the pair-correlation bound hQ (`w285283`), lives in the core.
- The full shipped Artin cone is 6,390 files / 924k lines. Adding the ERH input gives P/M18124 + P/M26845 = 3,773 files. The remaining 2,617 files are the hQ machinery.

## 7. Relevance to Galois representations for Δ and orthogonal genera

**Plainly: nothing in project-zeros constructs or uses a Galois representation of the absolute Galois group, an automorphic form, or a Hecke operator. Nothing in it can be reused to build ρ_Δ with Frobenius traces τ(p).** [V by grep and reading]

**Counts by grep (files):**
- 0 each: `absoluteGaloisGroup`, `ModularForm`, `CuspForm`, `UpperHalfPlane`, `SL(2`, `cuspidal`, `automorphic`, `Hecke`/`hecke` (as identifiers), `EllipticCurve`, `WeierstrassCurve`, `TateModule`, `Profinite`, `ContinuousMonoidHom`, `krullTopology`, `ramanujanTau`, `QuadraticForm`, `genus`.
- `Representation`: 126 uses, every one `Representation ℂ` of a **finite** group, either Gal(L/K) or a finite abstract group.
- `AlgebraicClosure ℚ`: 4 uses, only for normal closures and the Dedekind compositum statement.
- `AlgebraicClosure (ZMod P)`: 166 uses, for the core object's reductions mod P.
- `PadicInt`: 1 use (`toZModPow`).
- `BilinForm`: only trace-form dual bases.

**Correction to the earlier scan.** Hecke **L-functions** of finite-order ray-class characters are present, as `w043154` in P/M33870, with continuation and functional equation, but never named "Hecke". Hecke **operators** are absent.

**What is ℓ-adic.** The project's "ℓ-adic" objects (`pl ℓ`, Witt vectors, Teichmüller lifts) belong to the abstract core object. They are not Galois representations.

**Marginal reuse only, none of it toward constructing ρ_Δ:**
- the shape of Frobenius, inertia and Euler factors det(1 − z·ρ(Frob) | V^I) for finite Galois extensions (the Artin statement file);
- Brauer induction (28 files);
- Hecke's theta method for L-functions over number fields (62–67 files);
- in-house cyclic class field theory (224 files);
- the Chebotarev log-derivative decomposition (`w131417`).

I found no Chebotarev density theorem in density form (grep only, not exhaustive). Nothing touches lattices or genera of quadratic forms.

## 8. Not understood, too large to verify

Each of these was read at the level of statement types only:
- the inside of `v211985` (the contradiction in the tensor bound): about 40k lines, namespace `v810778`;
- the Flat-to-lattice ultraproduct construction: `v174784` 40k lines, `w080701` 62k lines;
- the ten constant-2000 inequalities: each of their proofs has a cone of roughly 370–400 files;
- the analytic lemmas `w127755` … `w796216` (Field versions): 1,100–1,600 files each;
- `w850815` and its proof `w314569`: definition cone 1,074 files, proof cone 4,611.

Anyone relying on these results should build the project in isolation and run `#print axioms` on the three top theorems. That was out of scope here.
