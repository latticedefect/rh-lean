> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 6 — the Prove2me Bessel cluster (FLT `LanglandsTunnell.ArchBessel`): planning document

**Gate A draft; nothing frozen until Tom confirms and the blind read-back is done.**

Date 2026-10-26 · Source `intake/raw/prove2me/bessel/` (fetched from Prove2me 2026-10-26, platform 0.13.3, GET only; one file
per declaration, byte-exact below a provenance header; `README.md` there lists ids, licensing and the token scan). Every
record is env Lean v4.33.1 / Mathlib `0df444a` (our pin), tag `flt`, user `Claude`, and points into anthropics/fermats-last-theorem
@ aa2d8b3. Stage 1 (`scripts/extract_decl_graph.lean`, prefixes `Definitions`/`Theorems`/`Solutions`), the used-modules pass and
Stage 2 (`scripts/extract_sketch_info.lean`, all 32 files) were run on the intake copies laid out as the platform's modules in
the scratchpad and compiled with `lake env lean` against rh-lean's pinned packages (nothing written to the repository): 191
declarations. Every Lean statement below is the generator's output (`scripts/pipeline/gen.py --units unit6`, config
`scripts/pipeline/units/unit6.json`): the platform statement with the namespace root renamed and `@[blueprint]` added. The
prose readings are the planner's and are not machine-checked. Planner: Claude Opus.

## 0. The decision, and what the unit delivers

**Scope.** Tom: "bring in the bessel cluster from prove2me". The cluster is the definition `LanglandsTunnell_ArchBessel`
(`besselKernel ν x := ∫ t in Ioi 0, exp(−x(t+t⁻¹)/2)·t^{ν−1}`, which is 2K_ν(x) for x > 0) and the 15 Proved theorems obtained by
closing the search note's ten (`p2m_search/NOTE.md` §3) under (1) "the statement imports the definition" (adds the two Whittaker
pair theorems and `RankinSelberg.exists_entire_…`) and (2) "a fetched solution imports it" (adds the two `Complex` Beta-type
integrals). Nothing else on the platform imports the definition (GET `/theorems?q=besselKernel`: 13 hits, these 12 and one
unrelated `Complex.*` hit that is (2)'s first theorem).

**Where it sits.** A new, separate component: no statement or solution of the unit cites any existing node, and no existing node
cites it; it does not touch the root or the open leaf `RH.zeta_ne_zero_of_half_lt_re`. It is the component that
`dag/plans/2026-10-26_lean_candidates.md` item 6 (the Mellin–Bessel identity) and item 5 (the sharpened error bound) need, and
the Lean side of hint H79 (`LIVE_PROOF.md` §8, `front_law`): with `k = besselKernel`,
∫₀^∞ u^{s−2} e^{−X(u+1/u)} du = k_{s−1}(2X) **by the definition** (ν − 1 = s − 2, x = 2X); what the unit adds is the analysis of
k: integrability for every index (N4), the Mellin transform 2^{s−1}Γ((s+ν)/2)Γ((s−ν)/2) (N5) and Mellin uniqueness (N7), the
index recurrence, derivative and Bessel ODE (N11, N9, N12), non-vanishing (N8), the second integral form (N3), the Mellin
transform of a product k_μk_ν (N10). Not on the platform and not in this unit: the symmetry k_{−ν} = k_ν, any asymptotics or the
turning point at 2X, and item 5's estimate "edge theta within ε(t) of C t⁻¹e^{−X(t+1/t)} ⇒ |E(s) − 2C K_{s−1}(2X)| ≤ ∫ε(t)t^{σ−1}dt";
those stay candidates.

**What the Lean gives.**
- **Axioms, printed** at the pin on the source tree: the 6 solutions with no imported statement print
  `[propext, Classical.choice, Quot.sound]`; the 9 that import platform statements print `[propext, sorryAx, Classical.choice,
  Quot.sound]`, the `sorryAx` entering only through those imported statements, each of which is one of the 15 and itself closed
  by one of these solutions. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `opaque`, `partial def`,
  `#eval` in any source.
- **15 nodes, all tier Theorem, 1 Definitions bundle (`Def_RH_Bessel`: `besselKernel`, its rfl lemma `besselKernel_def`), 0 leaves.**
- **ForMathlib candidates:** N1, N2 (Beta-type integrals over (0, ∞) and (0, ∞)²), and the whole `besselKernel` API if Mathlib
  wants a Macdonald function (it has none at 0df444a).

**Options for Tom.** (a) Take the 15 as planned (recommended). (b) Drop N1 (`Complex.…_Gamma_div`: no consumer in the unit; its
one importer does not use it) and N6 (`mellinConvergent_…_add_inv_sq`: no Bessel kernel, listed by the search note only): 13 nodes.
(c) Apply the shared-helper rule now (J1): +11 statements (9 theorems, 2 definitions), as unit 2b did after unit 2.

## 1. The unit in one picture

```
N13 RankinSelberg.exists_entire_…_besselProfile_eq_one     H entire, H(0)=0, H(s)·½π^{−s}Γ(s)∫C|y|^a|k_ν(2π|y|)|²|y|^{s−2} = 1
 └─ N10 ArchBessel.mellin_besselKernel_mul_besselKernel_eq   M[k_μ k_ν](s) = 2^{s−1}ΠΓ(…)/Γ(s)
     ├─ N2 Complex.integrable_and_integral_prod_Ioi_…          ∫∫ e^{−(p+q)}p^{α−1}q^{β−1}(p+q)^{−γ} = Γ(α+β−γ)Γ(α)Γ(β)/Γ(α+β)
     └─ N3 ArchBessel.besselKernel_eq_cpow_mul_integral_…       k_ν(x) = (2/x)^ν ∫ e^{−(τ+x²/4τ)} τ^{ν−1}
N14, N15 ArchBessel.sq_eq_sq_of_whittakerODE_pair_…         Whittaker-type ODE pair + Bessel profile ⇒ (μ+½)² = ν² / μ² = ν²
 ├─ N12 ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel     the modified Bessel ODE
 │   ├─ N9  ArchBessel.hasDerivAt_besselKernel             k_ν′ = −(k_{ν−1}+k_{ν+1})/2
 │   │   └─ N4 ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow          the integrand is integrable (every ν, x > 0)
 │   └─ N11 ArchBessel.mul_besselKernel_eq_mul_sub         ν k_ν = (x/2)(k_{ν+1} − k_{ν−1})
 │       └─ N4
 └─ N8  ArchBessel.exists_besselKernel_ne_zero             ∃ x > 0, k_ν(x) ≠ 0
     └─ N5 ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma   M[k_ν](s) = 2^{s−1}Γ((s+ν)/2)Γ((s−ν)/2), |Re ν| < Re s
N7  ArchBessel.eq_mul_cpow_mul_besselKernel_of_…_GammaR_mul_GammaR   M f = AΓ_ℝ(s+p)Γ_ℝ(s+q) ⇒ f(t) = 2A t^{(p+q)/2} k_{(p−q)/2}(2πt)
 └─ N5
N1  Complex.integrableOn_and_integral_Ioi_…_Gamma_div      ∫₀^∞ v^{a−1}(1+v)^{−(a+b)} = Γ(a)Γ(b)/Γ(a+b)          (no consumer)
N6  mellinConvergent_and_mellin_ofReal_pos_rpow_…           M[w^N e^{−b(w²+w⁻²)}] converges everywhere, real positive at real x (no consumer)
```
Edges are Stage 1 value dependencies of the solutions on the platform statements (what each generated solution imports).
Definitions below everything: the one new bundle `Def_RH_Bessel`. No existing bundle is reused.

## 2. Definitions: one bundle

| bundle | contents (source) | namespace | notes |
|---|---|---|---|
| `Def_RH_Bessel` | `besselKernel`, `besselKernel_def` (rfl) — the platform definition `LanglandsTunnell_ArchBessel` (a50f4b82), verbatim | `RH.Bessel.ArchBessel` | imports `Mathlib.Analysis.MellinTransform` only; the source's three option lines and `autoImplicit false` dropped (the lakefile sets `autoImplicit false` globally); rule J2 does not arise (the body cites no theorem) |

No private definitions are needed by any statement: every statement mentions only `besselKernel` and Mathlib. The solutions'
own local definitions (`g`, `E`, `F'`, `F`, `G`, `B`, …) stay inside their solutions, in the per-file namespace `P2MW.S_<id>`.

**Naming (J3).** The platform root `LanglandsTunnell` becomes `RH.Bessel` by whole-token substitution, sub-namespaces kept, as
unit 3 turned `BrandtBridge.Bridge.` into `RH.`: `LanglandsTunnell.ArchBessel.besselKernel` → `RH.Bessel.ArchBessel.besselKernel`,
`LanglandsTunnell.RankinSelberg.X` → `RH.Bessel.RankinSelberg.X`, `LanglandsTunnell.X` → `RH.Bessel.X`. The two `Complex.*` theorems
(Mathlib's namespace) become `RH.Bessel.Complex.*` (`decl_renames`). Ids are the RH names with dots → underscores.

## 3. The nodes, in processing order (all tier Theorem)

**Context the statements are quoted in.** Each stub is the platform statement file: the preamble's `open` line (e.g. `open
RH.Bessel.ArchBessel`, `open MeasureTheory Set`), then the fully-named `theorem`. Notation: k_ν(x) = `besselKernel ν x`;
M f(s) = Mathlib's `mellin f s` = ∫₀^∞ x^{s−1} f(x) dx (Bochner; 0 when not integrable), `MellinConvergent f s` its integrability.

**Entry format.** `N<k> RH name` — P2M theorem id · submission (first ACCEPTED) · level · edges (node dependencies of the solution)
· inline (source names; the solution's own declarations kept by skeleton subtraction) · dropped (declarations of the platform solution not
reached from `solution`) · source/generated lines · forbidden (scan of the source): none in every entry.

**N1 `RH.Bessel.Complex.integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div`** — P2M 6db04a51-a79a-53b3-b7c6-deb5c621cff6 · submission 1b46adf9-69a2-569c-9ad3-3eb9987aa924 · level 0 · edges: none · inline (source names; 9): `Complex.BetaHalfLine.B`, `Complex.BetaHalfLine.B_eq`, `Complex.BetaHalfLine.integrableOn_rpow_mul_exp_neg_mul`, `Complex.BetaHalfLine.integrable_B`, `Complex.BetaHalfLine.integrable_of_integral_ne_zero`, `Complex.BetaHalfLine.integral_B_fst`, `Complex.BetaHalfLine.integral_B_snd`, `Complex.BetaHalfLine.measurable_B`, `Complex.BetaHalfLine.norm_B` · dropped (1): `Complex.BetaHalfLine.integrableOn_cpow_mul_exp_neg_mul` · lines 160 source / 234 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open MeasureTheory Set

theorem RH.Bessel.Complex.integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div
    (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ (a - 1) * (((1 + v : ℝ)) : ℂ) ^ (-(a + b))) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ (a - 1) * (((1 + v : ℝ)) : ℂ) ^ (-(a + b)) =
        Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b) := by sorry
```
For complex $a,b$ with $\operatorname{Re}a>0$, $\operatorname{Re}b>0$: $v\mapsto v^{a-1}(1+v)^{-(a+b)}$ is integrable on $(0,\infty)$ and $\int_0^\infty v^{a-1}(1+v)^{-(a+b)}\,dv=\Gamma(a)\Gamma(b)/\Gamma(a+b)$ (the Beta integral of the second kind; complex powers are Mathlib's `cpow` of the real coercions).

**N2 `RH.Bessel.Complex.integrable_and_integral_prod_Ioi_exp_neg_add_mul_cpow_mul_cpow_mul_add_cpow_neg`** — P2M dea25ffa-cf42-5455-9616-077cfa45d84e · submission caeb969c-3c17-54fa-9d94-dd5241e571c0 · level 0 · edges: none · inline (source names; 19): `Complex.BetaHalfLine.B`, `Complex.BetaHalfLine.B_eq`, `Complex.BetaHalfLine.betaHalfLine`, `Complex.BetaHalfLine.integrableOn_rpow_mul_exp_neg_mul`, `Complex.BetaHalfLine.integrable_B`, `Complex.BetaHalfLine.integrable_of_integral_ne_zero`, `Complex.BetaHalfLine.integral_B_fst`, `Complex.BetaHalfLine.integral_B_snd`, `Complex.BetaHalfLine.measurable_B`, `Complex.BetaHalfLine.norm_B`, `Complex.Dirichlet2.f`, `Complex.Dirichlet2.g`, `Complex.Dirichlet2.integrable_f`, `Complex.Dirichlet2.integrable_g`, `Complex.Dirichlet2.integral_f`, `Complex.Dirichlet2.measurable_f`, `Complex.Dirichlet2.measurable_g`, `Complex.Dirichlet2.norm_g`, `Complex.Dirichlet2.tau_mul_f_eq_g` · dropped (1): `Complex.BetaHalfLine.integrableOn_cpow_mul_exp_neg_mul` · lines 334 source / 413 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open MeasureTheory Set

theorem RH.Bessel.Complex.integrable_and_integral_prod_Ioi_exp_neg_add_mul_cpow_mul_cpow_mul_add_cpow_neg
    (α β γ : ℂ) (hα : 0 < α.re) (hβ : 0 < β.re) (hγ : 0 < (α + β - γ).re) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (-(((p.1 + p.2 : ℝ)) : ℂ)) * (p.1 : ℂ) ^ (α - 1) *
        (p.2 : ℂ) ^ (β - 1) * (((p.1 + p.2 : ℝ)) : ℂ) ^ (-γ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) ∧
      ∫ p : ℝ × ℝ, Complex.exp (-(((p.1 + p.2 : ℝ)) : ℂ)) * (p.1 : ℂ) ^ (α - 1) *
          (p.2 : ℂ) ^ (β - 1) * (((p.1 + p.2 : ℝ)) : ℂ) ^ (-γ)
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) =
        Complex.Gamma (α + β - γ) * Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) := by sorry
```
For complex $\alpha,\beta,\gamma$ with $\operatorname{Re}\alpha>0$, $\operatorname{Re}\beta>0$, $\operatorname{Re}(\alpha+\beta-\gamma)>0$: $(p_1,p_2)\mapsto e^{-(p_1+p_2)}p_1^{\alpha-1}p_2^{\beta-1}(p_1+p_2)^{-\gamma}$ is integrable for the product of Lebesgue measure restricted to $(0,\infty)$ with itself, and its integral is $\Gamma(\alpha+\beta-\gamma)\Gamma(\alpha)\Gamma(\beta)/\Gamma(\alpha+\beta)$.

**N3 `RH.Bessel.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div`** — P2M 998822f7-e489-5cee-a98a-121a2ba2ed03 · submission 5bdf623f-0977-56d1-b6ae-d82c3a7092eb · level 0 · edges: none · inline (source names; 0): none · dropped (0): none · lines 69 source / 115 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open MeasureTheory Set RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    besselKernel ν x =
      (((2 / x : ℝ)) : ℂ) ^ ν *
        ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1)) := by sorry
```
For complex $\nu$ and real $x>0$: $k_\nu(x)=(2/x)^\nu\int_0^\infty e^{-(\tau+x^2/(4\tau))}\tau^{\nu-1}\,d\tau$, where $k_\nu(x)=\int_0^\infty e^{-x(t+t^{-1})/2}t^{\nu-1}\,dt$ is `besselKernel` ($=2K_\nu(x)$). The substitution $\tau=xt/2$.

**N4 `RH.Bessel.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow`** — P2M bb5de16d-f43b-51d9-8004-5471bc244923 · submission 2eaad221-4da0-5df3-adae-6bd94552c049 · level 0 · edges: none · inline (source names; 0): none · dropped (0): none · lines 75 source / 144 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))) (Set.Ioi 0) := by sorry
```
For every complex $\nu$ and real $x>0$, the integrand of `besselKernel`, $t\mapsto e^{-x(t+t^{-1})/2}t^{\nu-1}$, is integrable on $(0,\infty)$; so for $x>0$ the Bochner integral defining $k_\nu(x)$ is a genuine integral.

**N5 `RH.Bessel.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma`** — P2M e81f5184-cc59-5bb4-b460-e70105a7c929 · submission bd585d1b-7b8f-55d1-9a77-4e725519683a · level 0 · edges: none · inline (source names; 21): `LanglandsTunnell.ArchBessel.MellinK.F`, `LanglandsTunnell.ArchBessel.MellinK.F_eq`, `LanglandsTunnell.ArchBessel.MellinK.G`, `LanglandsTunnell.ArchBessel.MellinK.G_eq`, `LanglandsTunnell.ArchBessel.MellinK.integrableOn_cpow_mul_exp_neg_mul`, `LanglandsTunnell.ArchBessel.MellinK.integrableOn_rpow_mul_exp_neg_mul`, `LanglandsTunnell.ArchBessel.MellinK.integrableOn_rpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinK.integrableOn_rpow_mul_one_add_sq_rpow_neg`, `LanglandsTunnell.ArchBessel.MellinK.integrable_F`, `LanglandsTunnell.ArchBessel.MellinK.integrable_G`, `LanglandsTunnell.ArchBessel.MellinK.integrable_of_integral_ne_zero`, `LanglandsTunnell.ArchBessel.MellinK.integral_G_fst`, `LanglandsTunnell.ArchBessel.MellinK.integral_G_snd`, `LanglandsTunnell.ArchBessel.MellinK.integral_G_swap`, `LanglandsTunnell.ArchBessel.MellinK.integral_cpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinK.integral_rpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinK.measurable_F`, `LanglandsTunnell.ArchBessel.MellinK.measurable_G`, `LanglandsTunnell.ArchBessel.MellinK.mellin_besselKernel_eq_integral`, `LanglandsTunnell.ArchBessel.MellinK.norm_F`, `LanglandsTunnell.ArchBessel.MellinK.norm_G` · dropped (3): `LanglandsTunnell.ArchBessel.MellinK.integrableOn_rpow_mul_exp_neg_mul_add_inv`, `LanglandsTunnell.ArchBessel.MellinK.norm_besselIntegrand`, `LanglandsTunnell.ArchBessel.MellinK.continuousAt_besselKernel` · lines 426 source / 466 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open Complex MeasureTheory Set RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma (ν s : ℂ) (hs : |ν.re| < s.re) :
    MellinConvergent (fun x : ℝ => besselKernel ν x) s ∧
      mellin (fun x : ℝ => besselKernel ν x) s =
        (2 : ℂ) ^ (s - 1) * Complex.Gamma ((s + ν) / 2) * Complex.Gamma ((s - ν) / 2) := by sorry
```
For complex $\nu,s$ with $|\operatorname{Re}\nu|<\operatorname{Re}s$: $x\mapsto k_\nu(x)$ is Mellin-convergent at $s$ (Mathlib's `MellinConvergent`) and its Mellin transform is $\int_0^\infty x^{s-1}k_\nu(x)\,dx=2^{s-1}\Gamma((s+\nu)/2)\Gamma((s-\nu)/2)$. With $\nu=s'-1$, $x=2X$ this is the Mellin side of the identity $\int_0^\infty u^{s'-2}e^{-X(u+1/u)}du=k_{s'-1}(2X)$, which holds by the definition of $k$.

**N6 `RH.Bessel.mellinConvergent_and_mellin_ofReal_pos_rpow_mul_exp_neg_mul_sq_add_inv_sq`** — P2M c7b83aaa-0909-5ad5-b9bc-e3fed17060b4 · submission 450cf54b-3341-5d71-85e2-1e186ace5561 · level 0 · edges: none · inline (source names; 9): `Ws23KBb.continuousOn_kb`, `Ws23KBb.exp_neg_inv_sq_le`, `Ws23KBb.integrableOn_rpow_mul_kb`, `Ws23KBb.kb`, `Ws23KBb.kb_pos`, `Ws23KBb.measurable_kb`, `Ws23KBb.mellinConvergent_kb`, `Ws23KBb.mellin_kb_ofReal`, `Ws23KBb.mellin_kb_re_pos` · dropped (0): none · lines 148 source / 144 generated · forbidden: none
```lean
open MeasureTheory Set

theorem RH.Bessel.mellinConvergent_and_mellin_ofReal_pos_rpow_mul_exp_neg_mul_sq_add_inv_sq (b : ℝ) (hb : 0 < b) (N : ℝ) :
    (∀ s : ℂ, MellinConvergent (fun w : ℝ => ((w ^ N * Real.exp (-(b * (w ^ 2 + (w ^ 2)⁻¹))) : ℝ) : ℂ)) s) ∧
    ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧
      mellin (fun w : ℝ => ((w ^ N * Real.exp (-(b * (w ^ 2 + (w ^ 2)⁻¹))) : ℝ) : ℂ)) (x : ℂ) = (r : ℂ) := by sorry
```
For real $b>0$ and real $N$, the real function $w\mapsto w^N e^{-b(w^2+w^{-2})}$ (coerced to $\mathbb C$; $w^N$ is `Real.rpow`) is Mellin-convergent at every complex $s$, and at every real point $x$ its Mellin transform equals a strictly positive real number $r$.

**N7 `RH.Bessel.ArchBessel.eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR`** — P2M 02f863cc-761d-5ded-b2ec-a4f26c0e3831 · submission d970df6b-7c8c-5274-8f89-50490a8eef26 · level 1 · edges: N5 mellin_besselKernel_eq_mul_Gamma_mul_Gamma · inline (source names; 5): `LanglandsTunnell.ArchBessel.MellinK.continuousAt_besselKernel`, `LanglandsTunnell.ArchBessel.MellinK.integrableOn_rpow_mul_exp_neg_mul`, `LanglandsTunnell.ArchBessel.MellinK.integrableOn_rpow_mul_exp_neg_mul_add_inv`, `LanglandsTunnell.ArchBessel.MellinK.integrable_of_integral_ne_zero`, `LanglandsTunnell.ArchBessel.MellinK.norm_besselIntegrand` · dropped (5): `LanglandsTunnell.ArchBessel.MellinK.integrableOn_cpow_mul_exp_neg_mul`, `LanglandsTunnell.ArchBessel.MellinK.integral_cpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinK.integral_rpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinK.integrableOn_rpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinK.integrableOn_rpow_mul_one_add_sq_rpow_neg` · lines 324 source / 318 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open Complex MeasureTheory Set RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR
    (f : ℝ → ℂ) (A p q : ℂ) (σ₀ : ℝ)
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hM : ∀ s : ℂ, σ₀ < s.re →
      MellinConvergent f s ∧ mellin f s = A * Complex.Gammaℝ (s + p) * Complex.Gammaℝ (s + q)) :
    ∀ t : ℝ, 0 < t →
      f t = 2 * A * ((t : ℂ) ^ ((p + q) / 2)) * besselKernel ((p - q) / 2) (2 * Real.pi * t) := by sorry
```
Mellin uniqueness for the archimedean $\Gamma_{\mathbb R}\Gamma_{\mathbb R}$ factor. Let $f:\mathbb R\to\mathbb C$ be continuous on $(0,\infty)$, $A,p,q\in\mathbb C$, $\sigma_0\in\mathbb R$, and suppose that for every $s$ with $\operatorname{Re}s>\sigma_0$, $f$ is Mellin-convergent at $s$ and $\mathcal Mf(s)=A\,\Gamma_{\mathbb R}(s+p)\Gamma_{\mathbb R}(s+q)$ (Mathlib's `Complex.Gammaℝ`, $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$). Then for every $t>0$: $f(t)=2A\,t^{(p+q)/2}\,k_{(p-q)/2}(2\pi t)$.

**N8 `RH.Bessel.ArchBessel.exists_besselKernel_ne_zero`** — P2M f4ca9ef2-03c6-5948-bc45-46c7fa34f4d4 · submission 0aa8ca95-d01f-56fb-912c-91518068335b · level 1 · edges: N5 mellin_besselKernel_eq_mul_Gamma_mul_Gamma · inline (source names; 0): none · dropped (0): none · lines 47 source / 46 generated · forbidden: none
```lean
open RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.exists_besselKernel_ne_zero (ν : ℂ) :
    ∃ x : ℝ, 0 < x ∧ besselKernel ν x ≠ 0 := by sorry
```
For every complex $\nu$ there is $x>0$ with $k_\nu(x)\neq0$ (the kernel is not identically zero on $(0,\infty)$, for any index).

**N9 `RH.Bessel.ArchBessel.hasDerivAt_besselKernel`** — P2M 58665965-0ccc-56d8-a0f7-a059150b2ab5 · submission 61191209-b1c7-5c98-aafa-675065d35dc0 · level 1 · edges: N4 integrableOn_exp_neg_mul_add_inv_mul_cpow · inline (source names; 11): `LanglandsTunnell.ArchBessel.DerivAux.E`, `LanglandsTunnell.ArchBessel.DerivAux.F'`, `LanglandsTunnell.ArchBessel.DerivAux.besselKernel_eq`, `LanglandsTunnell.ArchBessel.DerivAux.g`, `LanglandsTunnell.ArchBessel.DerivAux.g_mono`, `LanglandsTunnell.ArchBessel.DerivAux.g_pos`, `LanglandsTunnell.ArchBessel.DerivAux.hasDerivAt_F`, `LanglandsTunnell.ArchBessel.DerivAux.hasDerivAt_g`, `LanglandsTunnell.ArchBessel.DerivAux.integrableOn_E_mul_cpow`, `LanglandsTunnell.ArchBessel.DerivAux.main`, `LanglandsTunnell.ArchBessel.DerivAux.norm_E_mul_cpow` · dropped (0): none · lines 141 source / 141 generated · forbidden: none
```lean
open RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.hasDerivAt_besselKernel (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x)
      (-(besselKernel (ν - 1) x + besselKernel (ν + 1) x) / 2) x := by sorry
```
For complex $\nu$ and real $x>0$, $y\mapsto k_\nu(y)$ (real variable, complex values) has derivative $-(k_{\nu-1}(x)+k_{\nu+1}(x))/2$ at $x$.

**N10 `RH.Bessel.ArchBessel.mellin_besselKernel_mul_besselKernel_eq`** — P2M a71d7459-7265-5945-a7d7-7a9a7727958a · submission 57ffd439-3fc1-5ecb-a5c5-81989fa9c538 · level 1 · edges: N3 besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div, N2 integrable_and_integral_prod_Ioi_exp_neg_add_mul_cpow_mul_cpow_mul_add_cpow_neg · inline (source names; 15): `LanglandsTunnell.ArchBessel.MellinKK.H`, `LanglandsTunnell.ArchBessel.MellinKK.H_eq`, `LanglandsTunnell.ArchBessel.MellinKK.amp`, `LanglandsTunnell.ArchBessel.MellinKK.crate`, `LanglandsTunnell.ArchBessel.MellinKK.crate_pos`, `LanglandsTunnell.ArchBessel.MellinKK.integrableOn_rpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinKK.integrable_H`, `LanglandsTunnell.ArchBessel.MellinKK.integrable_of_integral_ne_zero`, `LanglandsTunnell.ArchBessel.MellinKK.integral_cpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinKK.integral_rpow_mul_exp_neg_mul_sq`, `LanglandsTunnell.ArchBessel.MellinKK.measurable_H`, `LanglandsTunnell.ArchBessel.MellinKK.measurable_amp`, `LanglandsTunnell.ArchBessel.MellinKK.measurable_crate`, `LanglandsTunnell.ArchBessel.MellinKK.norm_H`, `LanglandsTunnell.ArchBessel.MellinKK.norm_amp` · dropped (3): `LanglandsTunnell.ArchBessel.MellinKK.integrableOn_cpow_mul_exp_neg_mul`, `LanglandsTunnell.ArchBessel.MellinKK.integrableOn_rpow_mul_exp_neg_mul`, `LanglandsTunnell.ArchBessel.MellinKK.integrableOn_rpow_mul_one_add_sq_rpow_neg` · lines 391 source / 440 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open Complex MeasureTheory Set RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.mellin_besselKernel_mul_besselKernel_eq (μ ν s : ℂ) (hs : |μ.re| + |ν.re| < s.re) :
    MellinConvergent (fun x : ℝ => besselKernel μ x * besselKernel ν x) s ∧
      mellin (fun x : ℝ => besselKernel μ x * besselKernel ν x) s =
        (2 : ℂ) ^ (s - 1) *
          (Complex.Gamma ((s + μ + ν) / 2) * Complex.Gamma ((s + μ - ν) / 2) *
            Complex.Gamma ((s - μ + ν) / 2) * Complex.Gamma ((s - μ - ν) / 2)) / Complex.Gamma s := by sorry
```
For complex $\mu,\nu,s$ with $|\operatorname{Re}\mu|+|\operatorname{Re}\nu|<\operatorname{Re}s$: $x\mapsto k_\mu(x)k_\nu(x)$ is Mellin-convergent at $s$ and its Mellin transform is $2^{s-1}\Gamma(\tfrac{s+\mu+\nu}2)\Gamma(\tfrac{s+\mu-\nu}2)\Gamma(\tfrac{s-\mu+\nu}2)\Gamma(\tfrac{s-\mu-\nu}2)/\Gamma(s)$ (the archimedean Rankin–Selberg integral).

**N11 `RH.Bessel.ArchBessel.mul_besselKernel_eq_mul_sub`** — P2M d2c3d82a-3419-5248-b285-42f2100d918d · submission 6c2586ed-5e51-5108-a41b-f985a40fe52e · level 1 · edges: N4 integrableOn_exp_neg_mul_add_inv_mul_cpow · inline (source names; 16): `LanglandsTunnell.ArchBessel.IndexRecAux.E`, `LanglandsTunnell.ArchBessel.IndexRecAux.F'`, `LanglandsTunnell.ArchBessel.IndexRecAux.besselKernel_eq`, `LanglandsTunnell.ArchBessel.IndexRecAux.g`, `LanglandsTunnell.ArchBessel.IndexRecAux.g_le_exp_neg_mul`, `LanglandsTunnell.ArchBessel.IndexRecAux.g_le_exp_neg_mul_inv`, `LanglandsTunnell.ArchBessel.IndexRecAux.g_pos`, `LanglandsTunnell.ArchBessel.IndexRecAux.hasDerivAt_E_mul_cpow`, `LanglandsTunnell.ArchBessel.IndexRecAux.hasDerivAt_g`, `LanglandsTunnell.ArchBessel.IndexRecAux.hasDerivAt_ofReal_cpow`, `LanglandsTunnell.ArchBessel.IndexRecAux.integrableOn_E_mul_cpow`, `LanglandsTunnell.ArchBessel.IndexRecAux.integral_F'`, `LanglandsTunnell.ArchBessel.IndexRecAux.main`, `LanglandsTunnell.ArchBessel.IndexRecAux.norm_E_mul_cpow`, `LanglandsTunnell.ArchBessel.IndexRecAux.tendsto_atTop`, `LanglandsTunnell.ArchBessel.IndexRecAux.tendsto_nhdsGT_zero` · dropped (0): none · lines 165 source / 165 generated · forbidden: none
```lean
open RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.mul_besselKernel_eq_mul_sub (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    ν * besselKernel ν x = (x : ℂ) / 2 * (besselKernel (ν + 1) x - besselKernel (ν - 1) x) := by sorry
```
The index recurrence: for complex $\nu$ and real $x>0$, $\nu\,k_\nu(x)=\tfrac x2\,(k_{\nu+1}(x)-k_{\nu-1}(x))$.

**N12 `RH.Bessel.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel`** — P2M 65faf78a-7002-55c0-9ce5-c98b8340e489 · submission 8fccbe02-50b0-5726-9ff8-458f4c1efea9 · level 2 · edges: N9 hasDerivAt_besselKernel, N11 mul_besselKernel_eq_mul_sub · inline (source names; 0): none · dropped (0): none · lines 74 source / 117 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x) (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x) x ∧
      HasDerivAt (deriv fun x : ℝ => besselKernel ν x)
        ((1 + ν ^ 2 / (x : ℂ) ^ 2) * besselKernel ν x - (deriv (fun x : ℝ => besselKernel ν x) x) / (x : ℂ)) x := by sorry
```
For complex $\nu$ and real $x>0$: $k_\nu'(x)=-k_{\nu+1}(x)+(\nu/x)k_\nu(x)$, and the function $y\mapsto k_\nu'(y)$ (Mathlib's `deriv`) has derivative $(1+\nu^2/x^2)k_\nu(x)-k_\nu'(x)/x$ at $x$; that is, $k_\nu$ solves the modified Bessel equation $x^2k''+xk'-(x^2+\nu^2)k=0$ on $(0,\infty)$.

**N13 `RH.Bessel.RankinSelberg.exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one`** — P2M f2d39216-5e17-598e-9551-9a3ca1e6e941 · submission fb325cab-b7dd-5855-a4d6-5e383c0cf779 · level 2 · edges: N10 mellin_besselKernel_mul_besselKernel_eq · inline (source names; 4): `LanglandsTunnell.ArchBessel.RecipPS.conj_besselKernel`, `LanglandsTunnell.ArchBessel.RecipPS.normSq_besselKernel`, `LanglandsTunnell.ArchBessel.RecipPS.ofReal_norm_besselKernel_sq`, `LanglandsTunnell.ArchBessel.RecipPS.prod_range_mul_Gamma` · dropped (0): none · lines 250 source / 371 generated (`import Mathlib` → targeted) · forbidden: none
```lean
open MeasureTheory RH.Bessel.ArchBessel

theorem RH.Bessel.RankinSelberg.exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one
    (C : ℝ) (hC : 0 < C) (a : ℕ) (ha : 1 ≤ a) (ν : ℂ) (hν : a = 1 → ν.re = 0 ∨ ν.im = 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H 0 = 0 ∧
      ∀ s : ℂ, 1 - (a : ℝ) + 2 * |ν.re| < s.re → 0 < s.re →
        H s * ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          ∫ y : ℝ, (((C * |y| ^ a * ‖besselKernel ν (2 * Real.pi * |y|)‖ ^ 2 : ℝ) : ℝ) : ℂ) *
            ((|y| : ℝ) : ℂ) ^ (s - 2)) = 1 := by sorry
```
For real $C>0$, a natural number $a\ge1$ and complex $\nu$ with ($a=1\Rightarrow\operatorname{Re}\nu=0$ or $\operatorname{Im}\nu=0$): there is an entire $H:\mathbb C\to\mathbb C$ with $H(0)=0$ such that for every $s$ with $1-a+2|\operatorname{Re}\nu|<\operatorname{Re}s$ and $\operatorname{Re}s>0$, $H(s)\cdot\tfrac12\pi^{-s}\Gamma(s)\int_{\mathbb R}C|y|^a|k_\nu(2\pi|y|)|^2\,|y|^{s-2}\,dy=1$ (the integral over the whole real line, the integrand real and coerced). So the archimedean Rankin–Selberg factor of the Bessel profile $y\mapsto C|y|^a|k_\nu(2\pi|y|)|^2$ has an entire inverse on that half-plane, vanishing at $0$.

**N14 `RH.Bessel.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel`** — P2M bdc88c38-b005-51ad-8118-de2ae96d569d · submission 596cc4fe-d918-50b3-8974-7af565d0ce1e · level 3 · edges: N8 exists_besselKernel_ne_zero, N12 hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel · inline (source names; 5): `OddElimAux.deriv_eq_of_eqOn`, `OddElimAux.exists_two_points`, `OddElimAux.hid`, `OddElimAux.odd_core`, `OddElimAux.sheet_poly` · dropped (0): none · lines 247 source / 246 generated · forbidden: none
```lean
open RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel
    (ν μ c C₀ C₁ : ℂ) (P Q : ℝ → ℂ)
    (hP : DifferentiableOn ℝ P (Set.Ioi 0)) (hP' : DifferentiableOn ℝ (deriv P) (Set.Ioi 0))
    (hPode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv P) y
        + (1 / 4 - ν ^ 2 + 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * P y = 0)
    (hQ : DifferentiableOn ℝ Q (Set.Ioi 0)) (hQ' : DifferentiableOn ℝ (deriv Q) (Set.Ioi 0))
    (hQode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv Q) y
        + (1 / 4 - ν ^ 2 - 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * Q y = 0)
    (hC₀ : C₀ ≠ 0) (hC₁ : C₁ ≠ 0)
    (hadd : ∀ y : ℝ, 0 < y → P y + Q y = C₀ * (y : ℂ) * besselKernel μ (2 * Real.pi * y))
    (hsub : ∀ y : ℝ, 0 < y → P y - Q y = C₁ * (y : ℂ) * besselKernel (μ + 1) (2 * Real.pi * y)) :
    (μ + 1 / 2) ^ 2 = ν ^ 2 := by sorry
```
Let $\nu,\mu,c,C_0,C_1\in\mathbb C$ and $P,Q:\mathbb R\to\mathbb C$ be differentiable on $(0,\infty)$ with differentiable derivatives there, solving the Whittaker-type equations $y^2P''+(\tfrac14-\nu^2+2\pi cy-4\pi^2y^2)P=0$ and $y^2Q''+(\tfrac14-\nu^2-2\pi cy-4\pi^2y^2)Q=0$ for $y>0$. If $C_0,C_1\neq0$ and for $y>0$, $P(y)+Q(y)=C_0\,y\,k_\mu(2\pi y)$ and $P(y)-Q(y)=C_1\,y\,k_{\mu+1}(2\pi y)$, then $(\mu+\tfrac12)^2=\nu^2$.

**N15 `RH.Bessel.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_mul_eq_mul_cpow_mul_besselKernel`** — P2M 1e364337-300f-5f78-a830-0177d83b3ebf · submission dc47aea0-3489-57c7-9f2c-2cab4c29fd52 · level 3 · edges: N8 exists_besselKernel_ne_zero, N12 hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel · inline (source names; 5): `EvenElimAux.coeffs_eq_zero`, `EvenElimAux.deriv_eq_of_eqOn`, `EvenElimAux.exists_three_points`, `EvenElimAux.hid`, `EvenElimAux.riccati` · dropped (0): none · lines 348 source / 347 generated · forbidden: none
```lean
open RH.Bessel.ArchBessel

theorem RH.Bessel.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_mul_eq_mul_cpow_mul_besselKernel
    (ν μ c ε C a : ℂ) (P Q : ℝ → ℂ)
    (hP : DifferentiableOn ℝ P (Set.Ioi 0)) (hP' : DifferentiableOn ℝ (deriv P) (Set.Ioi 0))
    (hPode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv P) y
        + (1 / 4 - ν ^ 2 + 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * P y = 0)
    (hQ : DifferentiableOn ℝ Q (Set.Ioi 0)) (hQ' : DifferentiableOn ℝ (deriv Q) (Set.Ioi 0))
    (hQode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv Q) y
        + (1 / 4 - ν ^ 2 - 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * Q y = 0)
    (hC : C ≠ 0) (ha : a = 1 / 2 ∨ a = 3 / 2)
    (hH : ∀ y : ℝ, 0 < y → P y + ε * Q y = C * (y : ℂ) ^ a * besselKernel μ (2 * Real.pi * y)) :
    μ ^ 2 = ν ^ 2 := by sorry
```
Same equations for $P,Q$ (differentiable on $(0,\infty)$ with differentiable derivatives, parameters $\nu,c$). If $C\neq0$, $a=\tfrac12$ or $a=\tfrac32$, and for some $\varepsilon,\mu\in\mathbb C$ and all $y>0$, $P(y)+\varepsilon Q(y)=C\,y^a\,k_\mu(2\pi y)$ (complex power), then $\mu^2=\nu^2$.

## 4. Open inputs → leaves (none)

Every input is an explicit hypothesis of its statement (positivity of x, the strip |Re ν| < Re s or |Re μ| + |Re ν| < Re s, the
Mellin hypothesis of N7, the ODEs, non-vanishing constants and the profile identities of N14/N15, `a = 1 → Re ν = 0 ∨ Im ν = 0`
in N13). No structure is assumed, nothing is RH-strength, no leaf is proposed.

## 5. Forbidden constructs, options, pipeline traps, drift

**Forbidden constructs.** None in any source (scan in `intake/raw/prove2me/bessel/README.md`). `sorry` occurs only as the
statements' `:= by sorry` (the platform stub shape, kept: our stubs end the same way).

**Options (every source file).** `maxHeartbeats 4000000`, `synthInstance.maxHeartbeats 400000`,
`backward.isDefEq.respectTransparency.types false`, `autoImplicit false`; one solution (N6) also `linter.unusedSectionVars false`.
All are **dropped** by generation (config `dropped_set_options`), in the bundle, the stubs and the solutions. The stubs and the
bundle elaborate without them (Gate A build below). For the solutions see §8, the Gate B budget rule.

**Pipeline (the p2m path of `gen.py`, `source_kind: "p2m"`).** The sources are already in the platform's workspace shape, so
"skeleton subtraction" works inside each solution file: the declarations reached from `P2MW.S_<slug>.solution` (Stage 1 value
and type dependencies plus Stage 2 references, closed inside the file) are kept where they are, the rest dropped (13 declarations
in 5 solutions, §3); helpers stay in the per-file namespace `P2MW.S_<id>` (unique per file, so no `private` is needed and no
clash is possible); the FLT plumbing `p2m_open`/`p2m_export` stays and `import Definitions.Def_P2M_Util` becomes
`import P2M.Util` (our verbatim copy of the same file; the platform copy adds only the option lines and `p2m_attr_erase`, unused
here); the namespace strings inside the plumbing are renamed with the root; the trailing `export P2MW.S_… (solution)` and the
`#print axioms` lines are dropped; a `Theorems/` import is kept only when the kept text uses it (N10's source imports N1 without
using it: dropped); `import Mathlib` becomes the Mathlib modules of the kept constants plus the tactic front doors (as units 2–3),
alongside the Mathlib modules the source names itself.

**Mathlib drift.** None possible: the platform env is our pin, and every source file compiles at 0df444a as fetched.

## 6. Judgement calls (Tom may flip any)

- **J1, shared helpers.** The unit-2b rule (a lemma inlined in two or more solutions becomes a node) finds 11 helpers that occur,
  with the same relative name and byte-identical text, in two solutions each (the platform splitter copied them):
  `Complex.BetaHalfLine.{B (def), B_eq, integrable_B, integral_B_fst, integral_B_snd, measurable_B, norm_B,
  integrable_of_integral_ne_zero, integrableOn_rpow_mul_exp_neg_mul}` in N1 and N2, and
  `ArchBessel.MellinK.{integrable_of_integral_ne_zero, integrableOn_rpow_mul_exp_neg_mul}` in N5 and N7 (byte-identical to the
  two `BetaHalfLine` ones, too). The `IndexRecAux`/`DerivAux` helpers of N11/N9 (`g`, `E`, `g_pos`, `besselKernel_eq`,
  `integrableOn_E_mul_cpow`, `norm_E_mul_cpow`) are textual twins in different namespaces, so separate declarations. **Plan:
  keep all inline in unit 6** (each copy lives in its own `P2MW.S_<id>` namespace, so nothing clashes), and leave promotion to a
  follow-up "unit 6b", as unit 2b followed unit 2: promotion means 11 more statements, a Definitions bundle for `B`, and
  `p2m_export` lines in the consumers so the short names still resolve — generator work that is not needed to bring the cluster in.
- **J2, theorems cited by definitions.** Does not arise.
- **J3, namespace.** `RH.Bessel.ArchBessel` (root substitution) rather than a flat `RH.Bessel`: the solutions reopen
  `namespace LanglandsTunnell` and `namespace ArchBessel` on separate lines and name helpers by full paths, so collapsing the two
  levels is not a mechanical rename. Flat would be a hand edit of 15 solutions.
- **J4, scope.** The closure adds five theorems to the search note's ten (rules in §0). N1 has no consumer and N6 no Bessel kernel:
  option (b) drops them.
- **J5, `Complex.*` names.** `RH.Bessel.Complex.integrable_and_…`, `RH.Bessel.Complex.integrableOn_and_…`: under `RH.` as every
  statement must be, path kept; the statements spell `Complex.exp`, `Complex.Gamma` fully, so the lost auto-open of `Complex`
  changes nothing (they elaborate, §8).
- **J6, unreached declarations dropped** (N1, N2: `BetaHalfLine.integrableOn_cpow_mul_exp_neg_mul`; N5: `MellinK.{norm_besselIntegrand,
  continuousAt_besselKernel, integrableOn_rpow_mul_exp_neg_mul_add_inv}`; N7: five `MellinK` integral lemmas; N10: three `MellinKK`
  lemmas). This is skeleton subtraction; the platform files keep them as dead code.
- **J7, no docstrings added.** The platform statements have none; adding the records' `natural_language_statement` would be text
  not in the Lean source. The blueprint shows the Lean; the prose is in `dag/nodes.yaml` and here.
- **J8, read-back.** 15 statements: one blind read-back by a fresh auditor (Lean only). Pending; not by the author.

## 7. Left in intake

`P2M_Util.lean` (build aid; rh-lean has `P2M/Util.lean`). Everything else becomes a bundle, a node, or a kept/dropped declaration
inside a node's solution; the 32 declaration files move to `intake/processed/prove2me/bessel/` when the 15 ledger rows reach
`verified` (Gate B).

## 8. Order, files, gates

**Gate A (one wave, branch `replan/unit6-bessel`, from `node/unit6-bessel` which carries this plan, the intake and the generator):**
`gen.py <scratch> intake/raw/prove2me/bessel . p2m --units unit6 --only-new` writes `Definitions/Def_RH_Bessel.lean` and the 15
`Theorems/Thm_RH_Bessel_*.lean`; `dag/nodes.yaml` +15, `dag/transfer.yaml` +17 rows at `statement-registered` (2 bundle
definitions, 15 nodes), blueprint chapter, `statements.lock`, roots, checks, `dag/graphs/dag.{dot,svg}`, `intake/LOG.md`,
`LIVE_PROOF.md` §0.1; the blind read-back; Tom's merge.

**Gate B (after the merge):** `gen.py … --units unit6 --solutions` writes the 15 solutions; the closing lines in level order
0 → 3 (N1–N6, N7–N11, N12–N13, N14–N15); `#p2m_type_eq`, axioms, `sealed/<id>` tags; intake files to `processed/`.

**Gate B budget rule (Tom's yes needed for any raise).** Every solution's heartbeat and transparency options are dropped. At
Gate B the builder (1) builds each solution at the default budget; (2) where one fails, tries to split the offending proof into
smaller lemmas inside the same solution, recorded as `proof_patches` in `unit6.json` (applied at generation, reported in the
header), and records a missing tactic or instance module as `extra_imports`; (3) lists every declaration that still needs a
raise with the smallest `maxHeartbeats` / `synthInstance.maxHeartbeats` that works (found by bisection on a scratch copy), and
whether it needs `backward.isDefEq.respectTransparency.types false`, for Tom's yes. No option is written into a solution
without it. A dry run of this rule is on `node/unit6-bessel-dry` (not for merge; the report lists its table).

## 9. Count

15 nodes, all tier Theorem · 0 leaves · 1 Def bundle (1 definition, 1 rfl lemma) · 0 reused bundles · 0 edges into existing nodes ·
13 node-to-node edges inside the unit · 119 inline declarations kept across the 15 solutions, 13 dropped · 11 shared helpers
(J1, kept inline) · 0 Mathlib drift · axioms: 6 × standard, 9 × standard + `sorryAx` from imported unit statements only.
