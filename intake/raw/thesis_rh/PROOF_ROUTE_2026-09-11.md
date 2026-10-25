# The RH proof route, as it stands on 2026-09-11

> **CORRECTION, 2026-09-11 (same night, after "you sure").** Two claims below were written from
> a docstring and the session summary, not from the declarations, and are wrong as stated:
>
> 1. **§1 and §4 overstate the axiom.** `TowerLimitIdentity x` is typed as
>    `∀ g, IsWindow x g → ∃ Q : ℕ → ℝ, (∀ k, 0 ≤ Q k) ∧ Tendsto Q atTop (nhds (weilForm x g))`
>    (`RiemannHypothesis/TowerLimit.lean:31`). That is **equivalent to `0 ≤ weilForm x g`** — the
>    constant sequence one way, `ge_of_tendsto` the other (`stability_of_tower_limit` is exactly
>    those three lines). **The axiom, as typed, is `StabilityHypothesis`.** It contains no tower,
>    no Brandt matrix, no graph functional. The "three faces (a)(b)(c)" are docstring prose about
>    how one might prove it; none is in the type. "The assembly is bookkeeping with three proved
>    faces" is retracted. Memory 2026-09-04 already recorded "the tower axiom's type has no tower."
>
> 2. **§1 and §4 cite `zero_energy_pole_leg` as identifying the photon with the pole leg.** The
>    theorem is `deriv (deriv (fun t => exp(−t/2))) w = ¼·exp(−w/2)`
>    (`ClassicalRH/Confluence/ZeroEnergyBridge.lean:97`) — a calculus identity. "Photon = pole leg"
>    is ledger prose, **[I]**, not a kernel statement.
>
> **What the route is, corrected:** one statement wide, and the statement is **`W_x(g) ≥ 0` for
> every window `g` and every `x > 1`** — Weil positivity itself, reached from RH's side by the
> theorem `weil_criterion_windows_proved`. Not a bookkeeping identity. §5 (routes closed by
> measurement) and §3 (where the photon sits) stand as computations. §6's proposed test would probe
> the framework's *prose* picture of the tower, not the axiom as typed.


*Map only. Every status word below cites a kernel declaration or a numbered receipt and its tier.
Tiers: [T] theorem-grade (kernel trio, or a published theorem composed) · [C] computation-grade ·
[I] identification-grade · [AX] the one axiom.*

## 0. The target, in the kernel

| statement | where | tier |
|---|---|---|
| RH ⟺ Λ′(Φ) ≤ 0 | `RHClose/NewmanGeneral.lean:880` `rh_iff_lambdaDN_Phi_nonpos` | [T] trio |
| Λ′(Φ) ≤ 1/8 | `:876` `lambdaDN_Phi_le_eighth` | [T] trio |
| Λ′ ≤ 0 ⟺ `RealRootedApprox Ξ` — a sequence of **real-rooted** polynomials → Ξ locally uniformly | `WaveDoor.lean:376`, `LaguerrePolya` | definition |

Any proof of RH in this kernel is the construction of that sequence, or a proof of the axiom in §1.

## 1. Line A — the framework's close (one axiom deep)

```
RH
 ⇐ [T] weil_criterion_windows_proved          W_x(g) ≥ 0 for all x > 1, all g
 ⇐ [T] TowerLimit.stability_of_tower_limit
 ⇐ [AX] tower_limit_identity_2026 :  ∀ x > 1, TowerLimitIdentity x
```
(`RiemannHypothesis/Closed.lean:98–118`; `#print axioms` = trio + this one.)

The identity's three faces, per its own docstring, and what tonight added to each:

| face | content | status |
|---|---|---|
| (a) level-1 | Kronecker–Hurwitz: Brandt traces = class-number sums — the **prime side** | [T] at instances; receipt 336: Eichler–Selberg `tr B_q(p) = (q+1) + Σ_cusp a_q` exact, residual 0, at 9 golden rungs, every q ≤ p |
| (b) rate | `ihara_eq_scaledU` | [T] |
| (c) measure limit | vertical Sato–Tate | [T] Serre; receipt 337: cuspidal spectrum → Kesten–McKay, KS 0.147 → 0.069, slope −0.72 in H over 53 levels |

The one term of the identity not manifestly ≥ 0 is the **photon** — the Eisenstein eigenvalue — which the kernel already identifies with the **pole leg** of the Weil functional (`ZeroEnergyBridge.zero_energy_pole_leg`; Lévy decomposition `W_x = 2M₀² + E_x + (k(0) − 2S_x)‖g‖²`, `E_x ≥ 0` by `LevyEnergy.arch_eq_levy` [T]). The open clauses are **(M) membership** and **(P) positivity** (`multiplicative_rv_statement.md`): that the scalar leg is paid.

## 2. Line B — de Bruijn–Newman (understood, not the way)

| fact | receipt | tier |
|---|---|---|
| the strip lever `Λ′ ≤ c + Δ²/2` returns exactly 1/8 at every c; a strict gain contradicts Rodgers–Tao | 323 | [T]-shaped |
| `StripApprox Δ Ξ` with Δ < 1/2 **is** a zero-free region (Hurwitz on the definition) | 325 | [T] |
| truncated-transform sequence fails at L = 1.0 (pair at \|Im\| ∈ (1, 2]) | 325 | [C] |
| pencil strip (½)log q is the critical strip in ζ's coordinate; gain exactly 0 | 324 retracted by 326 | [T] |

Line B reduces RH to quasi-RH. It cannot close.

## 3. Where the photon sits — exact, tonight

| statement | receipts | tier |
|---|---|---|
| photon eigenvalue is exactly q+1 = 3; escapes the Ramanujan edge by exactly (√q − 1)² = 3 − 2√2 = δ_silver⁻², level-independent | 316, 321 | [T] |
| its local factor is (1−u)(1−qu): roots at Re s = **0 and 1** at every q — a P-orbit (s ↔ 1−s swaps them), never P-fixed | 336 | [T] |
| its global function is ζ(s)ζ(s−1); zeros at ρ, ρ+1 | 336 | [T] |
| it is Fricke-**even** at every level (W fixes the constant vector); ε = +1 | 334, 336 | [T] |
| with the level's own norm in the pencil (p = q), 1 − 3u + pu² is on Re s = ½ iff 9 < 4p — the photon joins the circle **locally** for every p ≥ 3 | 335 (II) | [T] |
| the cuspidal tower (real-rooted, Deligne) converges to Kesten–McKay with near-Poisson spacing (var 0.56, P(s<½) = 0.32), not to Ξ (arcsine, GUE: var 0.13, 0.05) | 337 | [C] 53 levels |
| the golden sector: Fricke sign = root number ε at every golden factor, 15/15; a_p = ε (P = Q at p = q); Lucas Euler factor; GRH-on-window for 32 golden L-functions | 330–336 | [T]/[C] |

## 4. "If it comes back" — what that means for the route

The photon's **local** zeros form the P-orbit {0, 1}. RH says its **global** zeros are P-**fixed** (Re s = ½). "The blocked mode comes back" = that orbit collapses to the fixed point in the global assembly.

In Line A that collapse is exactly the identity's photon term being paid: the Eisenstein contribution to the tower limit must reproduce the Weil functional's pole leg, and the scalar `(k(0) − 2S_x)‖g‖²` must be shown non-negative on the admissible window — clauses (M) and (P). Faces (a), (b), (c) are theorems. **The route is one statement wide: `TowerLimitIdentity x`.**

Locally the two-part mechanism is exact: the moving Hecke wave ends at the
`p=q` Fricke involution (receipt 335 I), while the separate doubled `B_2` pencil
puts the photon on ½ (receipt 335 II). Globally their transport into the Weil
form is the open axiom.

## 5. What was closed off tonight, so it is not re-tried

| route | receipt | why dead |
|---|---|---|
| Godsil cycle expansion → Ramanujan without Deligne | 317 | (−2)^{|C|} leaves real-rootedness; controlled on 72 levels |
| mod-ℓ critical circle | 318 | Chebotarev: on-circle fraction ≈ ½ vs 0.93–0.97 archimedean |
| negative-c strip lever | 323 | conservative; strict gain contradicts Rodgers–Tao |
| any approximating sequence with strip < ½ | 325 | Hurwitz: it is a zero-free region |
| pencil strip gain | 326 | coordinate artefact, exactly 0 |
| golden-ness predicts cycle real-rootedness | 327 | 0.4493, worse than chance |
| golden L-zeros know the Riemann zeros | 336 | consistent with chance |
| cuspidal tower → Ξ | 337 | converges to Kesten–McKay |

## 6. The next brick

Receipts 336–337 make the photon's role a **specification**: the tower's Eisenstein term must be shown to equal the pole leg in the limit, with the remainder non-negative — (M)+(P). The one measurement that bears on it directly and has not been made: the photon's per-level escape, summed across the tower in the identity's weights, against `2M₀²` and the `(k(0) − 2S_x)` scalar of `LevyEnergy`, at the certified windows x ∈ (1, 4.99].

*Receipts 315–337 in `16_riemann_hypothesis/sage/` with `_out/`. Nothing committed.*

## 7. Best guess, committed and tested the same night (2026-09-11, late)

**Guess.** $W_x(g) = \lim_p \|T_{x,p}g\|_G^2$ — the Weil functional is a $G$-norm of a lift to the Brandt tower; the photon (constant mode) is its pole part $2M_0^2$, the cuspidal on-circle modes its Lévy part, the off-diagonal Hecke part its prime comb. Template: Rankin–Selberg (338), where a Petersson norm produces ζ as a factor with a positive pole; finite shadow (339): the photon load of a squared mode is exactly its $G$-norm.

**Test (receipt 340).** Decompose `weilForm` on the 205 carrier, $L = \log x \in \{2,\dots,12\}$, into $2M_0^2$, $E_{\rm arch} = \frac1\pi\int\hat g^2 k$, $2\,\mathrm{comb}_\square$, $2\,\mathrm{comb}_{\neg\square}$. Parseval $\le 8\times10^{-10}$; 205's comb reproduced to machine zero; $W$ within 3–15% of 180b's arb margins (the pieces agree to $\sim5\times10^{-6}$ relative).

| L | $2M_0^2$ | $E_{\rm arch}$ | $2\,\mathrm{comb}_\square$ | $2\,\mathrm{comb}_{\neg\square}$ | $W$ | $W/2M_0^2$ | $2M_0^2/(2\,\mathrm{comb}+|E|)$ |
|---|---|---|---|---|---|---|---|
| 2 | 7.906 | −4.874 | 0.363 | 2.646 | 0.0233 | 2.9e-3 | 1.00296 |
| 4 | 55.79 | −17.50 | 5.174 | 33.03 | 0.0756 | 1.4e-3 | 1.00136 |
| 6 | 298.7 | −43.67 | 22.15 | 232.7 | 0.1419 | 4.8e-4 | 1.00048 |
| 8 | 1711.7 | −103.4 | 71.16 | 1536.7 | 0.4498 | 2.6e-4 | 1.00026 |
| 10 | 10894 | −251.4 | 206.5 | 10435 | 0.5255 | 4.8e-5 | 1.00005 |
| 12 | 74624 | −636.1 | 576.7 | 73407 | 3.535 | 4.7e-5 | 1.00005 |

**What it says.** (i) The archimedean term is **negative** at every window (ĝ concentrates at small τ where $k<0$; $k(0)=-5.37$ outweighs the Lévy energy). (ii) "The pole pays the squares" is false by 10–130×. (iii) **The pole pays everything**: $2M_0^2 = 2\,\mathrm{comb} + |E| + W$ to within the margin at every $L$. (iv) $W/2M_0^2$ falls from $3\times10^{-3}$ to $5\times10^{-5}$ — the knife.

**What it refutes in the guess.** If $W = \|Tg\|^2$ and $2M_0^2$ were the norm of an *orthogonal component* of $Tg$, then $W \ge 2M_0^2$. Measured: $W \approx 10^{-4}\cdot 2M_0^2$. So the pole term is **not** a component of the norm; $W$ is a difference of nearly equal large quantities. The guess survives only in the form: $Tg = M_0\cdot\mathbf{1}_{\rm photon} - (\text{prime/arch lift})$, a *difference vector* whose smallness is the alignment 0.99999 of `stability_lemma_closing_argument.md` §3(c). Existence of such a $T$ remains the whole content; its photon component is now measured to be the entire budget, not a summand.

*Receipt 340 with `_out/`. Nothing committed.*

## 8. Second swing, same night (receipts 341–342): the knife is the P-fixed point

**Explicit formula closed from the zero side, three L-functions, all windows** (342): $W = \sum_\rho \hat g(\mathrm{Im}\,\rho)^2$ reproduces the pole/arch/prime computation of 340–341 with no zeros used —
ζ: $Z(200)/W = 1.0001\ldots1.007$; golden $f_6$: $Z_c/W = 0.99997\ldots0.99999$ (10/10 rows); control 67a: $0.9998$ (5/5). Both pipelines are validated independently.

**The finding.** A window's Weil form is its Fourier mass on the zeros. Where each object's mass sits relative to the involution decides everything (CORRECTED same night: ζ's pole is on the P-orbit $\{0,1\}$, not at the fixed point):

| L-function | at the P-fixed point | consequence on the window | measured |
|---|---|---|---|
| ζ (photon) | **nothing at the fixed point** (ζ(½) = −1.46); the **pole** sits on the P-*orbit* $\{0,1\}$ — the strip edges, $2M_0^2 = \hat h(0)+\hat h(1)$, exactly where the photon's local roots were at every level (336) | that edge mass must be *transported by the primes* onto the fixed line; what remains after payment is the mass at $\gamma_1 = 14.13$ and above | $W/2M_0^2 = 3\times10^{-3}\to5\times10^{-5}$; the first ten zeros make 99.5% of it |
| golden $f_6$ ($\varepsilon=-1$) | a **forced zero** (Fricke-odd, $L'(f,1)\ne0$) | the window's full mass $\hat g(0)^2$ lands on it, free | central zero = **75–96%** of $W^{f_6}$; $W/|\mathrm{arch}| = 1.4\to6.3$ |
| control 67a ($\varepsilon=+1$) | nothing | ordinary low zeros only | $W/|\mathrm{arch}| = 0.5\to1.1$ |

So the golden sector's Weil positivity is *carried by the involution sign*: $W_p = \varepsilon = -1$ (334, 15/15) places a zero exactly at the fixed point of $s\leftrightarrow 1-s$, where $\hat g$ is maximal. The photon's mass sits on the P-orbit $\{0,1\}$ instead — $2M_0^2 = 10894$ vs $\hat g(0)^2 = 543$ at $L=10$, twenty times more, all of it to be paid. ζ's knife is the Fourier decay of the window from the fixed point out to $\gamma_1$ (tracks $\hat g(\gamma_1)^2/\hat g(0)^2$ within a factor 2–5 at every L).

**What it says about RH.** RH is the statement that the primes transport the photon's mass from the P-orbit $\{0,1\}$ onto the P-fixed line with nothing left over on the wrong side, on every window. "The photon comes back" is that transport — from the edges to the line. The golden sector shows what the *other* sign of the involution buys: a zero at the fixed point and robust positivity. The photon has the pole. That is the exact content of "the blocked mode," and it is not a proof.

**Retracted from §7's reading of 341:** the Rankin–Selberg "padding" $W^{\mathrm{Sym}^2 f_6} \gg W^\zeta$ is the conductor $167^2$ (zero density $\sim 2\log N$) plus the central-zero effect; it grows with the level for any window and carries no information about ζ's zeros. Fat $W^{RS}$ on generic windows does not constrain where ζ's zeros are.

*Receipts 341, 342 with `_out/`. Nothing committed.*
