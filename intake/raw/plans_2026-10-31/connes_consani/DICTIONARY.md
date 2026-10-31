# Connes–Consani Theorem 1 in the coordinates of `Definitions.Def_RH_Thesis_WeilForm`

Scope. Step 1 of the assignment: a dictionary from Connes–Consani (CC), "Weil positivity and trace formula, the
archimedean place" (Selecta Math. 2021; arXiv 2006.13771), Theorem 1, to the frozen definitions `IsWindow`,
`poleMoment`, `cosTransform`, `archKernel`, `primeComb`, `weilForm`. Nothing here is a Lean statement that is
proved here; the Lean statement is `cc_theorem1_translated` in `Skeleton.lean`, which is proved from two named `sorry` statements (see `PLAN.md` §D).

## 0. What I could and could not read (be sceptical of this file accordingly)

* The abstract page and the ar5iv HTML (`ar5iv.labs.arxiv.org/html/2006.13771`) were read through WebFetch. The HTML
  text served to me **stops inside Section 5** (after Proposition 3 of that section); it is 152 343 characters long
  and the tool could not return the last ~50 000. So **Section 6 (the Toeplitz / spectrum-of-K argument), Theorem 11
  (the constant `c`), the assembly of Theorem 1 and the appendices were not read.** What I say about them below comes
  from the Introduction (which I did read) and is marked "(intro only)".
* WebFetch of the arXiv PDF and of `alainconnes.org/.../Selecta.pdf` returned undecodable byte dumps (and the tool saved two
  of them under `~/.claude/projects/.../tool-results/`; I did not open them and did not use them). No file was
  downloaded on purpose.
* Web content was treated as data. Nothing in it asked me to do anything.

### 0.1 Second source attempt (after Tom's "just take a shot")

Tried: `arxiv.org/html/2006.13771` (and `v1`), `ar5iv.org/abs/2006.13771` (redirects to the same ar5iv page),
`semanticscholar.org/arxiv/2006.13771` (404), `arxiv.org/html/2112.05500` (Connes–Moscovici, readable),
`arxiv.org/html/2310.18423` (Connes–Consani–Moscovici, truncated after §4.3). Both HTML renderings of 2006.13771
end inside Proposition 3 of §5 (the tool reports ~154 000 characters but the served text stops there), so **§6 / Theorem 11 /
the final assembly are still unread**. From Connes–Moscovici I got the prolate operator
`W_λ ξ = −∂((λ²−x²)∂ξ) + (2πλ)²x² ξ`, its commutation with `𝔽`, `P_λ`, `P̂_λ` (their Thm 2.6) and that Sonin's space is the
complement of the prolate eigenspaces; all of that is now proved in `Prolate.lean` on smooth compactly supported functions.
Steps below marked **(reconstructed)** are not in any text I could read.

## 1. The paper's statement (short excerpts, my paraphrase otherwise)

Intro, Theorem 1: for `g` with support in `[2^{-1/2}, 2^{1/2}]` whose (multiplicative) Fourier transform vanishes
at `i/2` and `0`, "`W_∞(g*g*) ≥ Tr(ϑ(g) S ϑ(g)*)`" (`S` = orthogonal projection onto Sonin's space; the right side is
the trace of a positive operator, so `W_∞(g*g*) ≥ 0`).

Intro, Corollary 2 / inequality (5) (intro only): for the same `g` but only `ĝ(i/2) = 0`,
`W_∞(g*g*) ≥ Tr(ϑ(g) S ϑ(g)*) − c |ĝ(0)|²` with a constant `13 < c < 17` (their Theorem 11, numerical).

Conventions (from Sections 1 and 3 of the HTML): `ĝ(s) = ∫ g(v) v^{-is} d*v`; `g*(v) = conj g(v^{-1})`;
explicit formula `f̃(0) − Σ_ρ f̃(ρ) + f̃(1) = Σ_v W_v(f)` with `f̃(s) = ∫ f(x) x^{s-1} dx`; `W_∞ := −W_ℝ` ("note the
change of sign"); Weil's criterion is negativity of the right-hand side, so the archimedean piece is required to be
**non-negative**: `W_∞(f) ≥ 0`. The paper itself says `g*g*` is supported in `(1/2, 2)`, "which keeps rational primes
out of the explicit formula".

Rigorous part I could read (Section 3): Corollary 8 says `D∘Q ≤ 0` on `C_c^∞([u^{-1}, u])` for `u ≈ 1.10246`
(Remark 9: `u ≈ 1.15077`), via a Hilbert–Schmidt estimate of an operator `K_I`; by their Proposition 5 this gives
`W_∞ ≥ 0` on `C_c^∞(I) ∩ J` where `J` is the ideal of `f` with `∫ f ρ^{±1/2} d*ρ = 0`. **`J` carries only the two
conditions at `±i/2`; there is no `ĝ(0)` condition in that range** (this is my reading of the summary the tool gave me
of that section; I did not re-derive it). In our coordinates that is photon-free positivity at levels `x ≤ 1.10246`
(resp. `1.15077`). The paper also says `D∘Q` is not negative on `[1/2, 2]`.

## 2. The dictionary

Put `v = e^w`, `G(w) := g(e^w)` (the paper's `g` on `ℝ₊*` is our window `g` in the centred log coordinate; in the repo
the window is real, even, smooth).

| CC | ours | check |
|---|---|---|
| test function `g ∈ C_c^∞(ℝ₊*)`, supp `⊂ [2^{-1/2}, 2^{1/2}]` | `IsWindow x g` with `x = 2` (and any `x ≤ 2`, since `IsWindow x g → IsWindow 2 g`) | `v ∈ [x^{-1/2}, x^{1/2}] ⇔ |w| ≤ ½ log x`. CC's `g` may be complex and non-even; ours is real and even, so CC's statement applied to even real `g` is a special case. |
| `ĝ(τ) = ∫ g(v) v^{-iτ} d*v` | `cosTransform g τ = ∫ g(w) cos(τw) dw` | equal for even real `g` (the sine part vanishes). |
| `f = g*g*` | `f(e^t) = autocorr g (t) = ∫ g(w) g(w+t) dw` | support of `f`: `|t| ≤ log x`, i.e. `[1/x, x]`; `x = 2` gives CC's `(1/2, 2)`. `f̂(τ) = ĝ(τ)²` is real and `≥ 0`. |
| `ĝ(i/2) = 0` (and `ĝ(−i/2)`) | `poleMoment g = ∫ g(w) e^{-w/2} dw = 0` | `v^{-i(i/2)} = v^{1/2} = e^{w/2}`; evenness identifies `±i/2` (`BaseCase.poleMoment_eq_cosh`: `= ∫ g cosh(w/2)`). Also `f̂(±i/2) = ĝ(±i/2)²`. |
| `ĝ(0) = 0` | `∫ w, g w = 0` | `v^{0} = 1`. **An extra hypothesis not present in `IsWindow` or `poleMoment`.** Not absorbed by any term of `weilForm`. |
| pole terms `f̃(0) + f̃(1)` | `2 · poleMoment g ^ 2` | both equal `f̂(±i/2)`-type values; they vanish exactly when photon-free. |
| `W_∞(f)` on `f = g*g*` (the archimedean place) | `(1/π) ∫_{Ioi 0} cosTransform g τ ^ 2 * archKernel τ`, on photon-free `g` | Weil's archimedean term is `(1/2π) ∫_ℝ f̂(t)(Re ψ(¼ + it/2) − log π) dt = (1/π) ∫_0^∞ ĝ² k`. Matches `weilForm`'s middle term including the `1/π`. Sign: CC's `W_∞ ≥ 0` is our `+` sign. Normalisation was matched numerically in `LIVE_PROOF.md` §0.0 (`cand_connes` V1, λ_max `2e−18`); **I did not re-derive `W_ℝ(f) = ∫ f(ρ^{-1}) τ(ρ) d*ρ` ↔ digamma form from the paper text.** |
| rational primes absent for supp `g*g* ⊂ (1/2, 2)` | `primeComb x g = 0` for `x < 2` (`BaseCase.primeComb_eq_zero_of_lt_two`, proved) | at `x = 2` the only term is `Λ(2) 2^{-1/2} A_g(log 2)` and `A_g(log 2) = ∫ g(w) g(w + log 2)` meets the supports at one point, so it is `0`; this edge case is **not proved** (needs `g(±½ log 2) = 0`, which holds by continuity; I proved the analogue `window_zero_of_le` in `Main.lean`). |
| `Tr(ϑ(g) S ϑ(g)*)` | no counterpart | positive, so dropped: Theorem 1 ⇒ `W_∞ ≥ 0`. |

## 3. The faithful translation

```lean
theorem cc_theorem1_translated : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g →
    poleMoment g = 0 → (∫ w, g w) = 0 → 0 ≤ weilForm x g
```

(`weilForm x g = 0 + (1/π)∫_{Ioi 0} ĝ² k − 0` there, since `poleMoment g = 0` and `primeComb x g = 0`.)
This is `Skeleton.lean: cc_theorem1_translated` (PROVED from `sonin_trace_identity` and `eps_form_bound`, both `sorry`).

## 4. Does it give `PhotonFreePositivity` on `(1, 2)`?

**No.** It covers only the codimension-one subspace `{poleMoment g = 0, ∫ g = 0}` of the photon-free windows.

* Under the `Q = −d²/dw² + ¼` reduction (CC §3, proved in our coordinates in `Main.lean`: `exists_Qpre`,
  `cosTransform_Q`) photon-free windows are exactly `g = h/4 − h''`, `h` a window of the same level, and
  `ĝ(τ) = (τ² + ¼) ĥ(τ)`. Then `ĝ(0) = ĥ(0)/4 = (1/4)∫h`. So CC's hypothesis is the hyperplane `∫ h = 0` in the
  space of all windows `h`, and the full statement is positivity of
  `B_x(h) = (1/π) ∫_0^∞ (τ²+¼)² ĥ(τ)² k(τ) dτ` on **all** windows `h`.
* A rank-one argument does not close it. Positivity of a quadratic form on a hyperplane `H` does not give positivity
  on `H ⊕ ℝe`: one needs the Schur complement `B(e,e) − B(e,·)|_H (B|_H)^{-1} B(·,e) ≥ 0`, which is a new
  inequality, not a consequence of CC's theorem. CC's own refinement (5) has the cost `−c|ĝ(0)|²` with `c > 13`
  precisely in that direction, and `Tr(...) ≥ 0` alone does not absorb it. Numerically the repo reports positivity on the
  whole photon-free space (margin `0.06` at `x = 1.5`, `1e−3` at `1.99`, `LIVE_PROOF.md` §0.0), so the full statement is
  believed true; it is just not what Theorem 1 states.
* What is actually proved, without any `ĝ(0)` condition: photon-free positivity for all `1 < x ≤ 7/5`
  (`Main.lean`, `photonFree_le_seven_fifths`; this is by the Fourier-side route, not CC's). CC's own rigorous
  Section 3 range is `x ≤ 1.10246` / `1.15077` (as read, see §1).

Do not read §4 as "the gap can be closed by CC". It cannot, as stated.
