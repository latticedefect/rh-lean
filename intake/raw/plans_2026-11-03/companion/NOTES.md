# Candidate C: the companion Frobenius on doubled windows (2026-11-03)

Tom: "we have charpoly and we need to figure out f", "we also are changing the dimension". Lean file next to this one:
`Companion.lean` (intake, not built; checked with lean-lsp only; no `sorry`, standard axioms `propext, Classical.choice,
Quot.sound` on every theorem, `lean_verify`). Namespace `RH.Plans.Companion`.

## 0. Conventions (the choice asked for in step 1)

* Windows live in the centred log chart `w`. `τ_t g = g(· + t)`. `L = log p`.
* `T_p := heckeW p = √p (τ_L + τ_{−L})`, **unnormalised** (the √p is inside). Reason: its pole-moment law is
  `M₀(T_p g) = (p+1) M₀(g)` (sealed `poleMoment_heckeW`), so the photon companion is `[[p+1, −p],[1, 0]]`, charpoly
  `(X − 1)(X − p)`, exactly as in the sealed `photon_frobenius_charpoly`. The √p-normalised `F_p/√p` has determinant 1
  and photon eigenvalues `√p`, `1/√p`.
* `V_p := √p τ_L`, `W_p := √p τ_{−L}`. Then `T_p = V_p + W_p`, `V_p W_p = W_p V_p = p` (`Vop_mul_Wop`, `Wop_mul_Vop`).
  On the mode `e_c(w) = e^{cw}` (`c = s − ½`): `V_p = p^{1/2+c} = p^s`, `W_p = p^{1/2−c} = p^{1−s}`
  (`Hn_mode`, `Fp_eigen`). The critical line is `c = iξ`, where both have modulus `√p`; the photon is `c = ±½`
  (`s = 1` or `0`), eigenvalues `p`, `1` (`Hn_mode_photon`: `T_p e_{1/2} = (p+1) e_{1/2}`).

## 1. Step 1 (proved, `Companion.lean` §1)

* `F_p (u, v) = (T_p u − p v, u)` on `(ℝ→ℝ) × (ℝ→ℝ)` (`Fp`), `T_p` on both factors `Tdiag`.
* `Fp_sq` : `F_p * F_p = Tdiag p * F_p − p • 1` (window `frobenius_sq`, Cayley–Hamilton).
* `Tdiag_comm_Fp` : `Tdiag p * F_q = F_q * Tdiag p` for all `p, q` (and `Hn_comm`: all `T`'s commute, `Vop_comm`).
* **Correction to the brief: distinct primes' companions do NOT commute.** `Fp_noncomm` : `F_p F_q ≠ F_q F_p` for
  `p ≠ q` positive. Witness `(u, v) = (0, 1)`: first component of `(F_pF_q − F_qF_p)(0, 1)` is `2(p√q − q√p) ≠ 0`.
  (Paper: `F_pF_q(u,v) = (T_pT_q u − q T_p v − p u, T_q u − q v)`, `F_qF_p(u,v) = (T_qT_p u − p T_q v − q u, T_p u − p v)`.)
  What commutes: the `T`'s, and the pairs `(V_p, W_p)` for all `p` (translations); `Vop_mul` : `V_{mn} = V_m V_n`
  (completely multiplicative, `m, n > 0`). So the global object is not a product of the `F_p`; it is the commuting
  flow `Φ_t = diag(e^{t/2} τ_t, e^{t/2} τ_{−t})` on windows ⊕ windows (a one-parameter group, `Φ_s Φ_t = Φ_{s+t}`),
  and `F_p` is the (non-commuting) companion packaging of `Φ_{log p}`:
* `Fp_intertwine` : `F_p P_p = P_p diag(V_p, W_p)` with `P_p(a, b) = (V_p a + W_p b, a + b)`. So `F_p` is conjugate to
  `diag(V_p, W_p)` wherever `P_p` is invertible (where `V_p − W_p = τ_L − τ_{−L}` is, up to the factor `√p`); the
  charpoly of `F_p` on a mode is `(X − p^s)(X − p^{1−s})`.

## 2. Step 2: the exact trace identity (proved, §2–§3)

Paper. With `z = τ_L`: `F_p^k = [[E_k, −p E_{k−1}],[E_{k−1}, −p E_{k−2}]]`, `E_k = Σ_{j≤k} V^{k−j}W^j` (second-kind Dickson in
`T_p`, the Hecke operator `T_{p^k}`). The **first component of `F_p^k (g, 0)` is `E_k g`, NOT the object that gives the prime
comb**: `⟨g, E_k g⟩ = p^{k/2} Σ_j A_g((k−2j) log p)`, a sum of autocorrelations at all `(k−2j)L`. The object that does is
the **block trace** `Tr F_p^k = E_k − p E_{k−2} = V^k + W^k = α^k + ᾱ^k` (first-kind Dickson), because
`V^k + W^k = p^{k/2}(τ_{kL} + τ_{−kL}) = heckeW (p^k)`. In Lean:

* `trC Φ := π₁ Φ ι₁ + π₂ Φ ι₂` (operator-valued block trace).
* **`trC_Fp_pow` : `trC (F_p ^ k) = Hn (p ^ k)`**, i.e. `Tr F_p^k g = √(p^k) (g(· + k log p) + g(· − k log p))`.
  Proof: both satisfy `D_{k+2} = T_p D_{k+1} − p D_k`, `D_0 = 2`, `D_1 = T_p` (`Fp_pow_add_two`, `Hn_mul_Hn_pow`).
  The window version of `trace_frobenius_pow`.
* `ip g h := ∫ g h`. **`ip_Hn` : `⟨g, heckeW n g⟩ = 2 √n A_g(log n)`** (window, any `n`; `A_g(−t) = A_g(t)` by the shift).
* **The exact identity (`comb_term_trace`)**, `p` prime, `k ≥ 1`, `n = p^k`:

      Λ(n) n^{−1/2} A_g(log n)  =  ( log p / (2 p^k) ) · ⟨ g , Tr F_p^k g ⟩ .

  The correction terms the brief anticipated: the factor `1/2` (the two signs `±k log p` of the trace, `A_g` even) and the
  weight `p^{−k}` (not `p^{−k/2}`: `√(p^k)` from the trace times `p^{−k}`); equivalently `(log p) p^{−k/2}·½⟨g, Tr N^k g⟩`
  with `N = F_p/√p`.
* **`primeComb_eq_ip`** : `Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n) = Σ_{n≤x} (Λ(n)/2n) ⟨g, heckeW n g⟩`
  (`Λ(n) = 0` off prime powers; for `n = p^k` the summand is the line above).
* **`weilForm_eq_arch_sub_lefschetz`** (W is its Lefschetz trace):
  `W_x(g) = [2M₀(g)² + (1/π)∫₀^∞ ĝ² k] − ⟨g, 𝓟_x g⟩`, `𝓟_x = Σ_{n≤x} (Λ(n)/n) heckeW n` (`lefschetz`), and the `p^k` summand
  of `𝓟_x` is `(log p / p^k) Tr F_p^k`. In generating-series terms (sealed `frobSeries_eq`, not re-proved for windows):
  `Σ_k Tr(F_p^k) X^k = (T_p X − 2pX²)/(1 − T_p X + pX²)` evaluated at `X = 1/p` with weight `log p` — the Euler
  factor of `ζ(s')`, `s' = ½ ∓ c`, on the mode `e_c`. This is claim (2) of C: the trace series is ζ's prime comb.

## 3. Step 3: condition (3)

**Finding 1 (why the naive statement is vacuous).** On `L²(ℝ)` (windows are in `L²`) `T_p = 2√p cos(L ξ)` has norm
`≤ 2√p`, and `Q(u,v) = ‖u‖² − ⟨u, T_p v⟩ + p ‖v‖²` satisfies `Q(F_p(u,v)) = p Q(u,v)` (uses only `T_p` self-adjoint)
and `Q = ‖u − T_p v/2‖² + p‖v‖² − ‖T_p v‖²/4 ≥ 0`. So `F_p/√p` is unitary for the `L²` form on ALL windows, photon
or not, with no input about ζ. The photon is not in `L²`; windows see it only through `M₀`. The content of RH is the same
statement for the **Weil form `W` in place of the `L²` form**.

**The Prop (`CompanionUnitary`, no proof).** With `T_p = heckeW p`, `W = weilForm y`:

    Q_p(u, v) = ½( W(u) + W(u − T_p v) − W(T_p v) ) + p W(v)        (= W(u) − 𝔚(u, T_p v) + p W(v), 𝔚 the polar form)
    (3):  for every prime p, level y > 1, windows u, v, T_p v of level y, M₀ u = M₀ v = 0:   0 ≤ Q_p(u, v).

Written with the single quadratic form so that no polar form is needed to *state* it. `Q_p(u, 0) = W(u)`.

**Proved (all standard axioms):**
* `companionUnitary_imp_photonFree` : (3) ⇒ `PhotonFreePositivity` (take `v = 0`, `p = 2`, `weilForm_zero`).
* `companionUnitary_imp_leaf`, `companionUnitary_imp_mathlibRH`, `companionUnitary_imp_thesisRH` : (3) ⇒ the leaf ⇒ Mathlib RH
  (sealed `leaf_iff_photonFree`, `leaf_iff_mathlibRH`, `photonFree_iff_rh`).
* `companionUnitary_imp_ramanujan` : (3) ⇒ `W(T_p v) ≤ 4 p W(v)` on photon-free windows (`‖T_p/√p‖_W ≤ 2`, the companion's
  eigenvalues have modulus `√p`). Take `u = ½ T_p v`; uses `weilForm_smul` (`W(c g) = c² W(g)`, proved) and the
  pole-moment law.
* `companionUnitary_of` : **PhotonFreePositivity + `RamanujanBound` + `WeilTriangle` ⇒ (3)** (`√W` Minkowski on photon-free
  windows). `Q ≥ ½(a + b) − c/4 ≥ 0` with `a = W(u), b = W(u − T_p v), c = W(T_p v) ≤ (√a + √b)²`.
* `companionQ_invariant` : `Q(F_p(u, v)) = p Q(u, v)` given `HeckeSelfAdjointW` (the polar identity `𝔚(T_p u, v) = 𝔚(u, T_p v)`
  in single-form shape). So (3) says `F_p/√p` is an isometry of a PSD form restricting to `W` on the first factor.

**Not proved: (3) ⇐ PhotonFreePositivity.** Exactly why:
1. `WeilTriangle` (and `HeckeSelfAdjointW`) need `W` to be a genuine quadratic form (parallelogram law / polar form).
   `weilForm` contains `∫ ĝ² k`, whose bilinearisation needs integrability of the archimedean integrand
   (`ArchIntegrable`, "not formalized" in the sealed `Def_RH_WeilParity_ArchIntegrable`; every sealed bridge, e.g.
   `weil_conv_eq_weilForm`, `weil_add`, takes it as a hypothesis). The Lean integral is `0` off integrability, so the
   polarisation identities are false without it. Nothing sealed gives it for windows.
2. `RamanujanBound` is not a consequence of PFP by algebra. With a polar form and `T_p` self-adjoint,
   `4pW(v) − W(T_p v) = p W_odd(D v)`, `D = τ_L − τ_{−L}`, where `W_odd` is the Weil form on **odd** functions
   (`D v` is odd for even `v`). Spectrally on the mode `e_{iγ}`: `p − p cos²(γL) = p sin²(γL) ≥ 0` iff `γ` real. So
   `(3) ⇔ PFP ∧ (odd-sector positivity on the image of D)` (modulo item 1). The odd sector is `RH.WeilParity.OddSectorPositive`
   (a separate hypothesis in the sealed `riemannHypothesis_of_sectors`, which also assumes `WeilCriterion`). It is RH-strength
   (RH ⇒ it, classically), but PFP ⇒ OddSectorPositive is not in the repo: the only sealed RH ⇒ Weil positivity
   (`ConnesRZ.weil_positivity_of_RH`, `weilPositive_iff_mathlib_RH`) is stated for the complex `ConnesRZ.weilDistribution`, and
   no theorem file mentions both `WeilParity` and `ConnesRZ`. So the glue between the repo's real `weilForm` / `WeilParity.weil`
   and `ConnesRZ` is missing; with it plus item 1, (3) ⇔ PFP would follow from the display above.
3. Net: (3) is RH-strength in both directions and carries an extra odd-sector content in the converse; it adds no
   new route to the leaf by itself (the (⇒) chain ends at the leaf, the (⇐) needs RH-strength glue).

## 4. Dimension

Nothing in §1–§3 uses a dimension: the doubling is the degree-2 Euler factor of `ζ(s)ζ(s−1)` (`H⁰ ⊕ H²`); the flow
`Φ_t` is in the single variable `w`. A lattice of dimension `D` would change the archimedean kernel `k` and (for a
genuine rank-`D` Hodge structure) the companion to `D × D` with charpoly `Π_j (X − p^{s_j})`; I have not worked this, and
the ladder statements (units 29) are not wired here.

## 5. What a next step would be

(a) Prove the polar form of `W` on windows (the `ArchIntegrable` input: Fourier decay of `C_c^∞` against `Re ψ`), giving
`WeilTriangle` and `HeckeSelfAdjointW` unconditionally. (b) Glue `weilForm` (even windows) / `WeilParity.weil ∘ conv` (odd) to
`ConnesRZ` so that PFP ⇒ `OddSectorPositive`. Then `PFP ⇔ (3)` and C's (1)–(3) are all Lean statements.
