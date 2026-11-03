# The widening core as one prime's companion step (GAP_QUEUE item 6, 2026-11-03)

Lean: `WidenPrime.lean` (intake, not built with `lake`; lean-lsp only, clean, no warnings). Namespace `RH.Plans.WidenPrime`.
`lean_verify` on `rh_iff_steps`, `widenCore_iff_primeStep`, `weilForm_step_trace`, `primeStep_of_cert`, `primeCert_two_of_rh`,
`ramanujan_of_cert`: `propext, Classical.choice, Quot.sound`. No sorry/axiom/native_decide/unsafe/#eval.
Part 0 is a verbatim copy of the pieces of `companion/Companion.lean` that `comb_term_trace` needs (intake files are not modules).

## 1. The exact decomposition (proved)

* `primeComb_succ`, `weilForm_step`: for every `n ≥ 1` and **every** `g` (no window, level or photon hypothesis; it is bookkeeping of
  the finite sum) `W_n(g) = W_{n-1}(g) − combTerm n g`, `combTerm n g = 2 Λ(n) n^{-1/2} A_g(log n)`.
* `combTerm_eq_zero`, `weilForm_step_not_primePow`: `n` not a prime power ⇒ `W_n = W_{n-1}`.
* `combTerm_prime_pow` / `weilForm_step_trace` (`comb_term_trace` × 2): for `n = p^k`, `g` a window,
  `W_{p^k}(g) = W_{p^k − 1}(g) − (log p / p^k) ⟨g, Tr F_p^k g⟩`.
  Together with sealed `weilForm_succ_eq` (`W_{n+1} = W_n` on level-`(n+1)` windows) the activated term at the step `n → n+1` is exactly `m = n`
  (as in `widen_budget`).

## 2. The single-prime statement (proved equivalences)

* `WidenCore n` = the hole of `riemannHypothesis_of_widen_core` at `n` (without its `PFLevel n` hypothesis; the identity is exact, the
  hypothesis is not used; `hcore_iff_primeStep` gives the version with `PFLevel n` in front).
* **`PrimeStep p k`**: on pole-free windows of level `p^k + 1`, `(log p / p^k) ⟨g, Tr F_p^k g⟩ ≤ W_{p^k − 1}(g)`.
* `widenCore_iff_primeStep : WidenCore (p^k) ↔ PrimeStep p k` (p prime, k ≠ 0); `primeStep_iff_pfLevel : PrimeStep p k ↔ PFLevel (p^k + 1)`.
* `widenCore_of_rh` (RH ⇒ `WidenCore n`, n ≥ 2, via the hub `leaf_iff_photonFree`), `rh_of_steps` (steps ⇒ RH via `riemannHypothesis_of_widen_core`).

**Correction to the brief: "RH ⟺ every PrimeStep" is not quite true; what is true is `rh_iff_steps`:**

    RiemannHypothesis ↔ (∀ p k, PrimeStep p k) ∧ (∀ n ≥ 2, ¬ IsPrimePow n → FreeStep n)

`FreeStep n` is `0 ≤ W_{n-1}` on pole-free windows of level `n + 1`: at a non-prime-power `n` the comb does not move, but the
window space still widens from level `n` to `n + 1`. That is `WidenCore n` for a form that is already fixed; it is not a statement about any
prime, and it does not follow from the `PrimeStep`s of the neighbouring prime powers (`W_{n_0}` on the larger windows is the question).
First case `n = 6` (then 10, 12, 14, 15, ...). So the single-prime reduction is complete only on the prime-power steps; the stretches between
prime powers are the pure widening problem (the constant-comb stretch `[n_0, n_1)` in the real level). The uniform statement is
`WidenStep n` (`widenCore_iff_widenStep`): `combTerm n g ≤ W_{n-1}(g)`, with `PrimeStep` the `n = p^k` instance (trace form) and `FreeStep`
the `combTerm = 0` instance.

## 3. The finite-level certificate and its Weil analogue (and what does not carry over)

Finite level: `N = s·M(8 − B²) + m mᵀ ≽ 0` (LDLᵀ, one zero pivot on the photon) gives, for `v ⊥ photon`, `vᵀ M (8 − B²) v ≥ 0`, i.e.
`‖T_2 v‖² ≤ 4·2 ‖v‖²` (`FillM8.ramanujan_sq`), by restricting to `m·v = 0`.

Weil form, one prime (all proved):
* `restForm x g = W_x(g) − 2 M₀(g)²` (the Gram part `A₀` of sealed `weilForm_combo_all`: `W(Σvᵢφᵢ) = vᵀA₀v + 2(c·v)²`; the `2(c·v)²` is already
  the `m mᵀ` patch).
* **`RamanujanCert p y`**: `0 ≤ 4p·restForm(v) − restForm(T_p v)` for windows `v`, `T_p v` of level `y` — the direct analogue
  (`T_p = heckeW p` for `B`, `4p` for `8`). `ramanujanCert_expand`: it equals `4pW(v) − W(T_p v) + 2(p−1)² M₀(v)²`
  (photon eigenvalue `p+1`, `4p − (p+1)² = −(p−1)²`: the patch `2(p−1)²M₀²` is the zero pivot). `ramanujan_of_cert`: it gives `W(T_p v) ≤ 4p W(v)`
  on pole-free windows. By `FillM3M7` (`ramanujanBound_of_pf`) this is a consequence of photon-free positivity at all levels.
* **`PrimeCert p k c`**: the step form `W_{p^k−1} − (log p/p^k)⟨·, Tr F_p^k ·⟩` (= `W_{p^k}` on windows), pole term removed, plus the rank-one patch
  `c·M₀²`, is `≥ 0` on **all** windows of level `p^k + 1`. `primeStep_of_cert : PrimeCert p k c → PrimeStep p k` (any `c`; `M₀ = 0` kills the
  patch: the same one-line restriction as `ramanujan_sq`). `primeCert_mono` (smaller `c` is stronger). `primeCert_two_of_rh`: `RH ⇒ PrimeCert p k 2`
  (`c = 2` is `W_{p^k} ≥ 0` on every window of the level, the hub's `leaf_iff_stability`); the interesting certificates are those with `c < 2`,
  the smallest admissible `c` playing the role of the photon's zero pivot.

**What I did not find, and say so:** `RamanujanCert p y` does **not** imply `PrimeStep p k`, and the implication `PrimeCert ⇒ PrimeStep` is the
restriction to pole-free windows, not a bridge. Reason: Ramanujan at `p` bounds `T_p` (hence `T_{p^k} = p^{k/2}·2 Chebyshev_k(T_p/2√p)`) in the
**W-metric** (`|B(g, T_{p^k} g)| ≤ 2p^{k/2} W(g)` by Cauchy–Schwarz for the PSD form), while the comb term is the **L² pairing** `ip g (T_{p^k} g)`
(`ip_Hn`: `2√n A_g(log n)`). `ip` is the Plancherel form with symbol `1`, `W` the one with symbol `k(τ) − C_n(τ)`; no inequality between `ip(g, T g)` and
`W(g)` is available (W is not coercive in L²). So the finite-level mechanism (unitarity of the Frobenius in the form that is positive) does not transfer
to the step: the step needs `W_{n-1}(g) − (log p/p^k) ip(g, T_n g) ≥ 0`, an inequality between the two metrics on the newly allowed
windows, which is the content of `widen_budget`'s refuted K1/K2/K3 candidates.

## 4. What a next step would be

(a) A finite-basis version of `PrimeCert` as a matrix certificate: for a family `φ : Fin d → windows` of level `p^k + 1`, `N = gram(W_{p^k−1}) − (log p/p^k)·IP + c·m mᵀ`
with `IP_ij = ip(φ_i, T_{p^k} φ_j)` (symmetrised) and `m_i = M₀(φ_i)`; `weilForm_combo_all` gives the `W` part, bilinearity of `ip` on compactly supported
continuous functions the rest. An LDLᵀ (rational, if the integrals are) would be the literal analogue of `ram<q>`; entries are integrals, not decidable.
(b) `FreeStep n` needs its own attack (the constant-comb widening), e.g. as a `WidenStep` family in the real level.
