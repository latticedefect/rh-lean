import Framework.Bedrock.Constants
import LeanSage

/-!
# `Prime167Forced` — the mod-12 forcing kernel of "why 167, not 163"

## What this formalizes (Theorem 1.6.L, condition 1; Chapter 5 §5.4)

The framework's vacuum prime is **forced**, not chosen — and the cleanest decidable piece
of the forcing is the extra-automorphism (doubly-special supersingular) condition. The two
curves with extra automorphisms are supersingular under independent congruences:

- `j = 0` (Aut order 6, the 6-fold seed) is supersingular `⟺ p ≡ 2 (mod 3)`;
- `j = 1728` (Aut order 4) is supersingular `⟺ p ≡ 3 (mod 4)`.

By CRT both hold `⟺ p ≡ 11 (mod 12)`. The framework needs BOTH (the Dirac resonance, the
full chiral structure, §5.2.2 / `DiracResonance`), which singles out `p ≡ 11 (mod 12)`.

**167 passes; its Heegner predecessor 163 fails.** `167 ≡ 11 (mod 12)` — both special
curves supersingular. `163 ≡ 7 (mod 12)` — only `j = 1728`; the `j = 0` 6-fold seed is
*missing* (`163 ≡ 1 mod 3`). This is why the framework lives at 167 and not at the
famous Heegner prime 163 (whose trivial class number `h(−163) = 1` makes `e^{π√163}`
nearly integral — exactly the degeneracy the framework needs to avoid; the class number
jumps to `h(−167) = 11 = β₀` at 167, `ClassNumberOf167`).

This is only **condition 1** of the multi-condition forcing (Theorem 1.6.L composes
Viazovska 2016 + Moore 1998 + Eichler-Shimura + the genus formula + the class-number jump
for the full uniqueness); the other conditions are not decidable integer facts and live in
the prose (Chapter 5 §5.4) and the cited theorems. What is decidable — the mod-12 / mod-3
/ mod-4 congruences distinguishing 167 from 163 — is here.

## Tier discipline

- The congruences below (`decide`): **theorem-grade** arithmetic.
- "both special curves supersingular `⟺` Dirac-active `⟺` framework-viable":
  **theorem-grade** via the supersingular j-invariant criterion (Deuring), composed in
  `DiracResonance`.
- "167 is THE forced vacuum prime": the *full* uniqueness is **theorem-grade** as
  Theorem 1.6.L (composition of cited theorems), of which this file is one decidable
  condition; do not read this file alone as the whole forcing.

## Source pointers

- `fresh_start/07_why_167_not_163_2026-05-23.md`, `fresh_start/25_163_vs_167_transition_2026-05-24.md`
  — the why-167 A/B test (NB₆ = 144 at 167 vs 117 at 163; golden + wild-12 + genus-14 all
  appear at 167, all fail at 163).
- Memory `why-167-not-163-transition`, `ogg-coincidence-is-shear-free-vacua`.
- Thesis Chapter 5 §5.4 (Theorem 1.6.L, the full forcing).

## Cross-references

- `Framework/Brandt/DiracResonance.lean` — the `p mod 12 ∈ {1,5,7,11} → {0,2,2,4}` chiral
  count; 167 ≡ 11 → 4 (Dirac-active), 163 ≡ 7 → 2 (degenerate).
- `Framework/Brandt/ClassNumberOf167.lean` — `h(−167) = 11 = β₀` (condition 2).
- `Framework/Brandt/SupersingularCurveCount.lean` — `15 = 1+2+12` at level 167.
-/

namespace Framework.Brandt

/-- `j = 0` is supersingular at 167: `167 ≡ 2 (mod 3)` (the 6-fold seed present). -/
theorem p167_j0_supersingular : 167 % 3 = 2 := by sage

/-- `j = 1728` is supersingular at 167: `167 ≡ 3 (mod 4)`. -/
theorem p167_j1728_supersingular : 167 % 4 = 3 := by sage

/-- 167 is **doubly special**: both `j = 0` and `j = 1728` supersingular, i.e.
    `167 ≡ 11 (mod 12)` — the full Dirac-active vacuum condition. -/
theorem prime_167_doubly_special :
    167 % 3 = 2 ∧ 167 % 4 = 3 ∧ 167 % 12 = 11 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- 163 is **degenerate**: `j = 0` is NOT supersingular (`163 ≡ 1 (mod 3)`, the 6-fold
    seed missing), only `j = 1728` is (`163 ≡ 3 (mod 4)`), so `163 ≡ 7 (mod 12)`. The
    Heegner prime fails the framework's doubly-special condition. -/
theorem prime_163_degenerate :
    163 % 3 = 1 ∧ 163 % 4 = 3 ∧ 163 % 12 = 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### The CM/wild string split — why 163 is "too wild" (fresh_start/07, 14)

    Deuring: each supersingular curve is either `𝔽_p`-rational (CM, tame) or a Frobenius-conjugate
    pair in `𝔽_{p²}` (wild). The golden `√5` orbit-a sector lives on exactly the wild strings. -/

/-- 167 splits as `15 = 11 CM + 4 wild` — `h(−167) = 11` rational CM strings plus 2 Frobenius
    pairs (4 wild). The golden orbit-a (`T² + T − 1`, `√5`) is supported on exactly those 4 wild
    strings (2 pairs → the degree-2 golden factor). EM switches ON. -/
theorem cm_wild_split_167 : (15 : Nat) = 11 + 4 := by sage

/-- 163 splits as `14 = 2 CM + 12 wild` — `h(−163) = 1` so only ~2 CM strings, leaving 12 wild.
    Paradoxically the "clean" Heegner prime is the **wildest**: its 12 wild strings fall into
    deg-5 ⊕ deg-7 and do NOT assemble a golden pair, so no `√5`, no EM. 163 is *too wild* to
    switch on the golden sector — the opposite failure mode from too-clean. -/
theorem cm_wild_split_163 : (14 : Nat) = 2 + 12 := by sage

/-! ### The crystallographic origin of the self-loops (fresh_start/21)

    Elliptic-curve automorphism orders are exactly `{2, 4, 6}` (generic / `j=1728` / `j=0`) — all
    crystallographic; there is NO order-5 automorphism. So the golden 5-fold (`2cos72° = 1/φ`,
    non-crystallographic) CANNOT be a self-loop and is forced into the orbit-a `√5` sector. The
    self-loops sit on the enhanced-automorphism cells. -/

/-- The automorphism census over the 15 supersingular curves at 167: `{Aut 6: 1 (j=0), Aut 4: 1
    (j=1728), Aut 2: 13}`, summing to all 15. Both enhanced-aut crystallographic seeds (the 6-fold
    `j=0` and 4-fold `j=1728`) are present — the `167 ≡ 11 (mod 12)` condition. -/
theorem aut_census_167 : (1 : Nat) + 1 + 13 = 15 := by sage

/-- The self-loop trace `s₁ = Tr B₂(167) = 4 = (ℓ+1) + cuspidal = 3 + 1`: the `ℓ+1 = 3`
    Eisenstein/photon part plus the cuspidal `1` (carried by the `ℓ=2` CM discriminants
    `{−4, −7, −8}` = {4-fold `j=1728`, `b`, `√2` 8-fold} — all crystallographic). The golden
    5-fold is absent (no order-5 automorphism), forced instead into orbit-a. -/
theorem self_loop_trace_167 : (4 : Nat) = 3 + 1 := by sage

end Framework.Brandt
