# mass_congruence: modulo each mass prime the matter is the photon, and the twist mod 5040 is rigid (2026-12-14)

Tom, 2026-12-14: "Yes, build it" (the brief: modulo each mass prime the shtuka's matter is the photon at every prime,
and this rigidity rules out the 5040 twist; "unified number theory on the shtuka, every rank 8k and every prime; no
levels"; standing rule: "put it all in the tree").

The Lean is in the tree, not here: `Vendor/Whole/Dec14/MassCongruence/MassCongruence.lean`, module
`Vendor.Whole.Dec14.MassCongruence.MassCongruence`, namespace `RH.MassCongruence`. It imports `Mathlib`,
`RH.ShtukaMassLaw` and `RH.ShellDoor` (with `RH.RhoDelta` through it). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`).
It compiles clean with `lake env lean` and builds with
`lake build Vendor.Whole.Dec14.MassCongruence.MassCongruence`.

`Axioms.lean` here prints the axioms of its 45 theorems into `axioms.out`. There is no `sorry`.
- 42 depend on `[propext, Classical.choice, Quot.sound]`.
- `eleven_pow_ne` and `pow_eq_one_of_coprime` depend on `[propext, Quot.sound]`.
- `pow_twelve_mod_blocks` depends on `[propext]`.

It is not yet in `Vendor.lean` (`scripts/mk_roots.sh`), `dag/backlog.tsv`, `scripts/intake_modules.tsv` or
`scripts/viewer.py`. Those are shared files, left to the parent session.

Receipt: `compute/receipts/2026-12-14_mass_congruence/` (script `compute/sage/mass_congruence/mass_congruence.py`),
**VERDICT: positive**.
- Every one of the 1151 nontrivial characters mod 5040 is killed by a prime `p ≤ 23`. This holds for 691 with `Δ`,
  3617 with `E₄Δ`, and the five other primes of the rank-24 mass, at both primes of `ℚ(ζ₁₂)` over each.
- The largest first-failure prime is 23 everywhere.

## Sources (file and line)

| what | where |
|---|---|
| `massNum_dvd_cuspDet` (mass numerator ∣ cusp determinant) | `Vendor/Whole/Dec14/ShtukaMassLaw/ShtukaMassLaw.lean:337` |
| `trace_adjugate_eq_prod` (cusp determinant = product of gaps when `χ_L` splits) | same file `:293` |
| `cuspOp`, `cuspDet`, `nbrZ` | same file `:149`, `:152`, `:381` |
| `shtuka_mass_law` (every rung `8k`, every `p`) | same file `:392` |
| `aut16`, `mass16_num` (= 691), `rank16_mass_law`, `rank16_genus_law` | same file `:422`, `:444`, `:450`, `:463` |
| `not_dvd_one_add_sq`, `N16_sub_lam16`, `bracket_four`, `rank16_ramanujan` | same file `:486`, `:496`, `:502`, `:510` |
| `niemeierAut`, `niemeier_mass_law` | same file `:539`, `:551` |
| `RH.ExchangeCoupling.N16`, `lam16`, `gap_dvd_691` | `Vendor/Whole/Dec13/ExchangeCoupling/ExchangeCoupling.lean:107`, `:109`, `:220` |
| `rank16Matter`, `photonPoly_16_sub_rank16Matter` | `Vendor/Whole/Dec14/Rank24Ladder/Rank24Ladder.lean:110`, `:116` |
| `ramanujan_of_leech_int`, `eisenstein3617_of_bw_int` | same file `:284`, `:306` |
| `WovenAt`, `WovenAt5040`, `Mend`, `wovenAt5040_iff`, `tear`, `deligneDelta_iff_mend` | `Vendor/Whole/Dec13/RhoDelta/Fabric.lean:211`, `:241`, `:246`, `:263`, `:287`, `:314` |
| `signChar`, `twist`, `twist_apply`, `trace_twist_frob` | `Vendor/Whole/Dec13/RhoDelta/AdmissibleFields.lean:112`, `:161`, `:171`, `:220` |
| `cyc`, `cyc_spec`, `galChar`, `galChar_apply`, `twist_eq_of_shells`, `tear_ramified_at_three` | `Vendor/Whole/Dec14/ShellDoor/ShellDoor.lean:144`, `:148`, `:159`, `:163`, `:313`, `:333` |
| `frob_rootOfUnity` | `Theorems/Thm_RH_GluedGenus_frob_rootOfUnity.lean:29` |
| `IsFrobeniusAt`, `rank16` | `Definitions/Def_U64_GluedGenus.lean:271`, `:360` |
| `d16Neighbours`, `WardBalanced16` | `Definitions/Def_U64_Congruence691.lean:34`, `:46` |
| `RH.Rank16Holonomy.tau`, `DeligneDelta` | `Definitions/Def_U64_Rank16Defs.lean:104`, `:158` |
| `RH.LeechLock.tau`, `f16` | `Vendor/Whole/Nov17/LeechLock.lean:514`, `:726` |
| Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_modEq` | Mathlib `NumberTheory/LSeries/PrimesInAP.lean:463` |
| the `rho_delta` and `shell_door` notes | `../../plans_2026-12-13/rho_delta/NOTES.md`, `../shell_door/NOTES.md` |

## Theorems

**1. Matter ≡ photon modulo every mass prime.**

| theorem | statement |
|---|---|
| `massPrime_dvd_cuspDet` | for a reciprocal integer gluing, any divisor `ℓ` of the mass numerator divides `Tr adj(N·I − B)` |
| `massPrime_dvd_prod_gaps` | with integral cusp spectrum (`χ_L = X·∏(X − μ)`, `μ ∈ ℤ`), `ℓ` divides the product of the gaps |
| `exists_matter_congr` | for a prime `ℓ` of the mass numerator, some gap `μ` has `N − μ ≡ N (mod ℓ)`: a matter mode is the photon mod `ℓ` |
| `shtuka_matter_congr`, `shtuka_siegel_matter_congr` | the same on every rung `8k` of `Shtuka`, at every prime `p`, with `N = photonCount (8k) p`; with Siegel's formula as a hypothesis, for every prime of the numerator of `siegelMass (8k)` |
| `rank16_matter_eigen` | `(b, −c)` is an eigenvector of a 2-class gluing with eigenvalue `N − b − c` |
| `rank16_matter_congr` | rank 16, any reciprocal gluing, any `p`: `N − (b + c) ≡ N (mod 691)` |
| `rank16_genus_matter_congr` | the tree's genus `rank16 nbrOdd` under `WardBalanced16`, every prime: `d16Neighbours p − (b + c) ≡ d16Neighbours p (mod 691)`, from the counts |
| `exchange_matter_congr` | in `RH.ExchangeCoupling`'s form: `N16 p − lam16 p t = 691k` when the matter has the `Δ`-block shape with trace `t` |
| `niemeier_matter_congr` | rank 24, integral cusp spectrum: each of 131, 283, 593, 617, 691, 3617, 43867 divides a gap |

**2. The trace form.**

| theorem | statement |
|---|---|
| `congr_of_gap` | `691 ∣ [4]_p(1 + p¹¹ − t)` and `p ≢ −1 (mod 691)` give `t ≡ 1 + p¹¹ (mod 691)` |
| `trace_congr` | a reciprocal gluing with row sums `N₁₆(p)` and matter `rank16Matter t p` gives `t ≡ 1 + p¹¹ (mod 691)` for `p ≢ −1` |
| `d16Neighbours_eq_photonPoly`, `genus_trace_congr` | the same on the tree's genus, with the `Δ`-block shape `hshape` of its counts |

The congruence needs only the shape of the matter eigenvalue. The value `t = τ(p)` (Chenevier–Lannes) is not used.
At `p ≡ −1 (mod 691)` both `1 + p` and `1 + p¹¹` vanish mod 691, and nothing is obtained.

**3. Twist rigidity.**

| theorem | statement |
|---|---|
| `pow_twelve_mod_blocks`, `pow_twelve_mod`, `units_pow_twelve` | `u¹² = 1` for every unit mod 5040 (`decide +kernel` over the 5040 residues, in 70 blocks of 72) |
| `eleven_pow_ne`, `exponent_units5040` | 11 has order 12; `Monoid.exponent (ZMod 5040)ˣ = 12` |
| `pow_eq_one_of_coprime`, `dirichlet_pow_twelve` | `χ(p)ᵉ = 1` for `p` prime to the modulus; mod 5040, `χ(p)¹² = 1` |
| `eq_one_of_sub_one_mem` | in a domain, `ζᵉ = 1`, `ζ ≡ 1 (mod I)`, `e ∉ I` give `ζ = 1` |
| `exists_prime_crt` | Dirichlet with CRT: a prime `p ∉ S`, `p ≡ a (mod N)`, `p ≡ 1 (mod ℓ)` |
| `eq_one_of_prime_one_mod` | a character with `χ(p) = 1` at the primes `p ≡ 1 (mod ℓ)`, `p ∤ N`, outside `S` is trivial |
| `twist_rigid` | `R` a domain, `I ≠ ⊤`, `ℓ ∈ I` an odd prime prime to `N`, units of exponent dividing `e`, `ℓ ∤ e`: if `aₚ` and `χ(p)aₚ` are both `≡ 1 + p^m (mod I)` at those primes, `χ = 1` |
| `twist_rigid_691` | the same for `χ` mod 5040, `𝔭 ∋ 691` proper (a prime of `ℤ[ζ₁₂]` over 691), `1 + p¹¹` |
| `twist_rigid_691_field` | in a field of characteristic 691 (`𝔽_{691^f}`), with equalities |
| `twist_rigid_3617` | the same with 3617 and `1 + p¹⁵` |
| `ladderPrimes`, `ladderPrimes_spec`, `twist_rigid_ladder` | for each `(ℓ, w)` in 691/12, 3617/16, 43867/18, 283/20, 617/20, 131/22, 593/22, with `1 + p^{w−1}` |
| `two_sub_dvd`, `not_int_dvd_two`, `not_int_dvd_four` | helpers: at `p ≡ 1 (mod ℓ)`, `ℓ ∣ 1 + p^m − x` gives `ℓ ∣ 2 − x`; an odd prime divides neither 2 nor 4 |
| `twist_rigid_int` | characteristic 0, integer traces `a`, `b` with `b(p) = χ(p)a(p)`, both `≡ 1 + p^m (mod ℓ)` at those primes: `χ = 1` (no condition on the exponent; `b = ±a` and `−` gives `ℓ ∣ 4`) |

**4. On `Gal(ℚ̄/ℚ)`, and the join.**

| theorem | statement |
|---|---|
| `prime_not_dvd_5040` | a prime outside `{2, 3, 5, 7}` does not divide 5040 |
| `cyc_frob` | at a Frobenius element over `p ∤ 5040`, `RH.ShellDoor.cyc σ = p` |
| `trace_twist_galChar_frob` | `tr (ρ ⊗ galChar χ)(σ) = χ(p) · tr ρ(σ)` there |
| `twist_rigid_galois` | if `ρ` and `ρ ⊗ galChar χ` are woven to integer traces obeying `ℓ ∣ 1 + p^m − ·` at the primes `p ≡ 1 (mod ℓ)` outside `S`, and Frobenius elements exist there, then `χ = 1` |
| `tear_breaks_mass_congruence` | if `ρ` is woven to such integer traces, the tear `ρ ⊗ χ₋₃` is not (for `ℓ ≠ 2, 3`) |
| `not_neg_one_of_one` | `p ≡ 1 (mod 691)` gives `p ≢ −1 (mod 691)` |
| `mend_of_single_character` | the join, below |
| `deligneDelta_of_single_character` | the join with continuity gives `DeligneDelta ℓ` |

**5. The other rungs.**

| theorem | statement |
|---|---|
| `ramanujan_of_leech` | `691 ∣ 1 + p¹¹ − τ(p)` for the record's `RH.Rank16Holonomy.tau`, from `r_Λ(p) ∈ ℤ` and the two `τ`'s agreeing at `p` |
| `leech_twist_rigid` | weight 12: with `Θ_Λ` integral at the primes and `a(p) = τ(p)`, an integer `b = χa` obeying the 691 congruence forces `χ = 1` |
| `bw_twist_rigid` | weight 16: the same with `Θ_BW`, `E₄Δ` and 3617 |

## The join to the open node, exactly

`RH.RhoDelta.deligneDelta_iff_mend` makes `DeligneDelta ℓ` the same as a continuous `ρ` with `WovenAt5040 ρ S` and
`Mend ρ S`. `mend_of_single_character` assumes:
1. `hwov`: a `ρ : Gal(ℚ̄/ℚ) → GL₂(ℚ̄_ℓ)` woven to the genus's matter trace `t : ℕ → ℤ` at every prime outside `S`;
2. `hW`, `hshape`: the tree's genus under `WardBalanced16` (Kneser's counts and reciprocity at the odd primes, a
   hypothesis on `nbrOdd`), with its matter eigenvalue `d16Neighbours p − (b + c)` of the `Δ`-block shape
   `rank16Matter (t p) p`. This is the shape of Chenevier–Lannes, not the value;
3. `htwist`, the twist ambiguity as one character: `t(p) = χ(p)τ(p)` in `ℚ̄_ℓ` for one Dirichlet character `χ` mod 5040,
   at the primes `p ∤ 5040` outside `S`;
4. `hram`: Ramanujan's congruence for `RH.Rank16Holonomy.tau` at the primes `p ≡ 1 (mod 691)` outside `S`.

It concludes that `χ = 1`, that `t = τ` at the primes `p ∤ 5040` outside `S`, and `WovenAt5040 ρ (S ∪ {2,3,5,7})` and
`Mend ρ (S ∪ {2,3,5,7})`. With continuity it concludes `DeligneDelta ℓ`.

**What the rigidity does and does not do.**
- It turns "the genus's matter trace is `τ` up to one character mod 5040" into "it is `τ`", using only the mass law
  and Ramanujan's congruence. That is the whole content of the step.
- The input is the gluings, as hypotheses: the matter eigenvalue's shape with an unknown integer trace, which the mass
  law then constrains.
- If the full Chenevier–Lannes spectrum is cited (`CLSpectrum`, the value `t = τ`), `htwist` holds with `χ = 1` and the
  rigidity is not needed.
- In Galois form (`twist_rigid_galois`) it is a uniqueness statement, the companion of `RH.ShellDoor.twist_eq_of_shells`.
  If `ρ` and `ρ ⊗ χ` both carry integer traces obeying the mass congruence, the twist is trivial. The shell door pins the
  twist by inertia at 2, 3, 5, 7; this pins it by Frobenius traces at the unramified primes.
- The tear `ρ ⊗ χ₋₃` is told apart from `ρ` by the congruence (`tear_breaks_mass_congruence`), as by ramification at 3
  (`tear_ramified_at_three`).
- **It does not produce a representation.**

**What remains of `DeligneDelta` after this.**
- (a) **Existence.** A continuous `ρ` woven to the genus's integer matter trace `t` at every prime outside a finite set:
  the two-dimensional Galois side of the genus's matter. The tree does not have it. grh-compact attaches
  representations only over fields containing `ζ₅₀₄₀`, which gives at best `WovenAt5040` for a `ρ` with traces `τ`, not
  traces `t` at every prime (`../../plans_2026-12-13/rho_delta/NOTES.md`).
- (b) **The single-character relation** `t(p) = χ(p)τ(p)` at every prime. Agreement over `ℚ(ζ₅₀₄₀)` plus Schur's lemma
  would give a relation of this kind between two absolutely irreducible representations. That route needs a
  representation with traces `τ` at all primes, which is `DeligneDelta` itself. So (b) is not available from what the
  tree has, unless the genus's trace is identified with `τ` up to a twist by another route.
- (c) **Cited inputs:** Kneser's counts and reciprocity at the odd primes (`WardBalanced16`); the `Δ`-block shape of the
  rank-16 matter; Ramanujan's congruence for `RH.Rank16Holonomy.tau`.
  - The tree derives that congruence for `RH.LeechLock.tau` from the integrality of `Θ_Λ` (`ramanujan_of_leech_int`),
    or from the `Δ` block (`rank16_ramanujan`).
  - I found no theorem equating the two `τ`'s; `ramanujan_of_leech` takes their agreement as a hypothesis.

## What is proved, what is cited or only an identification

**Proved** (no hypotheses beyond the ones stated):
- the matter ≡ photon congruences from the mass law, at every rung and every prime, for every reciprocal integer gluing;
- the trace form from the shape;
- the 12-exponent of `(ℤ/5040)ˣ`;
- the root-of-unity lemma;
- the Dirichlet/CRT step, from Mathlib's Dirichlet theorem;
- the twist rigidity, in the ideal, field and characteristic-0 integer forms;
- `cyc` at Frobenius and the twist's trace;
- the Galois-form rigidity, the tear statement and the join, all as implications.

**Cited, as hypotheses:**
- the gluings and their reciprocity (Kneser);
- the integral cusp spectrum (`hs`; at rank 24 and `p = 2` it is Nebe–Venkov's table, as in
  `RH.ShtukaMassLaw.rank24_two_consistency`);
- Siegel's mass formula, in `shtuka_siegel_matter_congr`;
- the `Δ`-block shape of the rank-16 matter (Chenevier–Lannes);
- Ramanujan's congruence for `RH.Rank16Holonomy.tau`;
- the existence of Frobenius elements at each prime, in `twist_rigid_galois` and `tear_breaks_mass_congruence`;
- that `Θ_Λ`, `Θ_BW` count vectors, so their coefficients are integers;
- integrality of the coefficients of `E₄Δ` at the primes;
- the Eisenstein congruences at weights 18, 20, 22 (hypotheses of `twist_rigid_ladder`);
- Deligne's `ρ_Δ`. It is not assumed anywhere here; the join concludes it from (a) and (b).

**Only an identification:**
- "a prime of `ℤ[ζ₁₂]` over 691". `twist_rigid` is stated for any domain and any proper ideal containing `ℓ`; `ℤ[ζ₁₂]`
  and its primes are not constructed in Lean.
- "the genus's matter trace". It is the `t` of `hshape`.
- "the twist ambiguity grh-compact leaves". It is `htwist`, or the twist `ρ ⊗ galChar χ` in `twist_rigid_galois`.

## Not done

- The congruence at `p ≡ −1 (mod 691)` does not follow from the mass law, because the factor `1 + p` vanishes there.
  The rigidity does not need it: it uses only the primes `p ≡ 1 (mod ℓ)`.
- Composition of twists (`(ρ ⊗ χ₁) ⊗ χ₂ = ρ ⊗ χ₁χ₂`) is not formalised. So "at most one twist of `ρ` obeys the
  congruence" is stated only as "`ρ` and `ρ ⊗ χ` both obey it ⇒ `χ = 1`".
- `signChar` (the tear's character) is not identified with `galChar` of a Dirichlet character mod 5040. The tear has its
  own theorem.
