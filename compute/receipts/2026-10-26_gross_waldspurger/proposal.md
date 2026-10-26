# exp_gross_waldspurger: proposal (written 2026-10-26 before any run)

## The hint, verbatim (register §C5, `dag/plans/2026-10-26_hints_register.md` l.720-745)

> LP l.1156-1163 and §0.4 #3: the weights are central values, nonnegative, one root number; "Gross's vector `e_D` has zero component on
> every root-number −1 orbit (the golden pair at 167 …)", measured 10-18 with no surviving script. Tom: "the golden pair … carries the
> matter and the root number −1". §0.4 #3: the positive combination is "the Davenport–Heilbronn shape that the collided pairs show".
> - QUESTION: At p = 167, 197 (reproducing the lost 10-18 measurement, with a receipt) and 5003: (a) is `w_f = c_p · L(f ⊗ θ_η, 1)/⟨f, f⟩`
>   with one constant `c_p` across all eigenforms f, and is `w_f = 0` on every root-number −1 form, including the golden pair at 167?
>   (b) the DH reading: at the level's off-line strip zeros (5003: Re 0.53–0.56, heights 7–11, per the 10-26 audit), how is
>   `𝒮_p(ρ) = Σ_f w_f L(f, ρ)` distributed over its terms: a few comparable dominant terms cancelling, as in a Davenport–Heilbronn
>   combination, or many?
> - HYPOTHESIS: (a) exact to working precision at all three levels, with zero weight on ε = −1 forms. (b) the off-line strip zeros are
>   where two or three high-weight terms have comparable modulus and opposite phase.
> - WHAT WOULD REFUTE IT: (a) any ε = −1 form with `w_f ≠ 0`, or a non-constant ratio `w_f / L(f ⊗ θ_η, 1)`; (b) the off-line zeros
>   showing no concentration (the top three terms below half of `Σ_f |w_f L(f, ρ)|`).

H42, H58, H57 read in §A. Tom (2026-10-26): "run c4 and c5 something is missing", "and nothing in the involution or sheet swap",
and (addendum) "yeah but its' the phi golden twist the other non golder should be there".

## Where the lost 10-18 measurement is (M3)

`new-physics/thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-18/defect_picture/README.md` l.36-49 (only the
README survives; `cm_touch.sage`, `cm_touch_X2000.*`, `orbits_root_numbers.*` are absent from the folder). It says what e_D was:
for the 149 FUNDAMENTAL discriminants |D| ≤ 2000 inert at 167 and 197, e_D = the sum of the reductions of the CM j-invariants of
discriminant D, i.e. the TRIVIAL class-group character, and it already names the reason: "this is Gross's formula,
⟨e_D, f⟩² ∝ L(f,1)L(f⊗χ_D,1), at forms with L(f,1) = 0". README l.14-22 gives the orbits: 167 golden pair (a₂ roots of x²+x−1,
ε = −1) and orbit-b (dim 12, ε = +1); 197: 197a1 (a₂ = −2, ε = −1), the quintic x⁵−5x³+x²+3x−1 (ε = −1), degree 10 (ε = +1).
So the 10-18 vanishing was never about the η row. Ch7 Link 14b: `thesis_final/07_mass_spectrum/chapter.md` l.1648.

## Derivation before computing (M1, M2)

Lean in hand: `exists_cusp_spectral_data_full` gives only w_f ≥ 0, Σ w_f = ⟨P,P⟩, λ_f(1) = 1, Deligne and S(n) = Σ w_f λ_f(n);
no W, no root number, no L-value. `StripLevel`/`DualRow` carry D as a separate field with `dual_window` and the theta law
θ_S(1/y) = −y²θ_D(y); nothing says D(n) = Σ_f w_f ε_f λ_f(n). `RowFamily.rowVec` is "class-group twists of the CM vector",
`hmass : cuspMass = 6`, `hc : c = 6`. The data: P_η = Σ_k ω^k e_{x_k} on the three D = −108 CM cells (sector_split, fricke_parity).

1. The CM order is O = ℤ[6ω] = ℤ[3√−3] (disc −108, conductor 6 in ℤ[ω]), h(O) = 3, O^× = ±1, so ⟨P_η,P_η⟩ = Σ_cells u = 3·2 = 6.
   Its ring class field is H = ℚ(ω, ∛2), Gal(H/ℚ) = S₃. η is a cubic (primitive, conductor 6) ring class character; θ_η is the
   weight-1 form of the 2-dim Artin rep ρ = Ind_K^ℚ η = the standard rep of S₃, L(η, s) = L(ρ, s) = ζ_{ℚ(∛2)}(s)/ζ(s), conductor
   108. (The scripts use exactly this: a_η = coefficients of ζ_{ℚ(∛2)}/ζ.)
2. The three CM points carry the permutation rep 1 ⊕ ρ of S₃. Frobenius at p (p ≡ 2 mod 3, inert) is a reflection, and the Brandt
   W = B(p) acts on the CM points as Frobenius (LP §7.14 row 1): it fixes exactly one CM point and swaps the other two (167: 7↔8,
   14 fixed; 20021: 25↔32, 1209 fixed). Hence W P_η = c·P_η̄ with |c| = 1, and
   D(1) = ⟨P_η, W P_η⟩ = c̄·Σ_σ η(σ)²·u = 0 because η² ≠ 1. Also D(n) = ⟨P_η, B(n)B(p)P_η⟩ = S(pn) (B(n)B(p) = B(np), p ∤ n).
   **Identity (I1):** Σ_{W=±1} w_f = (S(1) ± S(p))/2 = (6 ± D(1))/2 = 3 ± tr ρ(Frob_p)·(…) = 3: the 3/3 split is tr ρ(reflection) = 0,
   i.e. a_η(p) = 0 for p inert. For the trivial row P₀ (rep 1) and for every genus character (χ² = 1), W P_χ = ±P_χ: all mass in
   ONE sector. So "e_D blind to ε = −1" (10-18) and "η sees both halves equally" (today) are the two S₃ representations, 1 and ρ.
3. Gross–Waldspurger for P_η (Gross 1987 for maximal orders; Zhang 2001, Xue, Martin–Whitehouse 2009 for ring class characters of
   orders, η primitive, conductor prime to p): w_f = c_p · L(f ⊗ ρ, 1)/(f, f)_Pet, with c_p independent of f, where
   L(f⊗ρ, s) = L(f_K ⊗ η, s) has degree 4, Γ_ℂ(s)², conductor 108²·p² (ρ has no inertia invariants at 2, 3; at p the local factor is
   (1 − p^{−2s})^{−1}). **Its root number is +1 for every f** (the definite algebra ramified at p, ∞ is the one allowed by
   Tunnell–Saito; ε_p(f_K ⊗ η) = −1 for every Steinberg f since K_p is unramified). So GW predicts NO vanishing on ε_f = −1 forms;
   the hint's "w_f = 0 on ε = −1" is a statement about the trivial character only, where L(f_K ⊗ 1, s) = L(f, s)L(f ⊗ χ_K, s).
   Also L(f⊗ρ, s) = L(f/ℚ(∛2), s)/L(f, s) (base change to the cubic field): the η weight is the "new part" of f over ℚ(∛2).
4. Petersson norm: (f, f) = κ_p · L(Sym²f, 1) with κ_p independent of f (all f p-new Steinberg, a_p² = 1). So the test ratio is
   R_f = w_f · L(Sym² f, 1) / L(f ⊗ ρ, 1), predicted constant over all eigenforms (all embeddings) at fixed p.
5. Control with a fundamental discriminant (the 10-18 setting, reproduced): x₁ = the j = 0 cell (D = −3, the cell with |R^×| = 6).
   Gross: w_f(x₁) = c'_p L(f,1)L(f⊗χ₋₃,1)/(f,f), zero on ε_f = −1. **Identity (I2), derived:** P₀ (sum of the three conductor-6
   points) = (T₃ − 1)·T₂·x₁/3 up to the unit normalisation (2 inert: T₂ x₁ = 3 x₂, the unique conductor-2 point; 3 ramified:
   T₃ x₂ = x₂ + (three conductor-6 points)). Hence w_f(P₀) = κ·a_f(2)²(a_f(3) − 1)²·w_f(x₁) with κ independent of f.

## What I will compute

(a) At p = 167, 197 (exact Sage: `BrandtModule(p)`, CM cells by the `build_level.sage` method, Hecke decomposition over ℚ):
  per orbit and per embedding, w_f for P_η, P₀, x₁ (exact in the Hecke field); ε_f = W eigenvalue; L(f⊗ρ, 1), L(f,1)L(f⊗χ₋₃,1),
  L(Sym²f, 1) by PARI `lfun` from Euler factors (coefficients a_f(n) from PARI `mf`), each L-function's functional equation checked
  by `lfuncheckfeq`; the ratios R_f (η), R'_f (x₁), and identity I2 exactly. At 5003: not computable (417 forms, ~10⁶ coefficients
  each); there I test only the W-sector/mass identities. Then the hint's (a) as stated, and the corrected statement.
(b) At 5003, the four off-line zeros of Λ_S (sector_split `zeros_5003.json`: 0.534+7.201i, 0.557+8.648i, 0.560+9.825i,
  0.470+10.725i): t_f = w_f Λ(f, ρ) = Σ_n S_f(n)[G(ρ,n) + ε_f G(2−ρ,n)], G(s,n) = (√p/2π)^s Γ(s, 2πn/√p) n^{−s}, with
  S_f(n) = w_f a_f(n) = ⟨B(n)x, Π_f x⟩ from the CM columns of B(n) (theta series, n ≤ 800) and the eigenprojectors of the cached
  B_q (q ≤ 43, `exp_hecke_generator/level_5003.npz`). Check Σ_f t_f = Λ_S(ρ) ≈ 0 and the sector sums Λ^±(ρ). Statistics: top-1/2/3
  share of Σ|t_f|, participation ratio (Σ|t_f|)²/Σ|t_f|², number of terms to reach half of Σ|t_f|; controls: the three on-line
  zeros below the front (2.82, 4.54, 6.13) and 20 random points with Re ∈ [0.45, 0.6], Im ∈ [7, 11]. One point checked with mpmath.
(c) Tom's involution question, made precise:
  (c0) The three candidate involutions: (i) W (Fricke/Atkin–Lehner, Frobenius on CM points); (ii) s ↔ 2−s; (iii) the record's sheet
     swap = Wick = Frob₂ on ℚ(ζ₅) (LP l.1028-1040; register H59), and Tom's "phi golden twist" = √5 ↦ −√5.
  (c1) At 167 and 197: η mass by Hecke orbit, field, W sign (exact). Is golden/non-golden the same split as W = −1 / W = +1?
  (c2) Exact: the golden pair's a₂ are the ζ₅ Gauss periods ζ+ζ⁴ = 1/φ, ζ²+ζ³ = −φ (both roots of x²+x−1); Frob₂ (ζ ↦ ζ²) swaps
     them. Derived: w_{σf}(P_η) = σ(w_f(P_η)) for σ fixing ω (P_η has ℚ(ω) coefficients, Π_f is defined over the Hecke field), so the
     golden twist maps the golden weights to each other: (3/2)(1 + 1/√5) ↔ (3/2)(1 − 1/√5). Check exactly, and check the same
     Galois equivariance on every orbit at 167, 197 (and for P₀, x₁).
  (c3) At 197 and 5003: which orbits carry the W = −1 half; is any Hecke field ⊇ ℚ(√5) (subfields at 167, 197; at 5003 the exact
     factorisation of the T₂ characteristic polynomial from the integer matrix B₂, quadratic factors with discriminant 5·□)?
  (c4) Compositions: W preserves every weight (w_f(Wx) = w_f(x), W self-adjoint and scalar on f); the level FE is
     Λ(2−s; x, y) = Λ(s; x, Wy), i.e. (ii) ∘ (i) = identity on the window data (each L(f,s) has sign ε_f = its W eigenvalue). Check
     numerically on Λ_S at 5003 from the t_f's.
  (c5) D(N₀) = 4: S(n) sees only the σ-invariant (circulant) part of the 3×3 CM block of B(n), D(n) only its σ-twisted (Hankel)
     part (derivation: Σ_{j,k} η(j−k)H(j+k) = 0 and Σ_{j,k} η(j+k)C(j−k) = 0 for 3 ∤ 2). So D(n) = 0 for n < N₀ is "B(n) commutes with
     the class-group action on the CM points", and D(N₀) is the first element of norm N₀ that conjugates the embedding
     (orientation-reversing). Compute D(N₀), S(N₀), the CM block of B(N₀), and m = 108N₀ − p at ~30 primes p ≡ 2 mod 3 in [150, 3000],
     including levels where N₀ is a norm from O (a_η(N₀) ≠ 0, e.g. N₀ = 7 at p ∈ (648, 756)). Look for the count behind 4.

## Pre-registered readings (pass / fail)

(a-hint) The hint as stated: PASS if R_f is constant AND w_f(P_η) = 0 on every ε_f = −1 form. My derivation predicts it FAILS on the
  second clause (golden weights (3/2)(1 ± 1/√5) ≠ 0, already measured) and holds on the first.
(a-GW) The corrected statement: PASS if R_f (η, via L(f⊗ρ,1)) is constant over all f at 167 and at 197 to relative 1e−6 (after FE
  checks pass), and R'_f (x₁) constant on ε = +1 with w_f(x₁) = 0 exactly on ε = −1, and I2 exact. FAIL (refutes my reading) if R_f
  varies by more than 1e−3 relative across f at either level, or if I2 fails.
(b) DH concentration: PASS if at ≥ 3 of the 4 off-line zeros the top three |t_f| exceed half of Σ|t_f| (the hint's own threshold)
  AND the controls do not show it. FAIL if the top three are below half at ≥ 3 of 4 zeros, or if the controls show the same
  concentration (then concentration is not a property of the zeros).
(c1) PASS (as derived) if the W = −1 mass is exactly 3 at 167, 197 and (float) 5003; "golden = W = −1" is then a dimension accident at
  167 and false at 197 unless a ℚ(√5) orbit appears there.
(c2) PASS if σ: √5 ↦ −√5 maps w_{f₊} to w_{f₋} exactly and the golden a₂ are the ζ₅ periods; FAIL if the golden weights are not
  Galois conjugate.
(c3) Reported as found. Tom's expectation ("a non-golden partner carrying the other half", and the same structure at other levels)
  is refuted if no ℚ(√5) orbit exists at 197/5003 or if the ε = −1 half is not carried by a single conjugate pair.
(c4) PASS if (ii)∘(i) acts as the identity (|Λ_S(2−s) − Λ_{x,Wx}(s)| at machine precision) and W leaves every weight unchanged.
(c5) "D(N₀) = 4 always" is refuted by any prime with D(N₀) ≠ 4; any formula found is tested on primes not used to find it.

## Data (read-only; nothing copied into rh-lean)

* Sage `BrandtModule(p)` rebuilt here for 167, 197 and the c5 survey.
* `scratchpad/exp_hecke_generator/level_5003.npz` (B_q q ≤ 43, Wperm, CM) and `level_5003.json`.
* `scratchpad/exp_sector_split/zeros_5003.json` (Λ_S zeros), `rows_*.npz` where used.
* `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (S, D rows to large n; read-only check of the
  rebuilt CM columns).
Writes only in `scratchpad/exp_gross_waldspurger/`. Budget about 2 h; machine load checked before each heavy step.
