# Reconciliation: the ward_identity receipt against the Lean statements and the map (2026-10-26)

Read-only. Paths are relative to `/Users/tomblackburn/Developer/rh-lean` unless they start with `new-physics/`.
Abbreviations:
- HLO = `intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean`. It is byte-identical to
  `new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean`.
- PR = `intake/raw/openai_bridge/lean/OAI/Bridge/PhotonRenorm.lean`. It is identical to the openai-math source. The
  brandt_bridge copy `intake/raw/brandt_bridge/BrandtBridge/PhotonRenorm.lean` (= `new-physics/brandt_bridge/...`) differs
  only in namespace and `Lstar := Leta0 s * E s` (l.171). In that copy every line number is +3 (E l.92, ward l.139,
  ward_one l.153, E_eq_photon_div_ward l.161).
- WG = `intake/raw/openai_bridge/lean/OAI/Bridge/WardGrassmann.lean`.
- PS = `.../OAI/Bridge/PhotonSector.lean`.
- PL = `.../OAI/Bridge/PhotonLevel.lean`.
- PLCM = `.../OAI/Bridge/PhotonLevelCM.lean`.
- PT0 = `.../OAI/Bridge/PhotonTargetEta0.lean`.
- PWC = `intake/raw/thesis_rh/lean_rh_final/RHClose/PhotonWardCentering.lean`.
- IQP = `.../RHClose/InvoluteQToP.lean`.
- BT = `Definitions/Def_RH_BrandtTower_Tower.lean`.
- LP = `LIVE_PROOF.md` on `main`.
- Receipt = `compute/receipts/2026-10-26_ward_identity/{proposal,RESULTS}.md`, on branch `exp/ward-identity` only (read
  with `git show`).

How the signatures were checked: the lean-lsp server covers the repository (hover on `BT` l.60 and l.71; `lean_verify`
on the sealed `S_RH_BrandtTower_T_level_pow_mul`: standard axioms). It does not cover `intake/`, where hover and
declaration lookups fail. For those, scratch `#check`/`#print` files were run with `lake env lean` against the built
source trees: brandt_bridge (PhotonRenorm, PhotonSector), thesis lean_rh_final (HeckeLOperator) and openai-math
(WardGrassmann). Every signature quoted below matches the elaborated one. `#print axioms` on `heckeL_photon_zeta`,
`E_eq_photon_div_ward`, `ward_one` and `frullani` gives [propext, Classical.choice, Quot.sound]. The scratch files are
`check*.lean` in this folder.

---

## (a) `HeckeLOperator.heckeL_photon_zeta`: what the Lean says

The structure `HeckeTower H N` (HLO l.66–80) has these fields: `T : ℕ → Matrix (Fin H) (Fin H) ℤ`, `T_one`, `commute`,
`multiplicative` (on coprime indices only), `recursion` at primes `p ∤ N`, `nonneg`, and
`ward_prime : ∀ p, Nat.Prime p → ¬ p ∣ N → T p *ᵥ (fun _ => 1) = ((p : ℤ) + 1) • (fun _ => 1)` (l.78–79).
There is no field about `T N`, the level index. `photon H := fun _ => 1` (l.85).

`heckeL` (l.213–214, verbatim):
```
noncomputable def heckeL (S : HeckeTower H N) (s : ℂ) : Matrix (Fin H) (Fin H) ℂ :=
  ∑' n : ℕ, if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0
```
`sigmaRestricted N n := if Nat.Coprime n N ∧ 0 < n then σ₁(n) else 0` (l.217–218).

`sigmaRestricted_eq_zeta` (l.312–314):
`LSeries (sigmaRestricted N) s = (1 - N^(-s)) * (1 - N^(1 - s)) * (ζ s * ζ (s - 1))`, assuming `N` prime and
`2 < s.re`.

`heckeL_photon_zeta` (l.413–417, verbatim):
```
theorem heckeL_photon_zeta (S : HeckeTower H N) (hN : Nat.Prime N) (s : ℂ) (hs : 2 < s.re) :
    heckeL S s *ᵥ (fun _ => (1 : ℂ)) =
      ((1 - (N : ℂ) ^ (-s)) * (1 - (N : ℂ) ^ (1 - s)) * (riemannZeta s * riemannZeta (s - 1))) •
        (fun _ => (1 : ℂ))
```
What this says:
- The object is the all-ones eigenvalue of the series over n coprime to N only. The level index and all its multiples
  are excluded: this is the p-removed series.
- The level is any prime N, for any tower. HLO l.44–46: "No inhabitant `HeckeTower 15 167` is constructed".
- The factor at N is `(1 − N^{−s})(1 − N^{1−s})`. This is exactly `PhotonRenorm.photonPoly N s`, by `photonPoly_eq`
  (PR l.123–125).
- The half-plane is Re s > 2 only. Nothing in Lean speaks of s = 1 for this object.

## (b) `PhotonRenorm`: what E is

Verbatim from PR:
- l.47–48: `def heckePoly (a : ℝ) (p : ℕ) (s : ℂ) : ℂ := 1 - (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2`
- l.87–89: docstring "The Euler factors at `2` and `3` of the CM(−108) photon target:
  `E(s) = (1 + 2·4^{−s}) (1 − 3^{−s} + 3·9^{−s})`."; definition `def E (s : ℂ) : ℂ := heckePoly 0 2 s * heckePoly 1 3 s`
- l.91: `theorem E_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : E s ≠ 0`
- l.73–74: `theorem heckePoly_ne_zero {a : ℝ} {p : ℕ} (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) {s : ℂ} (hs : 1 / 2 < s.re) : heckePoly a p s ≠ 0`
- l.120: `def photonPoly (p : ℕ) (s : ℂ) : ℂ := heckePoly ((p : ℝ) + 1) p s`
- l.123–124: `photonPoly p s = (1 - p^(-s)) * (1 - p * p^(-s))`
- l.128 and l.132 (`heckePoly_two`, `heckePoly_three`): `heckePoly 0 2 s = photonPoly 2 s + 3·2^{−s}` and
  `heckePoly 1 3 s = photonPoly 3 s + 3·3^{−s}`
- l.136: docstring "The Ward factor at `ℓ`: Eisenstein photon over CM photon."; definition
  `def ward (a : ℝ) (p : ℕ) (s : ℂ) : ℂ := photonPoly p s / heckePoly a p s`
- l.150: `theorem ward_one (a : ℝ) {p : ℕ} (hp : p ≠ 0) : ward a p 1 = 0`
- l.158–159: `theorem E_eq_photon_div_ward {s : ℂ} (hs : 1 / 2 < s.re) (h2 : ward 0 2 s ≠ 0) (h3 : ward 1 3 s ≠ 0) : E s = photonPoly 2 s / ward 0 2 s * (photonPoly 3 s / ward 1 3 s)`
- l.168: `def Lstar (s : ℂ) : ℂ := LFunction η₀ s * E s`. The brandt copy (l.171) uses `Leta0 s * E s`, where
  `Leta0 = ζ · L(χ₋₃)` (brandt PhotonSector l.250).
- l.174–180: `RenormalizedTower` has fields `R`, `Rreg : ℕ → ℂ → ℂ`, which are abstract functions with no Brandt data,
  converging to `regularizedL η₀ s * E s`.

What these say:
- E is a function of s alone. It is the product of two Ramanujan Hecke polynomials with (a, ℓ) = (0, 2) and (1, 3).
- In Lean, E is a factor of exactly one object, `Lstar = L(η₀)·E`, and through it the limit of `RenormalizedTower`.
  The docstring places it on the "CM(−108) photon target". The module docstring (PR l.6–10, 21–27) speaks of the
  "trivial-character CM levels at p ≡ 2 mod 3 (CM point of discriminant −108, P₁ the all-ones vector on the CM orbit)"
  and the Epstein sum over discriminant −108. That CM row appears only in prose. No Lean object here is a Brandt
  matrix, a BrandtTower or a CM row.
- "Photon polynomial over the Hecke polynomial" is the definition of `ward` (l.136). The photon polynomial is
  `photonPoly ℓ = (1 − ℓ^{−s})(1 − ℓ^{1−s})`, the local factor of 1/(ζ(s)ζ(s−1)). The Hecke polynomial is
  `heckePoly a ℓ`.
- `E_eq_photon_div_ward` follows from the definitions by `field_simp`: heckePoly = photonPoly / ward.
- `ward_one` holds because `photonPoly p 1 = 0`: the factor (1 − p^{1−s}) vanishes at s = 1, for every p ≠ 0.

## (c) `PhotonSector`, `PhotonLevelCM.photonLevel`, `PhotonTargetEta0`: what "photon" means there

- `PhotonTarget` (PL l.293–299) is "a weight-1 theta with constant term". Its fields are `b`, `Q`, `B`, `b_bound`, and
  `fe : θ_b(1/y) = y·θ_b(y)`. `completed` (PL l.307–309) carries `b 0/(s − 1) − b 0/s`: the pole is at s = 1 and the
  centre is ½.
- `photonTargetEta0` (PT0 l.292; docstring l.5–8) is "the `ℤ[ω]` lattice theta at level `Q = 3`, with `b(n) = r(n)/6`".
  `photonTarget_eta0_L` (PT0 l.557–558): `photonTargetEta0.L s = LFunction η₀ s` for s ≠ 0, 1, and
  L(η₀) = ζ(s)L(s, χ₋₃).
- `PhotonLevel T` (PL l.357–367) has fields `S`, `q`, `N`, `window : S n = 6 * T.b n` for n < N, `diff_bound`, and
  `fricke : θ_S(1/y) = y²·θ_S(y)` (weight 2). `M` (PL l.375–377) carries `S 0/(s − 2)`: the centre is 1.
- `photonLevel j` (PLCM l.293–307) is built from `S := levelCoeff j` with `q := 3j`, `N := j`, and
  `θ_S = 36 θ_b(t/√j) θ_b(t√j)` (docstring l.13–16). It is a product of two lattice thetas. It is not a Brandt module,
  and it involves no Hecke matrix and no all-ones vector.
- `PS.photon_LSeries` (PS l.39–40): `LSeries (fun n => σ₁ n) s = ζ s * ζ (s − 1)` on Re s > 2. It is the bare σ₁ series:
  no level factor and no Brandt object. The docstring's "at every level" (l.16) is prose.
- PS l.18–19 (the docstring of `PhotonTower`): "`regularizedL η₀ = (s − 1)·L(η₀, s)` … with the photon's pole at `s = 1`
  removed." In this tree, "the photon's pole at s = 1" is the pole of L(η₀) = ζ·L(χ₋₃), which is the target.

There are two meanings of "photon", and they are distinct Lean objects:
- **Brandt photon**: the all-ones vector. Its Lean forms are `BrandtTower.photon` (BT l.44), `HeckeLOperator.photon`
  (HLO l.85) and the all-ones `P₁` on a CM orbit, which appears only in prose. Its eigenvalue series has weight 2 and
  centre Re s = 1.
- **Photon target or photon level**: the ℤ[ω] lattice theta. Its L-function is L(η₀) = ζ·L(χ₋₃), weight 1, centre ½,
  pole at s = 1. The `PhotonLevel`s built from it have weight 2.

No Lean statement among those read identifies the two. A search of brandt_bridge, the OpenAI bridge, `Definitions/`,
`Theorems/` and `Solutions/` found no file that uses `BrandtTower` together with `photonTargetEta0`, `Leta0`,
`LFunction η₀`, `PhotonRenorm`, `heckePoly`, `photon_LSeries` or `heckeL` in a statement. The only co-occurrence is the
import list of `KappaRH.lean`, whose `PreTower` is abstract. The bridge from the Brandt CM(−108) row to `6·b(n)` on the
window, G₀(n) = 6b(n), is Sage only: receipt part E, and LP's Deuring window. The link from the Brandt photon to
L(η₀) is prose only.

## (d) `BrandtTower` (this repository): the photon's Dirichlet series, forced by the fields

Fields, verbatim from BT:
- l.50: `T_one : T 1 = 1`
- l.52: `T_mul : ∀ m n, Nat.Coprime m n → T (m * n) = T m * T n`
- l.60–61: `photon_eigen : ∀ n, Nat.Coprime n p → T n *ᵥ photon H = ((σ₁ n : ℕ) : ℝ) : ℂ) • photon H`
- l.68: `level_prime : p.Prime`
- l.69: `T_level_sq : T p * T p = 1`
- l.71: `T_level_mul : ∀ m, T (p * m) = T p * T m`
- l.72: `photon_level : T p *ᵥ photon H = photon H`

There is also the sealed lemma `T_level_pow_mul` (`Theorems/Thm_RH_BrandtTower_T_level_pow_mul.lean`; solution
`Solutions/S_RH_BrandtTower_T_level_pow_mul.lean`, standard axioms by `lean_verify`):
`B.T (p ^ k * m) = B.T p ^ k * B.T m`.

The algebra. Write n = p^k m with (m, p) = 1. Then:
- T(n)𝟙 = T_p^k (T(m)𝟙), by `T_level_pow_mul`.
- T(m)𝟙 = σ₁(m)𝟙, by `photon_eigen`.
- T_p^k 𝟙 = 𝟙, by `photon_level` applied k times (`T_level_sq` is not needed).

So λ(n) = σ₁(m) = σ₁(p-free part of n). In particular λ(p) = 1, not σ₁(p) = p + 1. As formal Dirichlet series, for
Re s > 2:

  Σ_n λ(n) n^{−s} = (Σ_k p^{−ks}) · Σ_{(m,p)=1} σ₁(m) m^{−s}
                 = (1 − p^{−s})^{−1} · (1 − p^{−s})(1 − p^{1−s}) ζ(s)ζ(s−1)
                 = (1 − p^{1−s}) ζ(s) ζ(s−1).

The second line uses `sigmaRestricted_eq_zeta`, HLO l.312. This is exactly the receipt's (α). Lean defines no
Dirichlet series for `BrandtTower` (none in brandt_bridge or this repository), so this is a derivation from the fields,
not a Lean theorem.

Consequences, by classical continuation outside Lean:
- At s = 1, ζ(s)(1 − p^{1−s}) → log p, so the value is ζ(0) log p = −(log p)/2. There is no pole at s = 1.
- The pole at s = 2 comes from ζ(s−1), with residue ζ(2)(1 − 1/p).
- The restricted (thesis) series is regular at s = 1 too, with value −(1 − 1/p)(log p)/2.
- Only the levelless σ₁ series (`photon_LSeries`) has a pole at s = 1, with residue ζ(0) = −½.
- The cancellation at s = 1 is `photonPoly_p(1) = 0`. This is the same algebraic fact as `ward_one`, applied at ℓ = p.

## (e) `WardGrassmann.wardCounter`: definition and the hand check of identity (I)

Verbatim from WG:
- l.51: `def wardIntegrand (s : ℂ) (u : ℝ) : ℂ := (cexp ((1 - s) * u) - cexp (-(u : ℂ))) / u`
- l.54: `def wardCounter (L : ℝ) (s : ℂ) : ℂ := ∫ u in (0 : ℝ)..L, wardIntegrand s u`
- l.262: `def wardProduct (n : ℕ) (s : ℂ) : ℂ := eulerPartial n s * cexp (wardCounter (Real.log n) s)`, with
  `eulerPartial n s = ∏ p ∈ n.primesBelow, (1 − p^{−s})` (l.259)
- l.92–93: `hasDerivAt_wardIntegrand : u ≠ 0 → HasDerivAt (fun s => wardIntegrand s u) (-cexp ((1 - s) * u)) s`
- l.229: `theorem frullani {s : ℂ} (hs : 1 < s.re) : wardLimit s = -Complex.log (s - 1)`, where
  `wardLimit s = ∫_{Ioi 0} wardIntegrand s` (l.184)
- l.284–285: `tendsto_wardProduct : 1 < s.re → Tendsto (fun n => wardProduct n s) atTop (𝓝 ((ζ s)⁻¹ * (s - 1)⁻¹))`

Sign convention: K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du. This gives K_L(2) = 0 and K_∞(s) = −log(s − 1).

Hand check. The s-derivative of the integrand is −e^{(1−s)u} (Lean, l.92). It is continuous on [0, L], so
differentiating under the integral sign is valid:

  ∂ₛK_L(s) = −∫₀^L e^{(1−s)u} du = −(e^{(1−s)L} − 1)/(1 − s) = −(1 − e^{(1−s)L})/(s − 1)   (s ≠ 1),
  ∂ₛK_L(1) = −L.

With L = log P we have e^{(1−s)L} = P^{1−s}, so −(s − 1)∂ₛK_{log P}(s) = 1 − P^{1−s}. At s = 1 both sides are 0, so the
identity holds for all s. **(I) is correct as stated with the Lean K, sign included.** It is a one-line consequence of
the definition. It is not a Lean theorem: Lean has no derivative lemma for `wardCounter` at finite L, and the receipt's
`identity.lean.txt` is uncompiled.

Per prime, `photonPoly ℓ s = (1 − ℓ^{−s})·(−(s − 1)∂ₛK_{log ℓ}(s))` follows from `photonPoly_eq`. The receipt itself
calls (I) a tautology of the definitions (Receipt RESULTS, Caveats).

---

## (A) Is finding (1) consistent with the Lean?

With `BrandtTower`: yes, exactly. By (d), `T_level_pow_mul` (sealed), `photon_eigen` and `photon_level` force
λ(n) = σ₁(p-free part of n), and so Σ λ(n) n^{−s} = ζ(s)ζ(s−1)(1 − p^{1−s}). That series has no pole at s = 1.

With `heckeL_photon_zeta`: consistent, but it is about a different normalisation of the same line. The theorem
concerns the thesis's `HeckeTower` series over (n, N) = 1 only (HLO l.213–214). That series is the p-removed one, with
factor (1 − N^{−s})(1 − N^{1−s}) = `photonPoly N`, stated on Re s > 2 only (l.413–417). It is not a level-1 series and
not specific to 167 (no inhabitant exists, l.44–46).
- Full and restricted differ by (1 − p^{−s}), which is nonzero at s = 1. Neither has a pole at s = 1.
- The receipt's (β) reproduces the theorem's statement numerically.
- Lean says nothing about s = 1 for either series.

## (B) Does any Lean statement put E on the photon line?

No. E is defined at PR l.89 (brandt copy l.92) as `heckePoly 0 2 s * heckePoly 1 3 s`. In Lean it is a factor only of
`Lstar = L(η₀)·E` (PR l.168), and through it of the limit of `RenormalizedTower` (l.174–180).
- Its docstring says "Euler factors at 2 and 3 of the CM(−108) photon target" (l.87). So the Lean's own text agrees
  with finding (2).
- No Lean statement connects E with `BrandtTower.photon`, `HeckeTower`, `heckeL` or `photon_LSeries` (search in (c)).
- The map does not assert it either:
  - LP §7.2 bit 9 (l.961) lists `PhotonRenorm (L_* = L(η₀)·E, Ward factors E_ℓ = photon_ℓ/W_ℓ proved)` under the
    constructed photon levels, not under bit 1. Per factor, E_ℓ = photonPoly_ℓ/ward_ℓ by definition, which is correct.
  - The §7.5 bullet (l.1153–1160) cites `heckeL_photon_zeta` for "the level's Ward factor" on the Brandt line, and
    `E_eq_photon_div_ward` for the 2-and-3 factors, as separate clauses.
- "ζ(s)ζ(s−1)·E is the photon line" was a brief's hypothesis. The receipt's proposal calls it "the brief's", and its
  candidate (γ) tests it. The receipt's LP FIX item (2) quotes the map with an ellipsis that joins the two clauses:
  "…with the level's Ward factor … the level's Ward factors at 2 and 3 … same object in all three places". In the
  original, "Same object in all three places" refers to "the pole at s = 1", not to E. FIX (2)'s data are right: E is
  not on the line, and (γ) fails at n = 3. But its reading of the map is wrong: the map never put E on the Brandt line.

## (C) Is identity (3) correct with the Lean's K?

Yes, for all s, the sign included; see (e). It follows from `hasDerivAt_wardIntegrand` (WG l.92) by integrating over
[0, log P]. It is elementary, not formalised, and the receipt says so.

## (D) The map's sentences: what is Lean, what is Sage, what is prose

**LP §7.5, first bullet (l.1153–1160).**
- "OpenAI's principal row is the photon target's L-function at 6z (`principalRowIntegral_eq_photon`)": Lean. "Photon"
  here means the lattice target L(η₀) (PrincipalPhoton l.20, PT0 l.557).
- "the Brandt photon line carries ζ(s)ζ(s−1) with the level's Ward factor (`heckeL_photon_zeta`)": Lean for the
  restricted series on Re s > 2. The factor is `photonPoly N`. Calling it a "Ward factor" is loose naming: in PR,
  `ward` = photonPoly/heckePoly, a different function.
- "the level's Ward factors at 2 and 3 are exactly the photon polynomial over the Hecke polynomial
  (`E_eq_photon_div_ward`, `ward_one`)": Lean, true by definition (PR l.136, 150, 158). "The level" here is the
  CM(−108) level of PR's docstring.
- "Same object in all three places: the pole at s = 1": prose. Read as ζ(s)'s pole in ζ's own variable, it is present
  in L(η₀) and in the bare ζ(s)ζ(s−1) (`photon_LSeries`). On the finite-level Brandt line, that pole is multiplied by
  `photonPoly_N`, which vanishes at s = 1 (the `ward_one` mechanism). So the line is regular there, and its surviving
  pole sits at s = 2, as ζ(s−1)'s pole. As a statement about the Brandt line at finite p, "has the pole at s = 1" is
  false (Sage, plus (d)). As a statement about the photon target, it is true (PS l.19, PL l.307–309).
- "which the Ward counterterm exp(li(P^{1−s})) turns into a zero (WardGrassmann)": docstring and numerics only. The
  Lean theorem uses K, not li, and gives the limit 1/((s − 1)ζ) = 1/Z on Re s > 1 (WG l.284). Z(1) = 1, so the Lean
  limit has no zero at s = 1. The li version tends to ±1/ζ (receipt D: + only on real s > 1), which does vanish at 1.
- "which `PhotonWardCentering` subtracts as the T₁ coefficient": not supported. PWC subtracts a finite real Ward
  moment Σ_{n∈Ico 1 p} c(n)·wavePhotonEigenvalue(p, n) at the T₁ coefficient (PWC l.37–44, 104–109, 139–142, 187–193;
  IQP l.108–109). It involves no s, no Dirichlet series and no pole. For c(n) = n^{−s} on n < p, the subtracted scalar
  is an entire Dirichlet polynomial. This clause is a prose reading, and the receipt's "wrong as written" is fair for
  it.
- "Hint: … the same subtraction": a hint. The receipt's NEG is Sage.

**LP §7.9 bullet (l.1526–1529).** Same content: "Brandt photon line carries ζ(s)ζ(s−1) with the level's Ward factor"
(Lean, as above), and "The pole at s = 1 is what Ward centering subtracts and what the Grassmann counterterm cancels"
(prose; the Ward-centering half is unsupported, as above).

**LP §7.2 bit 9 (l.957–962).** "`PhotonRenorm` (`L_* = L(η₀)·E`, Ward factors `E_ℓ = photon_ℓ/W_ℓ` proved)": Lean,
correct, and placed on the lattice/CM side.

**LP §7.11, first bullet (l.1974–1980).**
- "Per prime the Eisenstein factor of the Brandt pencil is the local factor of ζ(s)ζ(s−1) (exact)": Lean
  (`localSeries_mul_pencil` + `ward_prime`) and Sage.
- "over all primes the photon line of the Hecke operator series is ζ(s)ζ(s−1) on Re s > 2 (proved)": imprecise. Lean
  proves it over primes ≠ N, with the factor (1 − N^{−s})(1 − N^{1−s}) (HLO l.413). The levelless ζ(s)ζ(s−1) is
  `photon_LSeries`, which has no Brandt object.
- "the Ward counterterm, equivalently the photon renormalization of the levels, turns the pole at 1 into a zero
  (proved)": `ward_one` (Lean) and `tendsto_wardProduct` (Lean, limit 1/((s − 1)ζ)) are proved. "Equivalently" is
  prose, and the receipt's NEG says they are different operations.

**Verdict on the map.** The sentences are loose wording that runs together distinct objects called "photon". Each
Lean citation is correct about its own object.

The two meanings of "photon":
- the Brandt all-ones vector: weight 2, centre Re s = 1, regular at s = 1 at every finite level, pole at s = 2;
- the lattice theta target L(η₀) = ζ·L(χ₋₃): weight 1, centre ½, pole at s = 1.

There are two outright overreaches, both prose:
1. "PhotonWardCentering subtracts [the pole at s = 1] as the T₁ coefficient": no Lean statement supports it.
2. Placing "the pole at s = 1" on the finite-level Brandt photon line: false there. It is cancelled by the level's
   photonPoly zero, which is `ward_one`'s own mechanism.

The sentence about E is not an error. The receipt's FIX (2) misreads it.

**The orchestrator's three claims, against these statements:**
- "conflated two objects": partly supported. The §7.5/§7.9 prose groups the photon target, the Brandt line and the
  CM-row factors under "the pole at s = 1", which only the target (and the levelless series) has. But the map keeps the
  objects in separate bits (bit 1 against bit 9) with separate correct citations. It did not identify E with the
  Brandt line, and the "conflation" of E is the brief's, not the map's.
- "photon = pole was the wrong pole": contradicted for "photon" = the photon target, whose pole at s = 1 is a Lean
  fact (PL l.307–309; PS l.19). Supported only for the Brandt all-ones line at finite p. Even there it is not a "wrong
  pole": the s = 1 pole of ζ(s) is present and cancelled by the zero of photonPoly_p at s = 1 (the content of
  `ward_one`), and the line's remaining pole at s = 2 is ζ(s−1)'s.
- "κ plus the comb": not adjudicable from these Lean statements. No Lean read here mentions κ. The κ = 1 "pole"
  (LP §7.12.6, table row 18 l.2792; Sage `pontryagin_index`) is the pole term of the Weil form of ζ or of the trivial
  row's L-function: the target/row side, weight-1 normalisation, Sage only. It is not an object of the Brandt photon
  line either. As a replacement for the map's sentence it is unsupported.

## (E) What the record should say

1. **The receipt's FIX item on branch `exp/ward-identity`** (LP diff, entry "FIX (`ward_identity`)"):
   - Keep (1) only for the clauses "the Brandt photon line has a pole at s = 1" and "PhotonWardCentering subtracts the
     pole at s = 1".
   - Withdraw (2)'s claim that the map put E on the photon line. Replace it with: "The map's §7.5 / §7.9 sentences cite
     `heckeL_photon_zeta` for the Brandt line (factor `photonPoly N` at the level) and `E_eq_photon_div_ward` for the
     CM(−108) target's factors at 2 and 3. They do not put E on the Brandt line. The hypothesis ζ(s)ζ(s−1)·E tested
     here as (γ) was the brief's, and it fails at n = 3."
   - The commit subject's "two map sentences corrected" should read "one clause of two map sentences superseded".

2. **Replacement for LP §7.5, first bullet** (as a dated superseding note; the register is not rewritten):
   "* Photon = principal row = Eisenstein, three objects each proved about itself. (i) OpenAI's principal row is the
   photon target's L-function at 6z, L(η₀) = ζ·L(χ₋₃): weight 1, centre ½, pole at s = 1
   (`PrincipalPhoton.principalRowIntegral_eq_photon`, `PhotonEta0.photonTarget_eta0_L`). (ii) The Brandt photon line
   (the all-ones vector) of the Hecke series over (n, N) = 1 is (1 − N^{−s})(1 − N^{1−s})·ζ(s)ζ(s−1) on Re s > 2
   (`HeckeLOperator.heckeL_photon_zeta`). With T(p) included, the `BrandtTower` fields (`T_level_mul`, `photon_level`)
   force ζ(s)ζ(s−1)(1 − p^{1−s}): weight 2, centre 1, regular at s = 1 (value −(log p)/2), pole at s = 2 (receipt
   2026-10-26_ward_identity). The level factor's zero at s = 1 is `PhotonRenorm.photonPoly p 1 = 0`, the fact behind
   `ward_one`; it cancels ζ(s)'s pole on the line. (iii) The CM(−108) target's Euler factors at 2 and 3 are
   E = heckePoly 0 2 · heckePoly 1 3, each = photonPoly_ℓ / ward_ℓ (`PhotonRenorm.E`, `E_eq_photon_div_ward`). E is a
   factor of L_* = L(η₀)·E, not of the Brandt line. Ward centering (`PhotonWardCentering`) subtracts the finite Ward
   moment at the T₁ coefficient; it involves no pole. The Grassmann product (`WardGrassmann`) tends to 1/((s − 1)ζ(s))
   on Re s > 1. These are not one subtraction (receipt NEG). The one identity joining bits 1 and 5 is
   1 − P^{1−s} = −(s − 1)∂ₛK_{log P}(s): elementary, from `wardCounter`'s definition, not in Lean."

3. **Replacement for LP §7.9 bullet, second and third sentences**:
   "…the Brandt photon line carries ζ(s)ζ(s−1) times the level factor (1 − p^{1−s}) (full series) or
   (1 − p^{−s})(1 − p^{1−s}) (restricted, `heckeL_photon_zeta`). That factor's zero cancels ζ(s)'s pole at s = 1, so
   the line's only pole is ζ(s−1)'s, at s = 2. The pole at s = 1 belongs to L(η₀) and L_* on the target side; the
   Grassmann counterterm turns ζ's pole into 1/(s − 1) (`tendsto_wardProduct`). Ward centering removes the whole
   photon eigenvalue, not a pole (receipt 2026-10-26_ward_identity)."

4. **LP §7.11 first bullet**: replace "over all primes the photon line of the Hecke operator series is ζ(s)ζ(s−1) on
   Re s > 2 (proved)" with "over the primes ℓ ≠ N the photon line of the Hecke operator series is
   (1 − N^{−s})(1 − N^{1−s})ζ(s)ζ(s−1) on Re s > 2 (proved, `heckeL_photon_zeta`); the levelless σ₁ series is
   ζ(s)ζ(s−1) (`photon_LSeries`)".

5. **LP §7.2 bit 9**: no change. It is correct and already places E on the target side.
