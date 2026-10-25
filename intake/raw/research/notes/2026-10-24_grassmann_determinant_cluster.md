# The Grassmann / determinant strand, read (2026-10-24 late)

Reader: an Opus agent, read-only. Covered in full: the seven Bridge files (`WardGrassmann`, `Corner`, `BowenLanford`,
`WilsonPencil`, `GoldenPhase`, `LeeYangPrimes`, `PaymentPhoton`), `grassmann_ward/RESULTS.md` + `grassnorm*.py`, Ch10
§10.1.1b (l.87–122), Ch11 §11.5.1 (l.703–796), Ch13 l.80–100 and 3690–3730, thesis Lean `RHClose/HeckeLOperator.lean`,
`PhotonWardCentering.lean`, `ClassicalRH/OnoSaad.lean`. **Not yet read:** the other Ch10/Ch13 Grassmann passages, Ch11 sage
receipts 142, 163, 164, 170, 171, the `16_riemann_hypothesis/sage` pencil scripts (02, 38, 52, 161, 215, 215b, 273–275,
324, 326, fricke_polya_matching_pencil), the proof.md ledger entries, thesis Lean outside the files named.

## 1. The finite-level determinant objects (all exact; status in brackets)
(a) **Linear determinant, one level, prime 2** (Ch13 l.3713, receipt `13_…/sage/03_witten_index_and_the_mobius_question.sage`):
`det(I − uB) = Σ (−1)^k e_k u^k`, `1/det(I − uB) = Σ h_k u^k`, product 1 — "the finite-spectrum form of ζ(s)Σμ(n)n^{−s} = 1".
At 167: e = (1, 4, −17, −78, 99, 578, −212, −2066, 10, 3778, 550, −3351, −710, 1113, 324, −27). Three obstructions to an
exact Möbius map: Krein signature (8⁺, 7⁻) so e_k < 0 at k = 2,3,6,7,11,12,15; `∏λ = det B₂(167) = −27` one multiplicative
relation (golden pair −1 a second); finite index set. Conclusion: "the surviving content is the symmetric-function identity,
not a realisation of μ" [theorem for identity and obstructions; identification for the gas reading].
(b) **Berezin integral** (Ch10 §10.1.1b): `−Γ₀(z) = z − 137 log z − log det(I − B/z)` exactly (4e−118); coefficient 1 = one
complex Grassmann multiplet; `e^{Γ₀(z)} = z^{122}e^{−z}det(zI − B) = z^{122}e^{−z}∫dχ̄dχ e^{−χ̄(zI−B)χ}` [theorem for the
rewrite; computation for numbers]. No ζ or L(η) mentioned.
(c) **Quadratic (Hecke/Ihara) pencil** (Ch11 §11.5.1): `(1−t)(1−2t)∏_f(1 − a_f(2)t + 2t²)`; `det(I − uB) =
det(I − tB + 2t²I)/(1+2t²)^H` with `u = t/(1+2t²)` (receipt 163); `det(I − uB + 2u²I) = u^H charpoly(B)((1+2u²)/u)` (164);
"the path integral is itself a Grassmann determinant, of the doubled spectrum" [theorem for identities]; caveat: "records
that proposed physical correspondence, not a literal equality".
(d) **Bowen–Lanford directed Euler product** (Ch11, receipt 170): `1/det(I − uB) = ∏_{γ prime}(1 − u^{|γ|})^{−1}`,
`tr B^k = Σ_{d|k} d π_d`; π_d at 167 = 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881 [theorem (B–L);
computation for counts].
(e) **Per-prime determinant on the whole module, every q ≠ 167** (Ch13 l.89): `charpoly(B_q) = (T − (q+1))·charpoly(T_q | S₂(Γ₀(167)))`
(Jacquet–Langlands; checked q = 2,3,5,7,11,13), hence `det(I − uB_q + qu²I) = (1−u)(1−qu)∏_f(1 − a_f(q)u + qu²)`: photon
factor = local factor of ζ(s)ζ(s−1); cusp factor = ∏ local factors of L(f) [theorem for the factorisation].
(f) **Over the Hecke algebra** (thesis Lean `HeckeLOperator.lean`, no axioms): `localSeries_mul_pencil` (`(Σ T_{p^k}X^k)(1 − T_pX + pX²) = 1`,
formal); `heckeL S s = Σ' [(n,N)=1] n^{−s} T_n`; `heckeL_photon_zeta` (Re s > 2): `heckeL S s 𝟙 = (1−N^{−s})(1−N^{1−s})ζ(s)ζ(s−1) 𝟙`;
`trace_partial`. Header: "RH is the location of its zeros, untouched here."
(g) **Bridge `BowenLanford`** (proved): `pencil_det`, `change_of_variable`, `level_det_split`, `cusp_det_ne_zero`,
`orbitCount`/`trace_pow_eq_sum_orbits`; not proved: π_d nonnegative integers. (h) **`WilsonPencil`** (proved): kernel/pencil
identities, `transfer_metric`, `det_metric`, `ramanujan_of_metric`, `photon_metric_indefinite`; "per-prime … does not by
itself give the strip". (i) **`GoldenPhase`** (proved): exact 2×2 golden-block identities; "do not bound zeros".
(j) **`LeeYangPrimes`** (proved): finite products of local factors zero-free on Re s > ½; "their convergence on Re s > ½ is
the Deep Riemann Hypothesis, stronger than RH". (k) **Plücker** (`Corner.collective_plucker`, proved): holds identically,
zeros included; "Plücker relations alone do not exclude zeros".

## 2. The Ward/Grassmann counterterm
Bridge `WardGrassmann` (proved, standard): `wardCounter L s = ∫₀^L (e^{(1−s)u} − e^{−u})/u`, `eulerPartial`, `wardProduct`,
Frullani, convergence on Re s > 1 to `ζ(s)⁻¹(s−1)⁻¹`, `riemannHypothesis_of_wardConvergence`; `WardConvergence` is the named
open input, "RH-equivalent". `Corner` (proved): finite products zero-free on Re s > 0; `WardConvergence ↔ WardBounded`;
"the Grassmann route needs exactly one thing beyond what is proved: a bound on |R_n(s)| uniform in n on compacts of
Re s > ½ … control of the whole product over all the primes at once". Numerics: `grassnorm3.py` ζ with `exp(li(P^{1−s}))`
at P = 10⁷: σ = .75 0.59160/0.59160; .6 0.84824/0.84811; .55 0.96923/0.96800; .5 1.12318/1.10957; raw at .55: 10¹⁶⁸.
The thesis itself never states `R_P = ∏(1−p^{−s})·exp(li(P^{1−s}))` in the parts read; the li counterterm, Frullani, Corner
are Bridge-side (2026-10-22). `PhotonWardCentering` changes only the T₁ coefficient; "does not construct the J–L lift or
prove either continuum limit".

## 3. Route from the determinant to ζ / L(η)
ζ appears as a factor of a determinant **only locally, one prime at a time**, through the photon eigenvalue q+1 (photon
factor of ζ(s)ζ(s−1)); globally only as the photon eigenvalue of `heckeL` on Re s > 2. No statement found that L(η) or ζ
alone is a factor of a Brandt determinant; the weights `w_f = |⟨P_η, f⟩|²` appear nowhere in the determinant material; no
passage where exterior powers, the η-isotypic part or the Krylov span of a CM vector produce L(η). `h·e = 1` is marked an
analogy ("no realisation of μ"). Conditional/axiom routes: `OnoSaad.ono_saad_transfer` (quarantined; "Step 7 requires the
Serre tower limit"), `EulerTransfer` ("requires the Serre equidistribution argument (Axiom 3)").

## 4. Obstructions recorded
`BowenLanford.not_tower_of_periodic`, `zeta_not_periodic`: one prime does not reach ζ; "what does is the product over all
Hecke primes ℓ of det(I − ℓ^{−s}B_ℓ + ℓ^{1−2s}I) (the Hasse–Weil product of X₀(p), thesis receipt 193), which converges only
where its Euler product does." Corner: WardBounded ⟺ RH. Lee–Yang: Deep RH. **Ch13 l.89, four things "none of which a
finite determinant supplies": (i) the product over all finite places; (ii) the ramified place q = 167 (B² = I, degree-1
local factor); (iii) Γ_ℂ(s); (iv) the continuation and functional equation, "which is where the global zeros live".**
"Deligne locates the zeros of each local factor; the global statement is a different theorem." Dimension H ≈ p/12 appears
only in `OnoSaad`'s `axiom ramanujan_from_trace` (plus `eichlerSelbergTrace := sorry`, `hurwitzClassNumber := sorry`).

## 5. What it "needs", in the sources' words
Corner l.20–22 (uniform bound on |R_n|); WardGrassmann l.27 (RH-equivalent); BowenLanford l.37–40 (the all-ℓ product);
WilsonPencil l.25–26 (per-prime); Ch13 l.89 (i)–(iv); Ch13 l.3713 (symmetric-function identity only); Ch11 §11.5.1 (a path
integral "needs its fields, action, measure and time prescription"; equating with the spatial spinor operator "requires an
explicit map"); OnoSaad ("Serre tower limit").

---

## Addendum (helper reader, Ch11 chapter + sage, Ch16 sage, read in full)

**Headline:** only finite-level determinant identities are proved or computed (Bowen–Lanford, change of variable, Satake
doubling, per-prime local factors). ζ(s)ζ(s−1) appears only as the Eisenstein factor `(1−u)(1−qu)` of the per-prime local
factor; cusp forms as `∏_f L(f,s)` local factors; **L(η,s) and `w_f = |⟨P_η,f⟩|²` appear nowhere**; the global step is
recorded as open or RH-strength everywhere it is discussed.

Ch11 §11.5.1 (l.705–763): `u∂_u log det(I−uB)^{−1} = Σ Tr B^k u^k`; "path integral = Ihara" is "a proposed physical
correspondence, not a literal equality"; pencil factorisation `(1−t)(1−2t)∏_f(1−a_f(2)t+2t²)`; Bowen–Lanford with π_d at
167 (4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881), brute-force d ≤ 7; "This determinant is exactly the
Grassmann determinant of the lepton mass equation (Ch7 §7.3.1c)"; change of variable `det(I−uB) = det(I−tB+2t²I)/(1+2t²)^H`
(receipt 163); `det(I−uB+2u²I) = u^H charpoly(B)((1+2u²)/u)` (164): "the path integral is itself a Grassmann determinant,
of the doubled spectrum"; D4 Wilson kernel identities; l.790–793 "equating it to the spatial spinor edge operator requires
an explicit map". Other: l.2565–2572 `F(u)^{−1} = exp(Σ L_k u^k/k)`, `L_k = N_k − 2N_{k−2}`, "a physical path-integral
measure and an interacting unitarity theorem do not follow just from the positions of the determinant roots"; l.3048–3060
"Identifying their tower limit with the analytic Weil form is an additional transfer statement"
(`FiniteBornPositivity.lean` separates `bornWitness_nonneg` from `scaffold_born_tower_transfer`). No hits in Ch11 for
Witten index, Plücker, exterior power, h_k, w_f, P_η, L(η,s).

Ch11 sage: 164 (Satake pairs exact, |α| = √2; fermion sign +1.05e−2 vs boson −5.26e−3; ratios 0.90–0.998); 163 (pencil
Möbius counts not all nonnegative, π₂ = −7; three obstructions to an undirected reading); 170 (B–L True to O(u^25), all π_d
≥ 0, Eichler mass (p−1)/24); 171 (`Tr[B(xI−B)^{−1}] = Σ dπ_d/(x^d−1)` exact; "137 = Tr p₆(B) − 7"); 142 (golden quartic
roots |u| = 1/√2: "the LOCAL golden factor's zeros sit on Re s = ½ — a different statement" from the global L(f₆) zero at
s = 1); 41 superseded; 209; **210** (`det(I−uB_q+qu²I) = (1−u)(1−qu)·u^14·charpoly_{S₂}(T_q)((1+qu²)/u)` exact over Q[u]
for q = 2,3,5,7,11,13; "the π_d of receipt 209 are orbit counts at fixed q = 2 and are NOT indexed by rational primes");
**211** ("Local critical-line placement is a theorem … Every finite partial Euler product is a finite product of
nowhere-vanishing factors … Zeros are not produced by any finite set of primes"; partial products at the first ζ zeros
0.596, 0.691, 0.840 vs |ζ| ≈ 2e−10); **212** ("Adding works on Re(s)>1 … On the critical line the same addition
diverges … The regions where one can add and where the zeros live are disjoint"); 216/217/221 (Eichler–Selberg: tr B_n −
Σ_s H_167(4n−s²) = 0 at non-squares, (p−1)/12 at squares; row sums σ₁(n)); 193/194/195 (line digraph L_WB π_d ≥ 0; claw-free
test unrecorded; det(I−B) = 94).

Ch16 sage: 02 (Ramanujan ⇒ |u| = 1/√q, 1221/1221 primes; min log|det| grows ~linearly in H); 38 ("zeta's Euler data is the
photon sector"; its own output records two inconsistencies: wrong N_k convention; Eisenstein root u = ½ inside |u| < 1/√2);
52 (identification-grade); **324** ("pencil strip beats critical strip": would claim Λ′ ≤ (log 2)²/8; part (D) names the gap:
"tower_limit_identity_2026, the framework's one axiom" and the coordinate must be the same z); **326** (audit: forced rescale
a = 1/log q brings the bound to 0.125, gain 0; "RETRACTED 324(B)", "RETRACTED 324(C)", "STANDS 324(A): every Bass pencil
root lies in 0 ≤ Re s ≤ 1 with 2H−2 of them exactly on Re s = ½ (Deligne) and 2 at Re s = 0, 1 (the photon)"); 161, 215,
215b, 273–275 unrelated to determinants ("exterior" = complement of an interval in the Weil form); Plücker hit 67 only
(a Sym² relation); 314 (B–L at four levels d ≤ 14; dim S₂ vs (p+1)/12; part D "match": false, off-by-index).

Witten index / e_k–h_k: not in the targets; in `DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` (B5: `W = det(I−tB+2t²I)`,
"T exactly in ℚ[t]; I for 'our modes are their primes'"; l.237–243 "(Σ(−1)^k e_k u^k)(Σ h_k u^k) = 1 … calling the H
spectral modes 'primons' remains identification-grade") and `CONNECT_CH13_OPUS_2026-09-07.md` l.444–472 ("the identity
HOLDS; the Möbius map is NO RELATION FOUND"). `HARTNOLL_ORBITS_HEEGNER_GOLDEN_RH_2026-09-19.md` l.50–80: the product over
good Q for fixed P gives `(1−P^{−s})(1−P^{1−s})ζ(s)ζ(s−1)` in its convergent half-plane; "changing P changes the cusp forms.
Neither operation is a global RH theorem." `OPENAI_QUASI_RH_GAP` l.560–585: every Euler route reaches the strip only through
`EichlerSelbergHypothesis`, `ramanujan_dominance_implies_li_positivity` or `lineShift_iff_rh`, each RH-strength; "per-prime
data does not reach the global clauses"; the Brandt square collapse (§4c): "E[a(n)] → 1 if n is a square and 0 otherwise …
The square-only law is exactly what blocks Möbius survival."

What the Grassmann piece needs (`cell_action_lepton_audit.md`, root): items 1–7 (dynamical modulus n; `K = I − φ^{−n}B`;
fermionic/ghost fields giving −Tr log K; derived c/log φ; the Ward zero mode and contour; a joint geometric action; an origin
for δ and b); "What remains to be derived from the black-hole cell is the origin of this first-order Grassmann sector".
For RH: the tower transfer (324 (D), 326, Ch11 l.3053–3060).

---

## Addendum 2 (helper reader, Ch10 §10.1.1b + all Grassmann passages, Ch13 §13.6.5 + all keyword passages, read in full)

Confirms §1–§5. Additions: the ch10 §10.1.3b gauge-phase determinant (`Tr B_A^k ≤ Tr B^k`, "flat links maximize this
fermionic phase energy", repaired by a complex boson with kernel `rI − B_A`; the added boson "model assumptions, not
derived SM field content") [theorem for the conditional argument]; the linear factorisation `det(I − uB₂(167)) =
(1−3u)∏_f(1 − a_f(2)u)` (receipt `01_local_euler_factors_and_the_adelic_lift.sage` (3)); Thm 1.6.K (ch5 l.2836):
`D_q^{cusp}(q^{−s})^{−1} = ∏_f L_q(f,s)`, product over all unramified primes plus the bad-prime factor gives `∏_f L(f,s)`
[theorem]; HY Witten index `W_k(s) = ∏_p(1 − 2r cos θ_p + r²) = 1/L_k(s)` evaluated on the H modes at the single place 2
equals the pencil (ch7 l.1891–1898) [theorem for identities; identification for "modes are primes"]; the e/h identity holds
for the pencil too (receipt 03 (5)); `lean/Framework/Brandt/MobiusFermion.lean` has only μ facts on integers (some `by sage`
attestations), no e_k/h_k statement.

**Where ζ sits, in the thesis's words (ch13 §13.1.14b l.744–751):** "The Riemann zeta function … lives in the
Eisenstein/photon sector — the eigenvalue λ = q + 1 = 3 that sits ABOVE the Ramanujan ceiling 2√q. **Deligne bounds the
cuspidal eigenvalues but is structurally silent on the Eisenstein mode.**" Receipt `experiments/sage/ch13_engagements/
101_does_adding_primes_reach_zeta.sage`, `RH_zeta_lives_in_photon_sector_2026-05-31.md`: the cusp-sector product "is a
DIFFERENT (tempered, degree-2) L-function, not zeta". **§13.1.12 l.643–647:** "The Ward mode has λ = q+1, whose
inverse-pencil roots are u = 1 and u = 1/q, corresponding to real parts 0 and 1, not ½ … 'massless Ward mode if and only if
a critical-line zero' fails for these very objects" [theorem for the finite identities; RH bridge unestablished].
ch13 l.912–922: "analytic continuation and a functional equation alone still do not prove their RH. The unproved step is the
required global zero-location or positivity theorem." ch13 l.877–879: "the full photon assembly across all primes ℓ gives ζ".
`R_P` with `exp(li(P^{1−s}))` appears nowhere in `thesis_final/`, `brandt_bridge/`, `fresh_derivation/` (searched). The
Ward factor `1 − 3u = (1−2^{−s})(1−2^{1−s})/(1+2^{1−2s})` (ch7 l.1880) is the Eisenstein Euler factor of the Ihara zeta at
q = 2 over the Jacobian. Degree growth `H(p) = (p+13)/12` (ch13 l.2664, theorem) is not stated as an obstruction.
**Needs (ch13 §13.8 l.4000–4003, `open:grassmann-sector-origin`):** "The local pencil, linear-kernel change of variable and
signed determinant have exact auxiliary realizations. The Hartnoll–Yang oscillator comparison does not by itself derive all
microscopic fields, hopping law, stiffness, tree and source data." Flags: ch13 l.2627 reads Atkin–Lehner as `(−1)^F = μ(n)`
while §13.6.5 says W "is not the same operator"; ch10 l.112–115's tau numbers come from c = 33/46 ("tuned") while the text
calls 305/432 "updated".

---

## Addendum 3 (helper reader, proof.md ledger + thesis Lean, read in full)

No `R_P`/`li` counterterm, Witten index, Bowen–Lanford or Grassmannian Plücker anywhere in `proof.md` or the thesis Lean;
"Grassmann" there is only the finrank count; the one "Plücker" (l.2392) is `φ₋₄φ₀ = φ₋₂²` (Sym²). Determinant objects in
the thesis Lean (all proved, finite): `HeckeLOperator.localSeries_mul_pencil`, `heckeL_photon_zeta` (Re s > 2; ledger 30257
"Proves nothing about ζ's zeros"), `FrobeniusTrace.frobTrace_photon`, `photon_frobenius_charpoly`, `IharaRicciOperator.
pencil_photon_factor`, `RuellePencil.pencil_root_on_circle`, `circle_iff_re_eq_half`, `WeilExplicit.ihara_prime_sieve`,
`PerLevel.*`, `ChebyshevIhara.ihara_eq_scaledU`, `SpectralDoor.charpoly_roots_real_of_eichler`, `brandt167_charpoly_roots_real`,
`rh_of_{spectral,hermitian,eichler}Approx` (hypotheses: charpolys → Ξ locally uniformly), `WalkCountsToDeterminant.elem167`
(Faddeev–LeVerrier from Sage walk counts; `open:fl-equals-det-bridge`), `BrandtDet167.det_B167_breached : det = −27`
(`native_decide`), `CharpolyFactorization.charpoly_factorization` (ring identity; "NOT proved" to equal the Mathlib charpoly).
**Every transfer into the strip is an axiom or a Prop:** `Routes/HeckeOperator.eichler_selberg_zeta_transfer` (axiom),
`KestenMcKay.EichlerSelbergHypothesis` (Prop; ledger 14161 "LITERALLY equivalent to … RH itself"), `km_log_potential_formula`
(axiom), `WeilExplicit.ramanujan_dominance_implies_li_positivity` (axiom), `GeometricRH.geometric_prime_sieve` (axiom);
ledger 16341–16405: "The real 1955 trace formula is a finite Hecke-trace identity … The 'connecting' clause is the unproved
local-to-global bridge, smuggled into the axiom's TYPE". Obstructions in the thesis Lean: `BoundedSpectrumObstruction.
not_tendstoLocallyUniformly_of_bounded_roots` (uniformly bounded spectra cannot converge to Ξ under any rescaling; proved),
`HankelConvergenceObstruction.no_hankel_convergence`, `PrimonGasLeeYang.finite_gas_zero_re` (finite Euler products: zeros on
Re s = 0), `lineShift_iff_rh : LineShift ↔ RiemannHypothesis := Iff.rfl`; ledger 29417–29431 "a finite graph's zeta is
RATIONAL … no family of such can converge to Ξ under any rescaling … needs an infinite-rank transfer operator"; **29055–29066:
"The level tower is zero-free by construction. … The zeros sit in the Eisenstein/photon channel with coefficient σ₁(m),
the Ward eigenvalue, identical at every level."**; 29124 the degree-growth constraint "Demoted … to heuristic"; 21843–21848
"NO level can produce a width anomaly: the anomalies (ζ's zeros) live ONLY in the global assembly"; 30664–30682 "ζ sits in
the photon line H⁰ ⊕ H² where the height pairing vanishes identically … Nobody has the pairing." Eichler–Selberg
(21088–21103): `Tr B_p(n) = Σ_{s²≤4n} H_p(4n−s²)`, exact 407/407, theorem by citation. L(η), P_η, w_f: absent from proof.md.
Needs, verbatim: 28859 "The door's remaining content is now exactly 'converges to Ξ', nothing else"; `UnifiedRHYM.lean:93–97`
"The per-prime half is proven (Deligne). The global assembly is open (= RH = YM continuum limit)"; `JacquetLanglandsAdelicLift:
448–450` "The only remaining datum here is the genuine JL/FLT assertion that the cuspidal trace equals the Anthropic cut trace."

---

## Addendum 4 (second pass: the first pass's unread items, read in full)

**A. No determinant makes L(η), ζ or 1/L appear globally, unconditionally.** Conditional only: `RHClose/SpectralDoor.lean`
`rh_of_spectralApprox / rh_of_hermitianApprox / rh_of_eichlerApprox` (theorems; hypothesis: rescaled charpolys of real-spectrum
matrices → Ξ locally uniformly; docstring "H-283 shows the level tower's limit is Plancherel, not the zeros"). Obstructions:
**proof.md l.27111, H-283** (Gross trace formula + Serre equidistribution, theorem-grade composition): `(12/(p−1))·Tr B_p(m) →
[m is a square]`, hence "no functional of the level-p cusp forms … converges as p → ∞ to a quantity that depends on a single
zero of ζ. The level tower is zero-free by construction"; `BoundedSpectrumObstruction.not_hermitian_door_of_bounded_spectrum`
(theorem); proof.md 29075–29100 (kills "moment towers, fixed graphs, fixed measures", leaves a width tower at fixed level);
`AutomorphicScattering` header: at s = 7/8 "the completed numerator has the sign of ζ(3/4) < 0, whereas every finite
positive-prime Euler-factor quotient … is positive. Thus the ordinary Euler products cannot converge even pointwise … An
all-level construction must include analytic continuation/renormalization and a zero-preserving locally uniform limit."
Ch7 l.1572 (Link 13): L(f₆, s) as the Hartnoll–Yang partition function — the Euler product, no Brandt determinant.

**B. Receipt 193.** `experiments/sage/ch14_number_theory/193_assembly.sage` (+ `193b_assembly_separated.sage`): the partial
product `∏_{ℓ<200, ℓ≠167} det(I − T_ℓ ℓ^{−s} + ℓ^{1−2s} I)^{−1}` on B(167), 45 primes, float64, at s = 2, ½, ½ + 14.13i and
σ = 0.4, 0.5, 0.6; prints GROWING/SHRINKING. **No saved output** (nothing in `_out/`, no README section). Docstring identity
"= ζ(s)ζ(s−1)·∏_f L(f,s) (the full Hasse–Weil zeta of X₀(167))" is never checked (and the Hasse–Weil zeta of X₀(N) is
ζζ(s−1)/∏L(f,s); the 167 factor is missing). **193b's own docstring: "193 crashed to zero at s=1/2 because the EULER PRODUCT
doesn't converge for Re(s) ≤ 1. The crash was the product diverging, not the ζ-zero emerging."** 194: "Cuspidal Euler product
converges (~1.0 at s=2); Eisenstein diverges (Mertens growth from ζ(1) pole)". README l.12210: "finite Euler products are BLIND
to ζ's zeros" (receipt 155); 196/199b/200 "Euler product artifacts (killed by 201 DH discriminator)". Ch11's own receipt 193
is a different script (the line digraph `L_WB`: π_d ≥ 0, a directed Ihara zeta with a valid Euler product). **So the Bridge
`BowenLanford` header's citation "thesis receipt 193 (the Hasse–Weil product of X₀(p))" points to an unsaved, unchecked
computation whose follow-up records divergence; the sentence "which converges only where its Euler product does" is correct,
the receipt behind it is not evidence.**

**C. 273–275 "exterior Gram pencil":** no exterior powers; "exterior" = the complement `I^c` of the window in the Weil form;
Rayleigh–Ritz for the de Bruijn–Newman kernel's pencil; 273 killed at 76 min, 274 (arb) "derivative pencil falsified (kept)",
275 unfinished. **D. 324/326:** the computation part exact (2H−2 roots on Im z = 0, 2 at ±0.3466); 324(B), (C) retracted by 326
(forced rescale a = 1/log q; gain 0.0); 324(A) stands (Deligne); recorded retracted in PROOF_ROUTE, RH_PROOF_PATH, LEAN_LEGO_CHASE.
`tower_limit_identity_2026` (324's cited axiom) exists only in markdown, no .lean hit outside Recovery copies.

**§1 additions:** `WalkCountsToDeterminant.elem167` (native_decide; Faddeev–LeVerrier from Sage walk counts; bridge to
`Matrix.det` open); Ch10 §10.1.3b gauged action (negative-definite Grassmann form on a gauge slice, repaired by a charged boson,
"model assumption"); Ch10 §10.1.4 (`F(t) = t^{15}P(t^{−1} + 2t)`, 28 of 30 roots on |t| = 1/√2, E−V = 15/2 "not an ordinary
finite-graph edge count"; the 98-link spin edge operator not identified with the Brandt pencil); Ch13 l.344–380 (the N_{B_k}
resolvent family 4, 20, 18, 38, 60, 144 ≠ Bass log-derivative 4, 5, 10, 13, 24, 83), l.2466–2486, l.2556 (Borcherds-to-graph
map and global transfer "not supplied"), l.3964–3968 ("assembling known global L-functions, adding the ramified and
archimedean factors, and using analytic continuation do not by themselves prove global RH"). Ch11 receipts 142, 163, 164, 170,
171 as in addendum 1; ch16 02, 38 (two self-contradictions in its output), 52, 161, 215* as in addendum 1.
**§5:** no Plücker, Bowen, Hasse–Weil product, Witten index, exterior power in the thesis Lean; `FrobeniusTrace` "Nothing here
touches ζ's zeros"; `HankelTower.rh_of_hankel_converges` conditional, `HankelConvergenceObstruction.no_hankel_convergence`.
