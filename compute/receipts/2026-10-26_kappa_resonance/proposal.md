# exp_kappa_resonance — proposal (written before any run, 2026-10-26)

## The hint (register `scratchpad/hints/hints.md`, section C, item C1 — quoted)

> **C1. κ is conserved as the window grows, and the primes are where it could change (H15, H16, with H14)**
> Tom 10-21 00:38–00:43: "Prime are resonances.. so the window s make sense"; "Its the photon.. it perfectly colour
> balanced"; "yes like 2d naviar stokes". LP l.2170–2172: κ "can change only where the form on the span degenerates, 'a
> zero-energy resonance'". Untouched part: the evolution in L and the location of near-degeneracies. Only three discrete N
> were ever measured.
> - **QUESTION:** As the window length L grows continuously (L ∈ [1.0, 7.0], step ≤ 0.005, fixed-shape span rescaled with L
>   …), where do the generalized eigenvalues of the pole-free window form `Q = arch − comb` come closest to zero for ζ (second
>   eigenvalue; the first is the pole), L(η) (first eigenvalue), and the Davenport–Heilbronn function (control; off-line pair
>   at 0.80852 + 85.69935i)? Are those near-degeneracies at the resonances `L = log n` (n a prime power entering the comb),
>   and does κ change anywhere?
> - **HYPOTHESIS (Tom's reading, LP §7.12.6):** for ζ and L(η), κ stays at 1 and 0 for every L (conservation), and the local
>   minima of the near-zero eigenvalue sit at the resonances `L = log(prime power)` (within the cutoff width δ). For DH, κ
>   changes exactly once below its first off-line height, at the L where the span's frequency reach first covers 85.70,
>   through an eigenvalue passing through zero (a zero-energy resonance).
> - **WHAT WOULD REFUTE IT:** near-degeneracy minima for ζ / L(η) no closer to `log(prime powers)` than for a control comb
>   with the same weights at shuffled positions (equal effort, five seeds); or DH's κ changing at an L unrelated to the reach
>   threshold, or changing with no eigenvalue crossing zero (a jump through the null space). A crossing for ζ or L(η) at these
>   heights would be an instrument error (RH is verified there), not evidence.

Cited hints: H15 (Tom 10-21 00:43 "yes like 2d naviar stokes"; LP l.2170–2172 "the statement to prove is that κ = 1 is
conserved, the way the vanishing vortex-stretching term conserves enstrophy"; κ "can change only where the form on the span
degenerates, 'a zero-energy resonance'"), H16 (Tom 10-21 00:38 "Prime are resonances.. so the window s make sense"), H14
(Tom 10-21 00:41 "Its the photon.. it perfectly colour balanced": the pole as the one ghost; κ = 1 for ζ, the negative
eigenvector is the mirror mode cosh(w/2)).

## Exact objects

Thesis normalization, identical to `pontryagin_index/mp_window.py` and `dh_control` (`fl_windows.py`, `common.py`):
for even real g supported in |u| < L/2, A_ij(t) = ∫ g_i(u) g_j(u+t) du (support |t| < L),
* Comb_F = 2 Σ_{n < e^L} Λ_F(n) n^{-1/2} A(log n);
* Arch (real-space exact ψ representation, as mp_window/fl_windows):
  ζ: A0(ψ(1/4) − log π) + 2[∫_0^L (A0 − A(t)) e^{−t/2}/(1 − e^{−2t}) dt + A0 Σ_k e^{−(1/2+2k)L}/(1/2+2k)];
  L(η) (= ζ_{ℚ(∛2)}/ζ, Γ_C, q = 108): A0(log(108/4π²) + 2ψ(1/2)) + 2[∫_0^L (A0 − A) e^{−t/2}/(1 − e^{−t}) dt + A0 Σ_k e^{−(1/2+k)L}/(1/2+k)];
  DH (Γ_R(s+1), q = 5): A0(ψ(3/4) + log(5/π)) + 2[∫_0^L (A0 − A) e^{−3t/2}/(1 − e^{−2t}) dt + A0 Σ_k e^{−(3/2+2k)L}/(3/2+2k)];
  χ₋₄ baseline (Γ_R(s+1), q = 4) likewise.
* Pole (ζ only) = 2 M0 M0ᵀ, M0_i = ∫ g_i cosh(u/2) du. **Q = Arch − Comb** (pole removed), W = Q + Pole.
* Λ: ζ von Mangoldt; L(η) from mp_window.py's `lambdas()` (key 'eta', copied verbatim); DH from the formal −f'/f recursion
  of `common.py` (a(n mod 5) = (0, 1, κ, −κ, −1)), at working precision; χ₋₄ likewise.
* Eigenvalues generalized against the L² Gram Nm = A(0) (Rayleigh quotients), κ = number of negative eigenvalues.

**Spans (fixed shape, nested, rescaled with L).** Exactly fixed shape requires a taper that scales with L (mp_window's β has
an absolute width δ = 1/4, so it is not fixed-shape); I use trigonometric-polynomial tapers, for which A(t), M0 and the
Fourier transforms are closed forms, so the whole L-sweep can be done at 40–60 digits:
* **S_T** (primary): g_k(u) = cos(2πku/L)·cos²(πu/L), k = 0..15 (M = 16). C¹ at the window edge; a comb term n enters at
  L = log n with onset ∝ (L − log n)^5.
* **S_0** (sharp-entry): g_k(u) = cos(2πku/L), k = 0..15, untapered: A(t) has a linear onset at t = L, so every comb term
  enters with a kink of Q(L) exactly at L = log n — the sharpest possible "resonance". This span gives the hint its best
  chance in (ii).
* **Targeted DH spans** (the dh_control recipe): {cos((ω_c + 2πj/L)u)·taper, j = −3..3}, ω_c = 85.69935 and 114.16334,
  taper ∈ {cos²(πu/L), none}, float64 (eigenvalues O(1)); plus a fine-L rerun of dh_control's own β-taper HF instrument
  (copy of `fl_windows.py`/`jw_copy.py`, read in full) to place *their* reach threshold, which dh_control bracketed only as
  N = 46 (L = 3.83) no / N = 100 (4.61) yes for 85.7 and N = 100 no / N = 185 (5.22) yes for 114.16.
  Note: on a fixed-shape span the reach 2π·15/L *falls* with L; the standard span covers 85.7 only for L < 1.1, where its
  resolution 2π/L ≈ 6 is far coarser than the line-zero spacing (≈ 1.5–2.6) there. The 85.7 pair therefore never "comes
  within reach" of S_T/S_0 as L grows; the targeted span is where the DH threshold lives.

**Grid.** L ∈ [0.5, 7.0], step 0.005 (1301 points; the brief's [1, 7] plus log 2 = 0.693). Every κ change is bisected to
|ΔL| < 1e−8 with the eigenvalue followed through it.

**Precision.** mpmath dps = 40 everywhere on S_T, S_0; dps = 60 recomputation at every 10th grid point for ζ, η, DH: the
difference is the error estimate, eigenvalues inside 100× it count as unresolved. Arch integral: Gauss–Legendre in s = t/L
(integrand analytic on [0, 1], nearest singularity at distance 2π/L ≥ 0.9), 240 and 320 nodes compared.

**Gates (before any sweep is believed).** (G1) explicit formula on S_T at L = 2.5, 4, 6: Q + Pole for ζ against
Σ_{γ>0} 2 Re ĝ_i(γ)ĝ_j(γ) over the first 1500 ζ zeros (tail ~ γ^{-5}); for DH against its zero list (dh_control
`zeros_DH.json`, both members of each off-line pair); for L(η) against PARI `lfunzeros` of ζ_{ℚ(∛2)}/ζ if available.
(G2) dps 40 vs 60. (G3) at L = log 46 the κ's and pole picture agree with mp_window/dh_control (ζ 1, η 0, DH 0).

## Measurements

(i) κ(L) for ζ, L(η), DH on S_T and S_0, and DH on the targeted spans; every change located, with the crossing
eigenvalue's slope dλ/dL there (transversal ⇒ a zero crossing; κ changing with no eigenvalue near 0 ⇒ a jump through the
null space, which is impossible for a continuous pencil with Nm > 0 — a numerical alarm). For DH: L* against dh_control's
bracket and against the fine rerun of their instrument.

(ii) Feature locations versus L = log(prime power), for ζ and L(η) on S_T and S_0:
* type A: interior local minima in L of the near-zero eigenvalue (ζ: λ₂; η: λ₁);
* type B: interior local minima of log(λ_{i+1}/λ_i) for consecutive positive eigenvalues, all i (avoided crossings);
* type C: interior local minima of d log λ_near/dL (where the near-zero eigenvalue is pushed down fastest).
Statistic: features in L ∈ [1.0, 3.6] (prime powers 3 … 32, gaps ≥ 0.03, resolvable on the 0.005 grid): median distance to
the nearest log(prime power) (D_P), fraction within 0.02, and the signed offset to the nearest prime-power entry below.
Controls, same feature extraction (equal effort): **shuffled combs**, 10 seeds each for ζ and η — the same values
2Λ(n)n^{−1/2} moved by a random permutation of the integer labels inside each dyadic block [2^j, 2^{j+1}) ("same values,
permuted logs", scale profile preserved; the fraction of shuffled positions that stay on prime powers is reported);
**arch alone** (comb removed); and a uniform-points null for D_P. The κ of every control is tracked too.

(iii) ζ: cosine of the λ₁ eigenvector with the mirror mode m(u) = cosh(u/2)·1_{|u|<L/2} (against m, cos_w, and against its
span projection, cos_s), and λ₁ against −R_pole(L), R_pole = 2 M0ᵀ Nm⁻¹ M0 (the largest pole Rayleigh quotient), at every L.

(iv) Conserved quantities, proposed before the run:
* C1 κ(L) itself, and the **index excess** Ω(L) = κ(Q) − κ(−Pole) (0 for ζ and η under RH, should jump 0 → 1 for DH).
* C2 the **pole-blind form**: the compression of Q to M0⊥ = {g : M0(g) = 0}. For ζ it equals the compression of W, which is
  a Gram of the zeros (≥ 0 under RH): its κ = 0 and its lowest eigenvalue μ⊥(L) ≥ 0 should be conserved; for η and DH it is
  Q itself.
* C3 the **stretching term** (the Navier–Stokes reading made literal): by the explicit formula
  Q + Pole = G_line + S_off, G_line = Σ_{line zeros} 2 Re ĝĝᵀ ≥ 0 and S_off = Σ_{off-line pairs} 4 Re ĝ(τ)ĝ(τ)ᵀ, an
  indefinite rank-2 piece per pair. S_off is the analogue of the vortex-stretching term: if it vanishes identically, κ = κ(−Pole)
  is conserved; κ can rise only where S_off's negative direction outweighs G_line on the span. For DH (S_off from its two
  known pairs, closed-form ĝ at complex τ) I measure ‖S_off‖ on the span and λ_min(Q − S_off) through the threshold.
* C4 the **pole fraction** Φ(L) = −λ₁(Q_ζ)/R_pole(L) (expected ≈ 1; 1 − Φ measures the zero side in the mirror direction),
  and sgn det(Q)·(−1)^κ (redundant check).

## Expected outcome under the hint
ζ: κ = 1 and η: κ = 0 at every L on both spans (no crossing); the λ₁ eigenvector of ζ is the mirror mode at every L.
"Primes are resonances": the type A/B/C features sit at L = log(prime power) (within the onset width), measurably closer
than the shuffled-comb controls' features sit to log(prime powers), and arch-alone shows no such alignment. DH: κ goes
0 → 1 exactly once per off-line pair on the targeted span, through a transversal zero crossing, at an L consistent with
dh_control's reach bracket (85.7 in (3.83, 4.61), 114.16 in (4.61, 5.22)).

## What refutes it
* (ii) median D_P of the true-comb features not smaller than that of the shuffled controls (rank among the 11 combs not in
  the bottom 2), or not smaller than the uniform null — "primes as resonances" refuted on these spans;
* DH κ changing at an L outside the bracket of its own instrument, or with no eigenvalue crossing zero, or more than once per
  pair;
* any κ change for ζ / η = instrument error (to be traced, not reported as evidence).

## A-priori remarks (so the verdict is honest)
1. κ(L) is integer-valued and the eigenvalues of a pencil (Q(L), Nm(L)) with Q, Nm continuous in L and Nm > 0 are continuous;
   so κ can change *only* through an eigenvalue crossing zero. The first half of (i) ("only through a zero-energy resonance")
   is a theorem for any continuous family, true for ζ, η, DH, the shuffled combs and arch alone alike. Its content is *where*.
2. Q(L) is smooth in L between comb entries, so crossings can occur anywhere, not only at log n; whether they occur at log n
   is an empirical question about this family.
3. For ζ and η the explicit formula makes Q + Pole the Gram of the zeros' transforms on the span: any eigenvalue feature is a
   zero-side feature; the comb positions enter only through the identity. Arch alone (no comb) is expected to gain negative
   squares as L grows (span frequencies 2πk/L falling below the arch kernel's root τ₀ = 6.29), so "κ can change" is generic
   for an incomplete form; the comb is what keeps it fixed.
4. On S_T comb entries are smooth (onset (L − log n)^5), so any entry-related feature will be displaced to L > log n; S_0 has
   kinks at exactly log n by construction, for the shuffled comb at its own positions likewise.
