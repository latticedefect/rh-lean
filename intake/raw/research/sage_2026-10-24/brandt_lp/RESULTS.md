# brandt_lp: OpenAI's probe architecture lifted onto the Brandt rows (2026-10-24)

The design computation asked for in LIVE_PROOF §7.3/§7.5: put the Brandt row family (class-group twists `P_{η'}` at a
Brandt level p) into OpenAI's probe slot (`ForceHalf.PrimitiveContractAt θ c ω σ`) and compute the boundary θ it
gives. Scripts and rerun commands: `README.md`. Every LP is solved exactly (Sage MILP, PPL backend, ℚ arithmetic).

**Verdict, in one paragraph.** No. Under the theorem that exists (Deshouillers–Iwaniec), the Brandt probe gives
**θ = 1** (no zero-free strip). With the most favourable normalization this is an exact LP optimum with a ℚ
certificate, and no row family, amplifier or cross-row cancellation changes it, because the certificate does not use
them. Two facts force this, and both are structural, not artefacts of the model:
1. **Window/dual complementarity.** A row's Fricke dual vanishes on exactly the range where its forward data equals
   L(η). So on rows whose window covers the probe, the dual is either empty (then the probe *is* the signal, and the
   low bound is a Mertens bound for 1/L(η), which is RH strength) or at least as long as the probe (no saving).
   OpenAI's gain comes from a dual that is *shorter* than the probe. The Brandt family has none.
2. **Dimension.** The window forces p ≥ x·|D| ≥ x. Any large sieve over the level-p eigenbasis has diagonal at least
   dim ≈ p/12, so the sieve constant is at least (p + K)^1. With Cauchy–Schwarz over the rows, that is the trivial
   bound.

A boundary below 0.8749571 would need one of two things. Either a "sieve" with exponent s ≤ 3/4 on (p + K), which is
false for general coefficients (the diagonal forbids s < 1) and would be Mertens-type cancellation for the level
family. Or an amplifier in which more than count^{5/6} of the rows are the target row (z > 5/6), where the family
actually has z = 1/3. The floors 13/15, 6/7, 3/5 do not apply to the Brandt detector. They are replaced by the
dimension wall θ ≥ (1 + s)/2, which is stronger. The "L, not 1/L" mismatch costs only an Euler-clause wall at 2/3,
which does not bind.

---

## 0. What was read

* LIVE_PROOF §7.1, §7.3, §8: the slot (low bound J = O(x^{θ+c+ω}), high bound J − signal = O(x^{β+c−σ}),
  σ₀ = 11/12 − ℓ/4, z₀ = 1/6, floors) and the walls (13/15 low side, θ* ≈ 0.8749571, penalty (M + ℓ − 1)/2).
* `theta_star_sage/full_lp.sage`, `rownorm_lp.sage`, `certify.sage`, `slacks.sage`, `theta_star_step1.md`.
* Gap note §§2–3, 4a–4c, 4k, 4o, 4u; `ceiling_lp.sage`, `ceiling_constants.py`. The scripts `low_side_lp.py`,
  `combined_lp.py` and `push_boundary.py` were listed but not opened: their models are the ones `ceiling_constants.py`
  documents.
* `Bridge/BrandtProbe.lean` (RowFamily, RowSieve, DualRow, brandt_low_bound, brandt_high_bound) and `BrandtTower.lean`
  header.
* `../brandt_rows/RESULTS.md` (all steps) and `../forward_zeros/RESULTS.md` §§0–1.

## 1. (i) Sanity: OpenAI's own LP

| run | θ* (exact LP value) | decimal | binding |
|---|---|---|---|
| `openai_full_lp.sage` (verbatim copy), variant 'paper' | 696932647505/796533561849 | 0.87495703996 | — |
| `run_openai.sage` (parametric copy, default parameters) | 696932647505/796533561849 | 0.87495703996 | low branch 0; low branch M+ℓ−1; high bins δ = 0.3901, 0.3880 at y = 0 |

This is the cutting-plane value at 1e−12 tolerance; theta_star_step1.md's converged value is 0.87495706980. Optimal
lengths l_x = 0.35507, l_y = 0.47809, ℓ = 0.16684, M + ℓ = 1, as in theta_star_step1.md. Both copies agree to the last
digit. (Logs: `openai_full_lp.log`, `run_openai.log`.)

## 2. Model B: the Brandt probe as an LP (`brandt_lp.sage`)

### 2.1 The probe

* Scale x (probe length); all exponents are in units of log x. Target η: a ring class character (D₀ = −108 in the
  measured data).
* **Rows:** pairs (D, η′) with D inert at p, |D| ≤ Q = x^q, η′ ∈ Pic(O_D)^∨. Row vector P_{η′}; window
  N_D = p/|D| (Deuring; measured exactly in brandt_rows step 1, first failure at ⌈p/108⌉).
* **Window constraint:** the probe is exact on the window only if N_D ≥ x for every row, so **P ≥ 1 + q** (p = x^P).
* **Row count:** Σ_{|D| ≤ Q} h(D) ≍ Q^{3/2} (Gauss–Lipschitz–Mertens–Siegel average; a theorem), so r ≤ 3q/2,
  where R = x^r is the number of rows used.
* **Row data on the window:** S_r(n) = ⟨P_r, T(n)P_r⟩ = c·a_{η′}(n) for n < N_D, and the scalar Möbius inverse is
  μ_{η′}(n), the coefficients of 1/L(η′), **exactly** (brandt_rows step 3b: μ_η = μ_L for n ≤ N). On squarefree n,
  μ_{η′}(n) = μ(n) a_{η′}(n), which is linear in the row data. The square part carries χ_D(m), depends only on D, and
  is split off by m (a short sum, m ≤ √x).
* **Probe:** J = Σ_r c_r J_r with J_r = Σ_n μ_r(n) k(x/n) and |c_r| ≤ 1. The amplifier puts c_r = 1 on the
  A = x^a rows whose L-function is L(η): the imprimitive lifts D = D₀f², f ≤ (Q/|D₀|)^{1/2}. So **a ≤ z·r**, with
  multiplicity exponent z (section 2.3). The other rows are their own 1/L signals, controlled through β (high side).

### 2.2 Constraints (each states whose it is)

| constraint | form | source |
|---|---|---|
| window | P ≥ 1 + q | **Brandt** (Deuring window; exact in Sage) |
| count | r ≤ 3q/2 | **Brandt** (class number average, theorem) |
| amplifier | a ≤ z r, a ≤ r | **Brandt**; z = 0 / 1/3 / 1/2 (section 2.3) |
| sieve | Σ_r \|J_r\|² ≤ Δ‖b‖², ‖b‖² = x, log Δ = dl | **Brandt** RowSieve, four variants below |
| collision | g ≥ 0, g ≥ r − P | **Brandt**: more than ≈ p CM vectors on p/12 classes must collide (top Gram eigenvalue ≥ R/p) |
| low | θ ≥ (r + dl + g + 1)/2 − a + λ_low | **OpenAI's architecture**: Cauchy–Schwarz × sieve × row count; signal amplified by A |
| floor bin | θ ≥ ½ + κ r − a + λ_high | **OpenAI's** `floor_le_bin` logic: every row has zeros near ½, so R = all rows, each paid at κ |
| DH bins | κ·2(1 − a_k) r + a_k ≤ a + θ for a_k ∈ [½, θ] | **hypothesis**: density-hypothesis counts for the ring class family (best case, as gap note §3) |
| Euler clause | θ ≥ 2/3 (optional) | **Brandt**: the "L, not 1/L" factor (section 4) |

The DH bins are linear in a_k, so only the endpoints count. a_k = ½ is the floor bin. a_k = θ gives
2κ(1 − θ) r ≤ a ≤ z r, which is bilinear. Since a enters only with a + sign, a = z r at the optimum, and the top bin is
the disjunction **r = 0 or θ ≥ 1 − z/(2κ)**. Both branches are solved exactly and the smaller value is reported
(column "br").

Sieve variants (dl = log Δ):
* `opt`: Bessel over orthonormal rows, weight-1 normalization, DI diagonal: dl ≥ s·max(P, 1), plus collision g. This
  is the most favourable reading: it drops the √n of the weight-2 operator.
* `DI`: Deshouillers–Iwaniec as it applies to the operator T(n), which is unnormalized, eigenvalues ~ √n:
  dl ≥ s·max(P, 1) + 1.
* `Lean`: `RowSieve` exactly as stated in `BrandtProbe.lean`, with RHS C(p + K)^{1+ε}‖a‖² Σ_r cm_r² and no Bessel:
  dl ≥ s·max(P, 1) + r.
* `deligne`: pointwise Deligne d(n)√n·cm (`rows_short_sum_trivial`): dl ≥ r + 2. `deligne_w1`: pointwise on the
  window, |a_η(n)| ≤ d(n): dl ≥ r + 1.

### 2.3 The gain: what z is

* **(a) z = 0.** No amplification: rows bounded one by one (`Ceiling.ceiling_rowwise` style).
* **Imprimitive multiplicity, z = 1/3.** The target L(η) occurs once for each order of conductor f with D₀f² ≤ Q,
  i.e. Q^{1/2} times, against Q^{3/2} rows. So z = 1/3 in row-count units. Their row data differ from 6a_η at primes
  dividing f (old-form Euler factors). Here these are treated like OpenAI's slot-prime corrections, a modelling
  assumption.
* **(b) Hecke-square gain.** "Squares supply ζ(2z), pole at ½" (gap note §4c) gives a gain of ½ per unit of the
  variable whose squares are counted. If that variable is |D| (the squares f² in D₀f²), it is exactly the z = 1/3
  above in row-count units. If it is the Hecke index n (§4c's level-aspect trace average), the gain is z = ½. Both are
  run. **Caveat, from §4c and unchanged here:** the square gain comes with no 1/L(η). The main term collapses onto
  squares and the signal becomes the Möbius sum itself (MoebiusDoor). So z = ½ is an upper bound on what (b) could
  give, not a construction.

### 2.4 Results

**(ii) Trivial (Deligne) bound** and **(iii) Deshouillers–Iwaniec, s = 1 (+ε)** (`brandt_lp.log`; all values exact):

| sieve | z = 0 | z = 1/3 | z = 1/2 | optimum point |
|---|---|---|---|---|
| Deligne pointwise, weight 2 (d(n)√n) | 3/2 | 3/2 | 3/2 | r = 0, P = 1 |
| Deligne on the window (d(n)) | 1 | 1 | 1 | r = 0, P = 1 |
| DI, `opt` (most favourable) | **1** | **1** | **1** | r = 0, P = 1 |
| DI, `DI` (weight-2 operator, extra K) | 3/2 | 3/2 | 3/2 | r = 0, P = 1 |
| DI, `Lean` (RowSieve as stated) | 1 | 1 | 1 | r = 0, P = 1 |

**Exact certificate, DI `opt`, z ≤ 1/2** (`brandt_lp.json`, key iii; verified in ℚ by the script):
1·[low] + ½·[dl ≥ s] + ½·[g ≥ 0] + ¾·[a ≤ r/3] + ¼·[a ≤ r] ≡ θ − 1.
In words: θ ≥ (r + s + 1)/2 − a ≥ (1 + s)/2 + r(½ − z). Cauchy–Schwarz over R rows costs R^{1/2}, which is never less
than the amplification A = R^z when z ≤ ½. The certificate uses neither the window, nor κ, nor the high side, so
**no row family, no cross-row cancellation and no zero-density input can lower θ below (1 + s)/2 when z ≤ ½.**
Binding: low, sieve diagonal (dl ≥ s), amplifier.

**(iv) θ as a function of the sieve exponent s** (variant `opt`; identical for z = 0, 1/3, 1/2):

| s | 0 | 1/8 | 1/4 | 3/8 | 1/2 | 5/8 | 3/4 | 7/8 | 1 | 9/8 | 5/4 | 3/2 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| θ | 1/2 | 9/16 | 5/8 | 11/16 | 3/4 | 13/16 | 7/8 | 15/16 | 1 | 17/16 | 9/8 | 5/4 |

θ(s) = (1 + s)/2 exactly. The s needed (each attained exactly by the LP, with certificates in `brandt_lp.json`, key
iv_targets):

| target θ | 0.8749571 | 7/8 | 5/6 | 2/3 | → ½ |
|---|---|---|---|---|---|
| s needed | ≤ 0.7499142 | 3/4 | 2/3 | 1/3 | → 0 |

Every one of these is **below the diagonal**. For any sieve over a basis of the level-p space, a = δ_{n=1} already
gives Σ_f 1 = dim ≈ p/12, so (p + K)^s ≥ p/12 forces s ≥ 1. An "s < 1" is not a better large sieve. It is cancellation
specific to the coefficients b_n = μ(n)k(x/n), i.e. a Mertens bound for the level family: RH-type input.

**(v) The "L, not 1/L" loss swept** (variant `opt`, z = 1/3, Euler wall 2/3 imposed; `brandt_lp.log` section v):

| s | λ_low = 0 | 1/16 | 1/8 | 1/4 | λ_high = 0 | 1/16 | 1/8 | 1/4 |
|---|---|---|---|---|---|---|---|---|
| 1 | 1 | 17/16 | 9/8 | 5/4 | 1 | 1 | 1 | 1 |
| 1/2 | 3/4 | 13/16 | 7/8 | 1 | 3/4 | 3/4 | 3/4 | 3/4 |
| 1/4 | 2/3 | 11/16 | 3/4 | 7/8 | 2/3 | 2/3 | 2/3 | 3/4 |
| 0 | 2/3 | 2/3 | 2/3 | 3/4 | 2/3 | 2/3 | 2/3 | 3/4 |

So θ = max(2/3, (1 + s)/2 + λ_low, ½ + λ_high). A low-side loss adds one for one. A high-side loss binds only through
the floor bin, and only when it exceeds s/2. Section 4 finds that the actual loss is λ_low = 0 plus the Euler wall at
2/3.

**(vi) With and without the Hecke-square gain; the z the probe would need** (s = 1, variant `opt`):

| z | 0 | 1/6 | 1/3 | 1/2 | 2/3 | 5/6 | 7/8 | 11/12 | 1 |
|---|---|---|---|---|---|---|---|---|---|
| θ (κ = 1, ½, 0 all equal) | 1 | 1 | 1 | 1 | 1 | 1 | 7/8 | 3/4 | 1/2 |
| branch / point | r = 0 | r = 0 | r = 0 | r = 0 | r = 0 | r = 0 | r = P = 3 | r = P = 3 | r = P = 3 |

For z > 5/6, θ = 7/2 − 3z at r = P = 3 (rows just fill the level space, |D| = x², p = x³). Below 0.8749571 needs
z ≥ 0.875014, 5/6 needs z ≥ 8/9, 2/3 needs z ≥ 17/18, and ½ needs z = 1. Certificate at z = 7/8 (branch B):
¾[low] + ¼[floor] + ⅜[g ≥ 0] + ⅜[window] + ¼[count] + 1·[a ≤ zr] + ⅜[dl ≥ sP] ≡ θ − 7/8.
**z > ½ is impossible for this family.** More than R^{1/2} of R orthogonal row vectors cannot carry the same
L-function, and the actual value is z = 1/3. κ (cross-row cancellation) changes nothing at any z, because the low side
binds.

## 3. Model T: the literal lift-and-shift, OpenAI's LP with Brandt constants (`brandt_template.sage`)

This keeps every OpenAI constraint (row-norm branches, Gram length 11b/6, supply 7h ≤ 37ℓ, small rows, floor bin, the
high side with OpenAI's R*(δ, y)) and swaps the constants. Brandt structure, when switched on, means:
* the level exponent P ≥ 1 + 2h/3 (window, with row count h = (3/2) log|D|_max);
* a dimension loss (P − h)₊/2;
* a sieve term (s − 1)P/2, credited when s < 1;
* complementarity M + ℓ ≥ 1.

| z₀ | OpenAI structure only | Brandt structure s = 1 | s = 3/4 | s = 1/2 | s = 0 |
|---|---|---|---|---|---|
| 1/6 (OpenAI) | 0.8749570 | 1.2208333 | 1.0229167 | 0.8597379 | 0.6822426 |
| 0 (case a) | 1.0195794 | 1.4058390 | 1.2127059 | 1.0195728 | 0.7913991 |
| 1/3 (imprimitive / squares in \|D\|) | 0.7360793 | 1.0750000 | 0.8685897 | 0.7227072 | 0.5607958 |
| 1/2 (squares in n, hypothesis) | 0.5961098 | 0.9102564 | 0.7019231 | 0.5834143 | 0.4260204 |

Binding at s = 1, z₀ = 1/3: window, dimension g = P − h, complementarity, low branches 0, (1+3ℓ−2M)/4 and M+ℓ−1, Gram
length (P = 1.583, g = 0.708). The s needed in Model T (`template_sneeded.log`; bisection on s ∈ [0, 1], so s < 0 is
not searched):

| z₀ | θ ≤ 0.8749571 | ≤ 5/6 | ≤ 2/3 | ≤ ½ |
|---|---|---|---|---|
| 0 | s ≤ 0.2155 | 0.1096 | not at s ≥ 0 | not at s ≥ 0 |
| 1/6 | 0.5361 | 0.4294 | not at s ≥ 0 | not at s ≥ 0 |
| 1/3 | 0.7576 | 0.7063 | 0.3319 | not at s ≥ 0 |
| 1/2 | 0.9576 | 0.9077 | 0.7021 | 0.2350 |

**How to read Model T.** The "OpenAI structure only" column (0.736 at z₀ = 1/3, 0.596 at z₀ = 1/2) is what an
uncritical lift-and-shift would claim. It is an artefact, for two reasons:
* the template's gain −z₀h is OpenAI's Poisson gain, which presupposes a dual shorter than the probe, and the Brandt
  family has none (complementarity, section 4);
* the template's sieve diagonal is the row count U, while the Brandt sieve's diagonal is the dimension p ≥ x|D|.

Once the window and the dimension are imposed, every z₀ the family can supply gives θ > 1 at s = 1. Even the
hypothetical z₀ = ½ gives 0.910 > 0.8749571 at the theorem (s = 1) and needs s < 0.958, which is below the diagonal.
The s = 0 column falls below ½ for z₀ = ½. Model T has no θ ≥ ½ floor, which is a further sign that the template is
not a model of the Brandt probe at small s. Model B is the faithful model. Model T is reported because the task asked
for the literal copy.

## 4. The three structural facts behind the numbers

**4.1 Window/dual complementarity (exact in exponents; consistent with brandt_rows step 3a).** For a row of
discriminant D:
* the forward data equal c·a_η(n) for n < N_D = p/|D|;
* the Fricke dual satisfies D(n) = 0 for n < N_D (both exact in Sage);
* the split with forward length x has dual length p/x, nonzero only if p/x ≳ N_D, i.e. |D| ≳ x;
* the window covers the probe only if |D| ≤ p/x.

Both hold only if x ≤ |D| ≤ p/x, i.e. p ≥ x², and then the dual length is p/x ≥ x. So on window rows the Fricke dual
is either (exponentially) empty or at least as long as the probe. The data agree: at x = N, |Dsum| = 0.742, 1.7e−4,
1.3e−11 at p = 5003, 20021, 50021 (the e^{−2πNx/p} decay; brandt_rows 3a, 3a''). When the dual is empty, J = signal
identically, and the low clause is a bound on the signal itself, the same situation as `photon_low_iff_photonSignal`.
The scalar Möbius-inverted data has no functional equation at all (brandt_rows step 3a). So "the dual-side short sum
of the inverted level data" of §7.3 does not exist as an object.

**4.2 Dimension (the sieve diagonal).** The window gives p ≥ x|D₀| ≥ x. Any sieve over the level-p eigenbasis has
constant ≥ dim ≈ p/12 (take a = δ₁). In Model B this is dl ≥ s·max(P, 1) with s ≥ 1. The low side is then
θ ≥ (1 + s)/2 + r(½ − z) ≥ 1, which is the certificate of section 2.4.

**4.3 The "L, not 1/L" factor, quantified (`lnot1L.sage`, exact local algebra).**
* **The scalar inverse has no mismatch on the window.** The scalar Möbius inverse of the row sequence equals μ_η on the
  window (brandt_rows 3b).
* **The operator inverse does.** The mismatch is in the *operator* inverse Σ μ_T(n) T(n), whose pairing ⟨P_η, μ_T(n)P_η⟩
  is the object a sieve over Hecke operators acts on: it is linear in T, because μ_T(q) = −T_q and μ_T(q²) = q. Its
  local factor is N_q = 1 − aX + qX², against D_q = 1 − aX + χ(q)X² for 1/L(η), with X = q^{−s}.
* **The ratio factors.** Exactly, G_q = N_q/D_q = (1 + q^{1−2s})·E_q, and Π_q(1 + q^{1−2s}) = ζ(2s−1)/ζ(4s−2). The
  absolute-convergence thresholds (term a^i q^j χ^k X^n needs Re s > (j+1)/n) are:

| factor | converges absolutely for | worst term |
|---|---|---|
| G = N/D | Re s > 1 | q X² (q − χ at X²) |
| G·(1 − qX²) (ζ(2s−1) removed) | Re s > 3/4 | q² X⁴ |
| E = G/(1 + qX²) (ζ(2s−1)/ζ(4s−2) removed) | Re s > 2/3 | a q X³ |

  Numerically, at D = −108, Σ|log E_q| over q ∈ (10⁵, 10⁶] is 8.7e−4, 3.5e−2, 0.121, 0.226, 1.43 at σ = 0.80,
  0.70, 2/3, 0.65, 0.60. It falls fast with each decade at σ ≥ 0.70, falls slowly at 2/3 and 0.65 (the 1/log q
  of the prime sum), and grows at 0.60. This is consistent with the exact threshold 2/3; it does not prove it.
* **What it costs.** The operator-inverse signal is ζ(2s−1)·E(s)/(ζ(4s−2)·L(η, s)), which brings three things:
  * the pole of ζ(2s−1) at s = 1, an x¹ main term that must be subtracted exactly (its residue is computable from
    the level);
  * poles at s = (2 + ρ_ζ)/4, real part ≤ (2 + β)/4. These are below β once β > 2/3, so they go into the high-side
    error with margin σ_L = (3β − 2)/4;
  * the Euler clause ‖E − 1‖ ≤ ½ (after excluding small primes, as OpenAI does), available only on Re s > 2/3.
* **Net loss parameter.** λ_low = 0, plus a wall at 2/3: the same height as OpenAI's motive wall (gap note §4r). It
  does not bind anywhere above 2/3, and in particular not at the DI optimum θ = 1.

## 5. Walls: do OpenAI's floors apply?

OpenAI's floors (13/15 sextic, 6/7 cubic, 3/5 quadratic; gap note §4a: 1 − 1/n with z₀ = 1/(2n)) come from n-th power
residue-symbol detectors, whose rows collide at most P^{1/n} times. **The Brandt detector has no residue symbols, so
these floors do not apply.** Its collision structure is different:
1. **Rows of one D:** character orthogonality Σ_x η′(x)η″(x)^{−1} = 0 is exact. Cross pairings are 0 on the window,
   with the first nonzero at ⌈p/108⌉ (brandt_rows step 1). There are no collisions.
2. **Rows of different D:** imprimitive coincidences, multiplicity count^{1/3} (z = 1/3). These are the "squares" of
   §4c.
3. **CM vectors on supersingular classes:** there are about p/12 classes, so once the count Q^{3/2} exceeds p the
   vectors must collide. The Gram factor is (r − P)₊; this is equidistribution (Duke), stated as a lower bound only.

The Brandt analogue of `floor_le_bin` ((1 − l_y − ℓ)/2 + h(κ − z₀) ≤ σ₀) is the floor bin of Model B, θ ≥ ½ + r(κ − z).
At r = 0 it is ½, i.e. absent. It binds only at z ≥ 7/8, together with the low side. The wall that does bind is the
**dimension wall θ ≥ (1 + s)/2**, which is stronger than every OpenAI floor at s = 1.

## 6. RowSieve and the Deshouillers–Iwaniec citation

* **The theorem.** It is the holomorphic case of the spectral large sieve, Deshouillers–Iwaniec, *Kloosterman sums and
  Fourier coefficients of cusp forms*, Invent. Math. 70 (1982):
  Σ_{f ∈ B₂(p)} ω_f |Σ_{n ≤ K} a_n λ_f(n)/√n|² ≪_ε (1 + K/p)(pK)^ε ‖a‖², with harmonic weights ω_f ≍ p^{−1±ε}.
  **I did not check the theorem number**, and it is not in Mathlib.
* **Do the row vectors fit?** Yes, via:
  * Gross positivity w_{r,f} = |⟨P_r, f⟩|²/⟨f, f⟩ ≥ 0 (measured; BrandtProbe `photon_free`, brandt_rows 4);
  * Bessel's inequality over orthonormal rows (exact for one D; needs the Gram factor across D);
  * harmonic weights ≍ p^{−1±ε} (Hoffstein–Lockhart lower bound for L(sym² f, 1)).

  This gives Σ_r |Σ a_n Ŝ_r(n)|² ≤ p^{1+ε}(1 + K/p)·K·‖a‖² for normalized rows. The factor K is the √n of the
  unnormalized T(n).
* **The Lean `RowSieve` is not what DI gives.** It has no factor K, and Σ_r cm_r² stands where Bessel would give
  max_r cm_r². On the window (K < N < p) the Lean statement follows from Cauchy–Schwarz and |a_η(n)| ≤ d(n) alone. So it
  is true there but carries no information. Beyond the window I neither proved nor refuted it. In every reading
  (variants `opt`, `DI`, `Lean`) the boundary is θ ≥ 1.

## 7. Modelling assumptions, listed

1. x = Z: the probe scale is the LP's unit (Model B), and OpenAI's lengths are in units of log Z (Model T).
2. Row count Q^{3/2} for |D| ≤ Q, inert D (half of them; constants ignored).
3. Imprimitive lifts have the same L(η) up to Euler factors at f. This is treated as a slot-type correction.
4. DH counts for the ring class family on the high side (best case). The κ sweep shows the high side never binds below
   z = 7/8.
5. The weight-1 normalization (`opt`) is an optimistic reading of DI. The literal weight-2 reading (`DI`) is worse by
   ½.
6. Model T keeps OpenAI's sextic geometry (h = 1 + ℓ − l_x, R*(δ, y), Gram 11b/6), which the Brandt family does not
   have. Model T is a template, not a model.
7. Nothing here uses the high zeros of any L-function. All inputs are exponents.

## 8. Verdict

* **Under the theorem that exists (DI), the lifted probe gives θ = 1.** That is no boundary at all, far above
  0.8749571. In the most favourable normalization this is an exact LP optimum with a ℚ certificate that holds for
  every row family with z ≤ ½. The literal weight-2 reading gives 3/2.
* **What would have to hold.** One of:
  1. a level-family bound with sieve exponent s ≤ 0.74991 on (p + K). This is below the diagonal, so it is false as a
     large sieve, and for b = μ·k it is a Mertens bound for the level-p family (RH-type);
  2. an amplifier with z > 5/6 (≥ 0.875014 for θ < 0.8749571), where the family has z = 1/3 and orthogonality caps z
     at ½;
  3. a duality that shortens window rows. Complementarity (4.1) says the Fricke identity cannot do this.
* **What does not matter.** Cross-row cancellation (κ), zero-density strength and the "L, not 1/L" factor (whose only
  cost is a 2/3 Euler wall) change nothing at the optimum.
* **What a template would claim, and why it is wrong.** Model T, OpenAI's LP with only z₀ swapped, would claim 0.736
  (z₀ = 1/3) and 0.596 (z₀ = ½). These numbers come from importing OpenAI's Poisson gain and its row-count sieve
  diagonal. Imposing the Brandt window and dimension removes them: θ = 1.075 and 0.910 at s = 1.
* **Consequence for the Lean.** `brandt_low_bound` with θ ≤ 41999/48000 does not follow from `RowSieve` + `DualRow`
  in any of the readings computed here. Its `sorry` should be read as an RH-strength input, not as a gap DI fills.
