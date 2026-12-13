# "The Intrinsic Geometry of Electromagnetism Is the Poincaré Homology Sphere" against the record (2026-12-12)

Source: the PDF Tom gave (`~/Downloads/The Intrinsic Geometry of Electromagnetism is the Poincaré Homology Sphere.pdf`,
29 pages, author contact and ORCID on p.29, no arXiv number). Read in full, every page, by me from the page images; nothing
was delegated. The paper has no numbered equations, so the inventory in §4 lists its displayed formulas page by page.

Quick tests (not receipts), in `scratch/`:
- `PoincareEMTest.lean` → `PoincareEMTest.out` (`lake env lean`, pin Lean 4.33.1 / Mathlib 0df444a): namespace
  `RH.PoincareEM`, 6 theorems, no `sorry`; the four headline ones print `[propext, Classical.choice, Quot.sound]`.
- `numbers.sage` → `numbers.out` (Sage, 2 min): the paper's numbers that touch `ζ`.

## 1. Verdict

It does not apply as a proof, and it adds no door and no input to any route. Its RH content is three things the record or
Mathlib already holds, plus one step with no argument:

1. **The boxed "Theorem" (p.22, again p.25) is von Koch's criterion written through `lcm`.** `log lcm(1,…,N) = ψ(N)` is
   Mathlib's `Chebyshev.psi_eq_log_lcmUpto` (our `RH.PoincareEM.log_lcm_eq_psi`), and `ψ(N) − N = O(√N log² N) ⟺ RH` is von
   Koch / Schoenfeld, cited by the paper ([55], [47]) and not proved there. The record names this equivalence
   (`RH.DRHDoors.DeepRHZeta` "is equivalent to RH (von Koch)", `plans_2026-11-21/drh_challenge/NOTES.md:45`;
   `LIVE_PROOF.md:141`). The direction "bound ⇒ RH" was already in the record, inside the sealed one-sided door
   `RH.OneSided.riemannHypothesis_of_oneSided_sharp`; it is now stated in Mathlib's `ψ` and `lcm` and wired
   (`RH.VonKoch.riemannHypothesis_of_lcmBound`, `../von_koch/`).
   The box's second equivalence, `RH ⟺ 2^{Z(Ξ)} ⊆ 𝕋`, is `‖2^z‖ = 1 ↔ Re z = 0` (`RH.PoincareEM.two_cpow_norm_eq_one_iff`):
   a renaming of `Re ρ = ½`. The box states equivalences; it does not claim either side.
2. **The finite-stage statement (p.13, p.21) is the record's fold at ½.** The paper's centred prime-power factor
   `Φ_{p^A}(z) = Σ_{a=0}^{A} p^{(a−A/2)z}` has all its zeros on `iℝ` (`RH.PoincareEM.phi_zero_re`, from `phi_eq` and
   `norm_eq_one_of_geom_sum_eq_zero`), hence so does `Φ_n = ∏_{p^A ∥ n} Φ_{p^A}`. With `z = s − ½`,
   `Φ_n(2z) = n^{½−s} σ_{2s−1}(n) = Σ_{ab=n} (a/b)^{s−½}`, the normalised Hecke eigenvalue of the Eisenstein series at `s`: the
   record's photon / Eisenstein line. Its zeros on `Re s = ½` are the same phenomenon as the record's finite-volume Lee–Yang
   results: `primeGas_zero_re` (`plans_2026-11-01/bostconnes/BCLeeYang.lean:52`), `primonZ_zero_re`
   (`plans_2026-11-01/ruelle/PrimonFerromagnet.lean:85`), and unit 7's squeezed local factors (`LIVE_PROOF.md:324`, `:3134`:
   "the squeezed local factor's zeros sit on Re s = ½ and nowhere to the right of it").
3. **The step from the finite stage to `Ξ` (p.13, last display) has no argument.** The paper writes
   `Ξ(z) = 0 ⟹ 1 = |n^z| = n^{Re z} ⟹ Re z = 0, Re ρ = ½ + Re z = ½`. Nothing in the paper connects a zero of `Ξ` to
   `|n^z| = 1`. Read as a principle ("every coefficient has its zeros on `iℝ`, so the function built from them does"), it is
   false for the paper's own object `Z(w, z) = Σ Φ_n(2z) n^{−w} = ζ(w+z) ζ(w−z)` (p.21):
   - `RH.PoincareEM.transfer_fails`: `ζ(2 + (−4)) ζ(2 − (−4)) = 0` with `Re(−4) ≠ 0` (trivial zero `ζ(−2) = 0`);
   - completed form, `𝔛(w, z) = ξ(w+z) ξ(w−z)` (p.21): at `w = 2`, `z₀ = ρ₁ − 2 = −3/2 + 14.1347…i` gives
     `|𝔛(2, z₀)| = 2.9·10⁻³⁴` at 120-bit precision (`numbers.out`), with `Re z₀ = −3/2`.
   Every coefficient `Φ_n(2z)` is the same at every `w`; the zeros of the summed function move with `w`, so the coefficients'
   zeros do not decide them. At `w = ½` the statement "`Z(𝔛(½, ·)) ⊂ iℝ`" is RH itself, as the paper says on p.21.
   In the record this is the Lee–Yang / Ruelle route (`dag/STATE.md` §4): its doors `rh_of_xiIsLeeYangLimit`,
   `rh_of_leeYang_approximants` turn finite stages with zeros on the line into RH only through a locally uniform limit to `ξ`
   (open input `XiIsLeeYangLimit`), and prime-built stages never converge to `ξ` (`stages_not_tendsto_xi`). The paper supplies
   no limit at all; its stages enter `ζ` as Dirichlet coefficients, not as approximants.

Every ½ in the paper is the critical line, and the paper says so itself: p.13's boxed `Re ρ = ½ + Re z = ½` (the Eisenstein
line above); p.12's fixed point of `x ↦ 1 − x` (the involution `s ↦ 1 − s` of `ξ`; `Re s = ½` is the fixed line of
`s ↦ 1 − s̄`, the record's reflection `κ`, `plans_2026-11-17/ghost_parity/`); p.25's shift `(x∂ₓ − ½)`; and the sphaleron's
`N_CS − r = ½` (p.13, p.16), which the paper identifies with `Re ρ = ½` by definition, not by an argument. A symmetry's fixed
line does not hold the zeros: zeros off it come in pairs `ρ, 1 − ρ̄` just as well.

Where the paper assumes RH: p.16 ("Spectral center") and p.25 define `ρ_k^± = ½ ± iγ_k` with `γ_k > 0` from `ξ(ρ) = 0`, so
`det R_k = ¼ + γ_k²` and `tr Ψ_k(x) = x^{ρ⁺} + x^{ρ⁻} = 2√x cos(γ_k log x)`, `det Ψ_k = x`. This is the record's zero mode
`√y · e^{iγ log y}` with eigenvalue `¼ + γ²` (`zeta_mode_of_grh`, `plans_2026-11-22/hecke_touch/SpinReal.lean:194`), which the
record gets *from* GRH; the paper writes it with `γ_k` real, i.e. with RH as input. It is also the record's exponent pair
`a^x + b^x`, `ab = ℓ`, with the roles of base and exponent swapped (here the base `x` varies and the exponent is the zero).

## 2. What could be built from it

A **von Koch door in the `lcm` form**, `LcmBound → RiemannHypothesis`. This reading first said it was the one piece not in
the record. That was wrong about the substance: the analytic half is the sealed sharp one-sided door
`RH.OneSided.riemannHypothesis_of_oneSided_sharp` (Landau), whose input von Koch's bound implies. The door is now built as a
corollary of it, in `../von_koch/` (`RH.VonKoch`, standard axioms): `riemannHypothesis_of_lcmBound`,
`riemannHypothesis_of_psiBound`, and the one-sided forms in Mathlib's `ψ`. Its input adds no new attack point.
The converse (RH ⇒ the bound) is `RH.ExplicitPull.psi_grh_bound` at `q = 1` up to four small steps. It is not built, because
the outside tree is absent from this checkout (`../von_koch/NOTES.md`).

Nothing else in the paper reaches a door, a hypothesis or an open statement.

## 3. Numbers checked (`scratch/numbers.out`, quick test)

| paper | claim | measured |
|---|---|---|
| p.21 | real zero of `ζ_SS(w) = ζ(w) + Σ_{d≥1}(2^d−1)^{−w}`, `w* = 0.643657420146112…` | `0.64365742014608…` (agrees to 12 digits; `find_root` in double precision) |
| p.16 | `γ₁/γ₂ = 0.672376…`, `γ₂/γ₃ = 0.840516…`, `(γ₃−γ₁)/(γ₃−γ₂) = 2.726655…` | `0.6723764…`, `0.8405165…`, `2.7266555…` |
| p.16 | `π⁴/(30 ζ(3)) = 2.701178…` | `2.7011780…` |
| p.6 | `lim_{q→1⁻} (1−q)² (1+q³⁰)/((1−q¹²)(1−q²⁰)) = 1/120` | `1/120` |
| p.5 | `2π²/120 = ζ(2)/10` | true |
| p.21 | `𝔛(2, ρ₁ − 2) = 0` (my test, not the paper's) | `|𝔛| = 2.9·10⁻³⁴`, `Re = −3/2` |
| p.24 | survivors of the `D_B` test on `[0, 10⁶]`: 500001, 16667, 397, 3, 2, 1 | the same |
| p.24 | 25 record minima of `E_n/E_*` on `1 ≤ n ≤ 10⁶`, the last `E_907200 = 19/128` | 25, last `907200`, `0.1484375 = 19/128` |

By hand: p.6 Q5's residues follow from the heat coefficients `Vol/(4πt)^{3/2}(1 + t·Scal/6 + …)`:
`Res_{3/2} = Vol/(4π²) = a³/240`, `Res_{1/2} = Vol·Scal/(48π²) = a/480` with `Vol = π²a³/60`, `Scal = 6/a²`. p.4's
`∫ c dt/a(t) = 2π` (substitute `τ = At/2c`). p.7 Q10's `6400/π²`. p.21's dyadic expansion of `M₂`, its residues
`(−1)^j/log 2` at `w = −j`, and `ℰ(0) = −𝔮₂`, `ℰ(1) = 𝔮₂`. p.16's Hadamard form `ξ(s) = ½ ∏(1 + s(s−1)/(ρ(1−ρ)))` (pairing
`ρ` with `1 − ρ`). All correct. The p.16 value `2.726655` as a CMB temperature is the paper's interpretation; the arithmetic
is what was checked.

## 4. Inventory: every displayed formula, against the record

`Lean` = proved in `scratch/PoincareEMTest.lean`; `Mathlib` = a Mathlib lemma at the pin; `record` = named in the record;
`physics` = a physical model or interpretation, outside the record's mathematics; `none` = no counterpart.

| page | displayed formula / box | status |
|---|---|---|
| 1 | `M_γ(n) = {λ ∈ ℂ² : λ†λ = 2E_n}/I*`, `E_n = 120 m_e c²/(απ²) · n/(n−1)` | physics |
| 1 | `r_n`, `E_*`, `R = 2ħc/E_*`, `g_n = R²/(2E_n) g_shell`, `ds² = −c²dt² + g_n` | physics |
| 1 | `M_γ ≅ S³/I* ≅ Σ(2,3,5)`, `π₁ ≅ I*`, `H_k ≅ H_k(S³)` | classical; the record has `I*` as the 120 unit icosians (`plans_2026-10-31/golden_icosian/IcosianGroup.lean`), not the quotient manifold |
| 1 | `V = 2π²R³/120`, `Scal = 6/R²`, `E_* = (m_e c²/α)(2R³/V)` | volume checked (p.5 row); rest physics |
| 1 | `E_n`, `cB_n` on the frame `X_a = λe_a/R`; `τ = ωt`, `ω = 2c/R`, `A_n² = E_n/(ε₀V)`; the four Maxwell equations; `E·B = 0`, `|E| = c|B|`, `u_n = E_n/V`, `∫u = E_n`, `S = −cuX₃`, `|S|/u = c` | physics (left-invariant frame on `S³`, `curl X_a = −(2/R)X_a`) |
| 1 | Corollary: `S = −cuX₃`, `0 < ∮ dℓ ≤ πR` on Seifert fibres | physics |
| 2 | `E(x) = (120 m_e c²/απ²)(1 + 1/x)` and the 60-row PDG table | physics; rows not checked |
| 3 | `a(t) = κr(t)`, `ℰ(t) = βa²`, `Vol = π²a³/60`, `u = 60β/(π²a)`, `p = −(2/3)u`, `ȧ² = Aa − c²`, `a(t) = c²/A + At²/4`, `ℓ̈/ℓ = A/(2a)`, `a/a_min = 1 + τ²` | physics |
| 3 | `Q_total = ∫ρ = ε₀ ∫∇·E = 0` | divergence theorem on a closed manifold; physics |
| 4 | `L_γ = λ_γ = πR`, `T_γ = πR/c = 2π/ω = 2πħ/E_*` | physics |
| 4 | `∫_{−∞}^{∞} c dt/a(t) = 2π`; `e^{iη(t)} = (2c + iAt)/(2c − iAt)`, `η = 2 arctan(At/2c)` | checked by hand; none |
| 4 | the Λ box (`u = 0` / `u = E_n/V`, `Q_total = 0`, `Scal = 6/R²`) | physics |
| 5 | `Vol(M) = π²a³/60 = ζ(2)a³/10 = (a³/10) ∏_p (1 − p⁻²)⁻¹` | checked; `ζ(2)` and its Euler product are Mathlib (`riemannZeta_two`, `riemannZeta_eulerProduct_tprod`); not on a route |
| 5 | `Σ(2,3,5) ≅ {x²+y³+z⁵ = 0} ∩ S⁵_ε`; `μ(f) = (2−1)(3−1)(5−1) = 8`, `Q_f ≅ −E₈` | classical (Milnor, Brieskorn); the record's `E₈` (`hopf_e8`, `h4_fold`, `golden_icosian`) is the root lattice, not this Milnor fibre |
| 5 | `π₁(Σ(2,3,5)) ≅ SL(2, F₅)`, `|π₁| = 120`, `H₁ = 0` | classical |
| 5 | `Ω = ∏_p p^∞`; `D_5 = 60 = exp(I*)`; `D_B → 0` in `Ẑ` | classical (exponent of `I*` is 60) |
| 6 | Molien series `(1+q³⁰)/((1−q¹²)(1−q²⁰))`, `Vol = 2π²a³ lim (1−q)²H(q)` | checked (`1/120`) |
| 6 | `Res_{3/2} Z_M = a³/240`, `Res_{1/2} Z_M = a/480`, `a² = Res_{3/2}/(2 Res_{1/2})` | checked by hand; none |
| 6–7 | Q6–Q13: `a(t) = a_min + c²t²/(4a_min)`, `V_min`, `β = πc⁴/(160 G a_min)`, `ℰ_min`, `M`, `r_s = (π/80) a_min`, `V_min/(4πr_s³/3) = 6400/π²`, `M` from residues, `B = πr_s²/(ℓ_P² ln 2)`, `V_min ∝ B^{3/2}` | physics; `6400/π²` checked |
| 8 | `U = {P : F ⊢ P}`, `D`, `v(P)`, `v(¬P) = 1 − v(P)` | elementary logic; none |
| 8 | `s(P) = 2v(P) − 1`, `s(¬P) = −s(P)`, `𝒩([P], v) = ([¬P], 1 − v)`, `𝒩² = id` | elementary logic; none |
| 9 | the fair ordering `(R_k, ε_k)`; `P_{2k} = R_k`, `P_{2k+1} = ¬R_k`; `b_n = n mod 2`, `t_n = ε_{⌊n/2⌋} ⊕ b_n`; the example table; `t_{2k+1} = t_{2k+2} ⟺ ε_{k+1} = 1 − ε_k` | elementary; none |
| 9 | `Φ_n(t) = (E_n, cB_n)`, `T_γ = 2π/ω`, `D_θ` rotations, `Φ_n(t + T_γ/4) = D_{π/2}Φ_n` | physics |
| 9 | `Σ s(P_n) = 0`, `Σ t_n = K`, `(1/2K) Σ t_n = ½`; `|Σ_{n<N} t_n − N/2| ≤ ½`, `lim (1/N) Σ t_n = ½` | elementary; the ½ is the barycentre of a pair, see §1 |
| 10 | `D_{π/2}(E, cB) = (−cB, E)`, `D²_{π/2} = −id`, `Φ_n(t + T_γ/2) = −Φ_n`; `u(D_θΦ) = E_n/V`, `S(D_θΦ) = −cuX₃`, `∂_t u = ∂_t S = 0` | physics |
| 10 | binary words (no `000`, `111`, `2^{K−1}` sequences); `e_n = (n, P_n, t_n)`, `h_{n+1} = h_n ⌢ (e_n)`, `|h_n| = |H_n| = n`; `n = 2k + b_n`; `Φ(t + T_γ) = Φ(t)`, `H_j ⊊ H_k` | elementary; none |
| 11 | `E₀ : H₀ = ∅`, `e₀`, `e₁`; `S_{n+1} = 𝒯(S_n)`; `F ⊢ O_n ⟹ O_n ∈ U`; `F ⊆ U`, `U = {P : U ⊢ P}`, `e_{2k}`, `e_{2k+1}`, `U = {P : ∃n (n,P,1) ∈ H_∞}`, `∅ ⊊ U ⊊ L`; `U_F = U_G`, `U_{{P,Q}} = U_{{P∧Q}}`, `U_σ = U_{σ'}` | elementary logic; none |
| 12 | `x ↦ 1 − x`, fixed point `½`; `(v(P) + v(¬P))/2 = ½`; `H_∞ ↦ U`; `π₁(Σ(2,3,5)) → H₁ = 0`; Extension `q ∈ U ⟹ U' = U` … | elementary; the ½ is the functional-equation involution's fixed line, see §1 |
| 12 | sphaleron path `0_r → 1_r → 0_{r+1}`, `β(ε_r) = 2r + ε = 2N_CS`; `M^×_{r+1} = M^×_r p_{r+1}^{ℕ₀}`, primes as irreducible steps | unique factorisation restated; physics labels; none |
| 13 | divisibility profile of `0`; `ℕ_{>0} ≅ ⊕_p ℕ₀` (Fock states); `ζ(s) = Σ_{d∣0, d<∞} d^{−s} = ∏(1 − p^{−s})⁻¹` | the usual `ζ` with "`d ∣ 0`" as index set; Mathlib |
| 13 | `ξ(s) = ½s(s−1)π^{−s/2}Γ(s/2)ζ(s)`, `Ξ(z) = ξ(½ + z)`, `Ξ(−z) = Ξ(z)` | Mathlib (`completedRiemannZeta` is `π^{−s/2}Γ(s/2)ζ(s)`; `ξ = s(s−1)Λ/2`) |
| 13 | `Φ_{p^A}(z) = Σ p^{(a−A/2)z} = p^{−Az/2}(1 + w + … + w^A)`, `w = p^z`, `Φ_{p^A}(−z) = Φ_{p^A}(z)` | Lean `phi_eq` |
| 13 | `Φ_{p^A}(z) = 0 ⟹ w^{A+1} = 1 ⟹ p^z ∈ 𝕋`; `Z(Φ_{p^A}) = {2πik/((A+1) log p) : (A+1) ∤ k}` | Lean `phi_zero_re` (the zero set lies on `iℝ`; the exact list not formalised) |
| 13 | `n^z ∈ 𝕋 ⟺ χ_z` unitary; `Φ_n(z) = n^{−z/2} Σ_{d∣n} d^z = ∏ Φ_{p^A}(z)`, `Z(Φ_n) ⊂ iℝ` | follows from `phi_zero_re` (multiplicativity not formalised); record's fold at ½, §1 item 2 |
| 13 | `Ẑ`, `Ẑ^∨ ≅ ℚ/ℤ ≅ μ_∞ ⊂ 𝕋`, odometer maps `St`, `Ph`, `W`, `F`, `Q`, `P` | classical; none |
| 13 | **`Ξ(z) = 0 ⟹ 1 = |n^z| = n^{Re z} ⟹ Re z = 0`, `Re ρ = ½`, `N_CS − r = ½`** | **no argument in the paper; refuted as a principle by Lean `transfer_fails` and `numbers.out` (§1 item 3)** |
| 14 | identity/accessibility, lawful paths, actualization, the "circuitry" and "β genesis" boxes (modal logic) | elementary logic; none |
| 14 | Setspace: `x₀ = (0,1)`, `𝒳 = {(n,d) : 2^{d−1} − 1 ≤ n ≤ 2^d − 1}`, the successor `ℭ(n,d)`, `SS = Orb_ℭ(x₀)`, `H_d = 2^d − 1` | elementary combinatorics; none |
| 15 | `Number`, `Phase`, `Depth`; `μ = n_μ + d_μ − 1`; `ΔPhase = 1`, `ΔNumber + Δd = 1`; `n_μ = K_μ`, `d_μ = E_μ + 1`; saturation `Σ_μ = 1_{d_μ} ⟺ n_μ = 2^{d_μ} − 1`; `|Number⁻¹(n)| = 1 + 1_{2^d−1}(n)`, `SS/∼ ≅ ℕ₀`; the A, S, M, T rules | elementary combinatorics; none |
| 16 | Bose integral `Γ(s)ζ(s)(k_BT/ħ)^s`; `⟨E⟩/k_BT = π⁴/(30ζ(3))`; `h = γ₁/γ₂`, `S = γ₂/γ₃`, `T_CMB/K := (γ₃−γ₁)/(γ₃−γ₂)` | checked (§3); numerology; none |
| 16 | "Computed field sample": readout, EW successor, evolution, conservation; `ρ_k^± = ½ ± iγ_k`, `R_k = diag(ρ⁺, ρ⁻)`, `det R_k = ¼ + γ_k²`; `tr R_k = 1`; `Ψ_k(x) = x^{R_k}`, `tr Ψ_k = 2√x cos(γ_k log x)`, `det Ψ_k = x` | assumes RH in its notation; record `zeta_mode_of_grh` (from GRH), §1 |
| 16 | `ξ(s) = ½ ∏_k (1 + s(s−1)/det R_k)^{m_k}`; `𝒬`-typing; `ζ(s) = Σ Z^{−s}` split into `𝒱` and `𝒮` sectors; the atomic table | Hadamard product, correct; the rest notation and numerology; none |
| 17 | `d_n`, `𝔐 = {2^d − 1}`, `m_n`, `ℱ_n`, `μ_x`, `μ̃_x`; portrait `η = u + iv ∈ [−1,1]² ∖ {0}`, `s(η) = ½ + η`; `n = ∏ p_k^{a_k}`, `ϱ_x`, `ϱ°_{n,k}` | a chart; `u = 0 ⟺ Re s = ½` is the chart's definition; none |
| 17–18 | the Number field `F_n(η) = Σ g_{n,x}`, channels `g^par`, `g^harm`, `g^rad`, `g^ph`; `𝒜_n`, `ν_n`, `P_{n,α}`, `E_n = ‖P_n‖₂`, `|F_n| ≤ √ν_n E_n`; Gram `G_n`, `Ψ_{n,j}`, `E_n² = Σ Ψ²`; `φ_n = F_n/‖F_n‖_∞`; bounds `|g| < 5`, `|F_n| < 5m_n ≤ 10` | a hand-built function on the square; none |
| 18–19 | gradient/circulation portraits `X_{n,κ} = (I + κJ)∇F_n`; `V(φ) = ¼(φ² − 1)²`, `𝒟^±`, `𝒲_n`; `ℋ_n = ½|∇φ|² + V(φ)`, `ℒ_n = log(1 + ℋ_n)`; `𝔙_n`; the flow identities | elementary calculus on that function; none |
| 19–20 | CMB-anchored projection: `T_CMB`, `τ_γ = π⁴/(30ζ(3))`, `T_380`, `T_n = T_CMB + q_n(T_380 − T_CMB)`, `λ_n`, Planck `B_{λ,n}` | physics; none |
| 20 | `ℋ_• = ℓ²(SS_{>0})`, `H_•|n,a⟩ = log n |n,a⟩`, `e^{−wH_•}|x⟩ = n^{−w}|x⟩` | the Bost–Connes / primon Hamiltonian with multiplicity `m_n`; record `plans_2026-11-01/bostconnes/` (`H e_n = log n e_n`, `bcZ_summable_iff`) |
| 20 | `Φ_n(z)`, `O_x(η, z)`; master trace `𝔷(w, z; η) = Tr(O e^{−wH_•}) = (ζ_F, ζ_SS, 𝒵)` for `Re w > 1 + |Re z|` | definitions; none |
| 20 | `ζ_SS(w) = Σ m_n n^{−w} = ζ(w) + M₂(w) = 2^{−w}ζ(w) + ((1 − 2^{−w})ζ(w) + M₂(w))`, `M₂(w) = Σ_{d≥1}(2^d − 1)^{−w}` | correct (Mersenne numbers distinct); none |
| 21 | `M₂(w) = Σ_j (w)_j/j! · 1/(2^{w+j} − 1)`; poles `Λ₂ = −ℕ₀ + (2πi/log 2)ℤ`, residues; `Poles(ζ_SS) = {1} ⊔ Λ₂`, `Res_{w=1} = 1`, `Res_{w=−j} = (−1)^j/log 2` | checked by hand; none |
| 21 | `M_SS(x) = ⌊x⌋ + ⌊log₂(x+1)⌋`; `C₂(w) = ∏_{j≥0}(1 − 2^{−(w+j)})`, `Z(C₂) = Λ₂`, `𝔮₂`; `ℰ(w) = (w−1)C₂(w)ζ_SS(w)` entire, `ℰ(0) = −𝔮₂`, `ℰ(1) = 𝔮₂` | checked by hand; none |
| 21 | `w* = 0.643657420146112…`, `ζ_SS(w*) = 0`, `𝒱(w*) = −𝒮(w*) ≠ 0` | checked (§3); none |
| 21 | `Φ_{p^A}(z) = sinh((A+1)z log p/2)/sinh(z log p/2)`; `Φ_{p^A}(2z) = tr_{Sym^A(ℂ²)} p^{2zJ₃}` | correct (geometric sum; `SU(2)` character); the record's exponent version `a^x + b^x` is the `A = 1` case at a prime |
| 21 | `Φ_n(2z) = n^{−z}σ_{2z}(n)`; **`𝒵(w, z) = ζ(w+z)ζ(w−z)`** for `Re w > 1 + |Re z|`; `𝒵(w, it) = |ζ(w+it)|²` | classical (Ramanujan, `Σ σ_a(n) n^{−s} = ζ(s)ζ(s−a)`); Mathlib's `ArithmeticFunction.sigma` is `ℕ`-indexed, so the complex-index form is not in Mathlib; used in `transfer_fails` |
| 21 | **`𝔛(w, z) = ξ(w+z)ξ(w−z)`**, `𝔛(w, −z) = 𝔛(w, z) = 𝔛(1 − w, z)`, `𝔛(½, z) = Ξ(z)²`, `RH ⟺ Z(𝔛(½, ·)) ⊂ iℝ` | correct; RH restated; the `w = 2` slice refutes the p.13 transfer (`numbers.out`) |
| 22 | **Theorem: `log D_N − N = O(N^{1/2}(log N)²) ⟺ RH ⟺ 2^{Z(Ξ)} ⊆ 𝕋`** | Lean `log_lcm_eq_psi` (Mathlib `Chebyshev.psi_eq_log_lcmUpto`) + von Koch (cited, not proved; record `DeepRHZeta` note) + Lean `two_cpow_norm_eq_one_iff` |
| 22 | arithmetic branch: `D_N = lcm(1..N) ↔ (⌊log_p N⌋)_p`, `log D_N = Σ_p ⌊log_p N⌋ log p = ψ(N)` | Mathlib (`psi_eq_sum_mul_log_prime`, `psi_eq_log_lcmUpto`) |
| 22 | analytic branch: `{ℤ/nℤ} → Ẑ → Ẑ^∨ ≅ μ_∞ → 𝕋`; `2^z ∈ 𝕋 ⟺ Re z = 0` | Lean `two_cpow_norm_eq_one_iff`; the profinite chain is decoration |
| 23 | `v_p(n)`, `Ω = ∏ p^{v_p(0)}`; `P_{p,k} = Σ_{p^k ∣ n} Π_n = (1/p^k) Σ_r U(2πr/p^k)`; `H = Σ w_{p,k}(I − P_{p,k})`, `E_n = Σ_{p^k ∤ n} w_{p,k}`; `⋀ P_{p,k} = Q = |0⟩⟨0|`, `ker H = ℂ|0⟩`; `s-lim P_{p,k} = Q`, `inf σ(H|_{ker Q}) = 0`, `s-lim e^{−βH} = Q`; the proof | correct (finite Fourier sums, no gap argument given); none |
| 23 | `L = −ħ Im⟨ψ, ψ̇⟩ − ⟨ψ, Hψ⟩`, `iħψ̇ = Hψ`; `a† = S√(N+1)`, `Q = I − SS† = [S†, S]`, `Tr Q = −ind S = 1` | classical; none |
| 24 | `Q_B = ⋀_{p^k ≤ B} P_{p,k} = Σ_{D_B ∣ n} Π_n`; `Q_B R_M = Q ⟺ D_B > M`; `‖Q_B − Q‖ = 1`; `Pr`, `ρ_B`, `F_B`, `r_B ≤ μ/D_B`, `F_B ≥ q/(q + μ/D_B)` | elementary; none |
| 24 | `Π_m = s-lim ∏_{p≤B}(P_{p,v_p(m)} − P_{p,v_p(m)+1}) = (1/2π)∫e^{−imθ}U(θ)dθ` | unique factorisation; none |
| 24 | survivors table; `E_n/E_* = Σ_j 2^{−j−v_{p_j}(n)}`, `E₀ = 0`, `E₁ = E_*`, `E₄ = E₆ = (5/8)E_*`; `min_{n≤10⁶} E_n = E_907200 = (19/128)E_*`, `907200 = 2⁶3⁴5²7` | checked (§3); none |
| 25 | `log(D_B/D_{B−1}) = Λ(B)`, `log D_B = ψ(B)`, `RH ⟺ log D_B − B = O(√B log² B)`; `P_{p,k} = V_{p^k}V†_{p^k}` | von Koch again (as p.22); the Bost–Connes isometries; record bostconnes folder |
| 25 | `U_θSU_θ† = e^{iθ}S`, `Q = (1/2π)∫U_θ dθ`, `ι(e^{iθ})[λ] = [λe^{(θ/2)e₃}]` | physics / Hopf action; none |
| 25 | `ψ_r^σ(x) = x^{ρ_r^σ}`, `ρ_r^σ = ½ + iσγ_r`; `𝒫̂_{U,N} = NU + (x∂ₓ − ½)/N`, `PGF_U(N, r, σ) = NU + iσγ_r/N`; `Δ_{a→b}`, `δt`, `κ_{a→b}`; `(E_a, cB_a)`; `𝒢̂_{a→b}(f, ℱ)`; groupoid laws | the eigenfunctions `x^ρ` of the Euler operator; `γ_r` real is RH assumed; record `zeta_mode_of_grh`; the transport operator is a translation, none |
| 26 | `ℱ_n = E_n + icB_n = √(10E_* n/(ε₀R³ζ(2)(n−1))) e^{2ict/R}(X₁ − iX₂)`; `V = π²R³/60 = ζ(2)R³/10` | physics; volume checked |
| 26 | `T_γ = πR/c = 2π/ω`; `(T₂, T₃, T₅) = T_γ(½, ⅓, ⅕)`; `L_m = πR/m`, `Δθ_m = 2π/m`, `T_m = πR/(mc)` | physics on the Seifert fibration (exceptional fibres of orders 2, 3, 5: classical) |
| 27 | Metaphysics: `P := "the UV can physically exist"`, `v(P) = 0`, `R_{UV} = (0,1)`; `¬◇_P A ⟹ □_P B`; `ℛ_{n+1} ⊋ ℛ_n`, `Φ_B = 1`, `N_B = n`; `Π_B^hom = −p = (2/3)u`; `ä/a = (2πG/c²)Π_B^hom > 0` | physics and logic; none |
| 28–29 | references [1]–[58] | not fetched |

## 5. Not read or not checked

- The references were not fetched; von Koch [55] and Schoenfeld [47] are taken as the classical statements they are cited for.
- The p.2 table (60 rows against PDG 2026) and the p.16 atomic table were read for their formulas, not checked row by row.
- The physics on pp.1, 3–4, 6–7, 9–10, 19–20, 25–27 (Maxwell fields on `S³/I*`, the cosmology, the CMB projection) was read
  but not checked: it carries no statement about `ζ` beyond the volume `ζ(2)R³/10`.
- `Φ_n = ∏ Φ_{p^A}` (multiplicativity) and the complex-index `Σ σ_{2z}(n) n^{−w} = ζ(w+z)ζ(w−z)` were not formalised;
  `transfer_fails` uses only the product `ζ(w+z)ζ(w−z)`.
