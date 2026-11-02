# Bost–Connes against thermal Lee–Yang, and as a candidate for `SpecZCohomology` (2026-11-01)

Files here (intake, untracked, nothing built with `lake build`; each compiled alone, no `sorry`/`axiom`/`native_decide`/`#eval`):
`BCPartition.lean`, `BCLeeYang.lean` (needs `LEAN_PATH=$LEAN_PATH:.lake/ruelle/build`), `BCSpec.lean`, `BCGNS.lean`.
Numeric scratch (not Lean, plain Python): `.lake/scratch_specz/bc_numeric.py`, `bc_numeric2.py`.
Sources read: Laca–Neshveyev–Trifković notes, Hartnoll–Yang notes, `22_framework_Lfunctions_critical_line.sage` (header only: it
pins "global adelic character / Bost–Connes lift" as the open gap), `ruelle/{PrimonFerromagnet,PrimonStages,CONNECTIONS}`,
`doors/door3/{Door3Gas,LEDGER}`, sealed `RH.Thesis.Polya`, `paths/{KreinGuptaBleuler,SpecZCohomology}`, sealed `Def_RH_Thesis_WeilForm`.
I did NOT read Tom's own thermal-Lee–Yang notes (not named); the "phase transition" below is the one visible in rh-lean: the
de Bruijn–Newman critical temperature `Λ` and the primon-ferromagnet Lee–Yang circle. If Tom's transition is something else, the
Part 1 rows for it need redoing.

## 1. Dictionary

Three different "temperatures" are in play; the first thing to fix is that they are not the same parameter.

| | Bost–Connes | Tom's thermal Lee–Yang (rh-lean) |
|---|---|---|
| Hilbert space / spectrum | `ℓ²(ℕ^×)`, `H e_n = log n e_n` | primon sites, `ω_p = log p` (`primeFugacity_eq_wFug`) |
| Boltzmann weight / fugacity | `z_p = p^{-β}` | `ẑ_p = p^{1/2 - s}` |
| Partition function | `Z(β) = Tr e^{-βH} = Σ n^{-β} = ζ(β)` | `primonZ = isingZ(ẑ)`; at `J = 0`: `∏(1 + p^{1/2-s})` (spin-1/2 = hard-core gas) |
| Complex `β + it` | `ζ(β+it) = Tr e^{-βH}e^{-itH}`: `t` = time of `σ_t`, `Z` = Loschmidt amplitude | `t = i(s - 1/2)`: the "imaginary field" of Lee–Yang (`wFug`) |
| Where Z is a trace | `β > 1` (`bcZ_summable_iff`) | finite volume: always; zero-free for `Re s > 1/2` (`ruelle_core`) |
| Singularity wall | `β = 1`: `Z → ∞`, `(β-1)Z → 1` (`bcZ_tendsto_atTop`); KMS: unique state for `β ≤ 1`, type I extremal states + Galois SSB for `β > 1` | infinite-volume limit exists iff `Re s > 3/2` (`primon_fugacity_summable_iff`) |
| Zeros | none in `Re β > 1` (Euler product); the nontrivial zeros live in the continued region `0 < Re β < 1` where `Z` is not a trace | finite-volume zeros exactly on `Re s = 1/2` (`primonZ_zero_re`, `primeGas_zero_re`) |
| "Temperature" of the flow | `β` (conjugate to `log n`) | Ising coupling `β_J > 0`: arbitrary, does not move the zeros (`ruelle_core`); and de Bruijn–Newman `t` (`H t z = ∫ e^{t u²} Φ(u) cos(zu) du`), RH ⇔ `Λ = 0` (`rh_of_realRooted_near_zero`) |

**Exact (Lean).**
1. `ẑ_p = p^{-(s-1/2)}` (`primeFugacity_eq_bc`): Tom's normalised fugacity is the BC fugacity at `β' = s - 1/2`. So the Lee–Yang circle
   `Re s = 1/2` is the line `β' = 0`, and the BC wall `β' = 1` is `Re s = 3/2`. They are NOT the same place: the BC transition is
   *outside* the strip `1/2 < Re s ≤ 3/2` where the finite-volume gas is zero-free but the limit does not exist.
2. `∏_{p<N}(1 + p^{1/2-s}) → ζ(s-1/2)/ζ(2s-1)` for `Re s > 3/2` (`fermiGas_tendsto_lee_yang`), nonzero (`fermiGas_limit_ne_zero`).
   Bosonic version (Hartnoll–Yang / BC): `∏(1 - p^{-s})^{-1} → ζ(s)` (`bcEuler`), one-mode factor `bc_local_factor`.
3. Consequence for the sealed door `rh_of_primon_stages`: its `hconv` asks for local-uniform convergence on all of `Re s > 1/2`, but the free
   gas only has a limit on `Re s > 3/2` (fugacity series diverges at `Re s ≤ 3/2`). This is the Bost–Connes wall seen from the Lee–Yang
   side; it is consistent with Door3's `no_scalar_gauge` (no scalar normalisation rescues it), not new strength.

**Only analogy (not formalised, no proof here).**
- BC's `β = 1` symmetry-breaking = Hagedorn/trace-class wall of Julia's primon gas. Lee–Yang's transition (zeros pinching the real
  fugacity axis `z = 1`, i.e. `s = 1/2`) is a different mechanism and sits *beyond* the wall, in the analytically continued region.
  BC says nothing about it: Laca's own summary: "Nothing in BC touches the zeros / the critical line."
- Newman's `Λ`: `Φ(u) = Σ_n (…) exp(-π n² e^{2u})` is a sum over the same index `n` but with quadratic energies `π n² e^{2u}` (theta
  function) rather than `log n`; the two are Mellin-related (`∫ e^{-πn²y} y^{s/2-1} dy = π^{-s/2}Γ(s/2) n^{-s}`). `ξ(1/2+iz)` is the
  Fourier transform of the positive density `Φ`, `e^{tu²}` is a Gaussian tilt, `t ≥ Λ` is the Lee–Yang-class (real-zero) regime. So the
  dBN transition is a Lee–Yang-type transition in the tilt `t`, not in BC's `β`. (Newman 1976 link to Lee–Yang is from the literature, not the repo.)
- Galois symmetry breaking at `β > 1` ↔ ferromagnetic symmetry breaking: same word, no theorem relating them.

## 2. What is proved in Lean (`#print axioms`, scratch compile, printed not left in files)

All six print `[propext, Classical.choice, Quot.sound]`.

`BCPartition.lean`: `bcZ_summable_iff` (trace class iff `β > 1`), `not_summable_of_le_one`, `bcZ_eq_zeta` (`Z(β) = ζ(β)`, `β > 1`),
`bcZ_residue`, `bcZ_tendsto_atTop` (`Z → ∞` as `β ↓ 1`, via Mathlib's `tendsto_sub_mul_tsum_nat_rpow`), `bc_local_factor`, `bcEuler`,
`fermiGas_tendsto` (`∏(1 + p^{-s}) → ζ(s)/ζ(2s)`), `primes_gas_summable_iff`.
`BCLeeYang.lean`: `primeFugacity_eq_bc`, `primonZ_zero_eq_bcFermi`, `primeGas_zero_re` (any ferromagnet on any `Finset` of primes is Lee–Yang
on `Re s = 1/2`), `fermiGas_tendsto_lee_yang`, `fermiGas_limit_ne_zero`, `primon_fugacity_summable_iff`.
`BCSpec.lean`: `primeComb_eq_diag`, `autocorr_posDef`, `sqDist_eq`, `primeComb_eq_dirichlet`, `weilForm_eq_dirichlet`,
`weilForm_nonneg_iff_dominance`, `weilForm_ge_remainder`.
`BCGNS.lean`: `gns_sq_norm` (Mathlib GNS), `exists_sqNorm_iff_nonneg`.
No KMS state exists in Mathlib; none is used. Operator-algebra Mathlib (GNS, `PositiveLinearMap`) is used only in `BCGNS`.

## 3. Spec test

Dictionary for the Weil side. Log coordinate `w`; windows `g`. The BC isometry `μ_n` acts on windows as translation `τ_{log n} g = g(·+log n)`.
BC energy `log n` = Weil *position*; BC time `t` = Weil *frequency* `τ` (where the zeros are). `A_g(log n) = ⟨g, τ_{log n} g⟩`.

**What BC supplies (positive by construction).**
- `primeComb = Σ λ_n A_g(log n)`, `λ_n = Λ(n)/√n ≥ 0`: the trace of the *diagonal* operator `diag(λ) · A_g(H)` on `ℓ²(ℕ)`, `diag(λ)` positive.
- `A_g` is positive definite: the Gram matrix `(A_g(log m − log n))` of BC translation vectors is PSD (`autocorr_posDef`).
- The Dirichlet form of the translation semigroup `D_x(g) = Σ_{n≤x} λ_n ‖g − τ_{log n}g‖² ≥ 0`, and the exact identity
  `primeComb = S_x ‖g‖² − D_x/2`, `S_x = Σ_{n≤x} λ_n ~ 2√x`, hence
  `weilForm = D_x(g) + [2M₀² + arch − 2 S_x ‖g‖²]` (`weilForm_eq_dirichlet`).

**Why it is NOT "the prime comb is a trace of a positive operator".** `A_g(H) = diag(A_g(log n))` is positive only if `A_g(log n) ≥ 0`;
`A_g` is positive-definite, not positive. Numeric (plain Python, bump window `b(w)cos(κw)`, `x = 10`): `A_g(log 2)/A_g(0) = −0.66`,
and `primeComb = −0.0135` at `κ = 4.5` (negative). Not proved in Lean. Also the sign: in `weilForm` the prime comb enters as `−2·primeComb`,
so a BC positivity of the comb is the wrong way round for a squared norm; what is positive is `D_x`, which is `S_x‖g‖² − primeComb`.

**What is missing.**
- The candidate `U g = (√λ_n (g − τ_{log n} g))_n` gives `‖U g‖² = D_x(g)`, not `weilForm`. The gap is
  `R_x(g) = 2M₀² + arch − 2 S_x‖g‖²` (`weilForm_nonneg_iff_dominance`: Weil positivity ⇔ `2S_x‖g‖² ≤ 2M₀² + arch + D_x`).
- `R_x` is not a square: numerics (pure-Python digamma and quadrature; crude, trust to ~1e-3) on four pole-free windows
  (`x = 100, 30`) give `R_x ≈ −D_x` (e.g. `R = −3.229`, `D = 3.230`, `weilForm ≈ 2e-4`). The archimedean term is negative on slowly
  varying windows (`k(0) = ψ(1/4) − log π ≈ −5.4`, `k ≥ 0` only for `τ ≳ 6`), the constant `−2S_x‖g‖²` is negative, and `D_x` cancels
  both to ~4 digits. So BC's positive piece overshoots `weilForm` by three orders of magnitude and the positivity of the sum is a
  delicate arch-versus-primes cancellation: the known gap, exactly.
- The archimedean place is not in BC. BC is the finite-adele (`ℚ^*_+\A_f/Ẑ^*`) system; the continuous `ℝ_+^*`-scaling and the Gamma/digamma
  factor come from Connes' adele class space / the Connes–Marcolli dual system (recalled, not in the repo).

**GNS directly (coordinator's note).** Mathlib has `PositiveLinearMap.GNS` (`GelfandNaimarkSegal.lean`): from `f : A →ₚ[ℂ] ℂ` on a
C*-algebra, `‖[a]‖² = f(a*a)` (`gns_sq_norm`). Positivity of `f` is a field of `PositiveLinearMap`, consumed in `re_inner_nonneg`.
Applied to the Weil functional `Ψ_x(h) = 2M₀(h) + (1/π)∫ĥ k − 2Σλ_n h(log n)` on the convolution *-algebra of even windows
(`Ψ_x(g*g) = weilForm x g`; linear in `h = g*g` since `M₀(g)² = M₀(g*g)`), GNS needs exactly `Ψ_x(a*a) ≥ 0`:
- for the real, algebra-free form: `exists_sqNorm_iff_nonneg` — `(∃ H U, ‖U w‖² = B w w) ↔ ∀ w, 0 ≤ B w w`. That positivity is photon-free
  Weil positivity = RH (sealed `leaf_iff_photonFree`); GNS adds nothing.
- Mathlib's C*-GNS cannot even be applied as is: on the C*-completion `C*(ℝ) = C_0(ℝ̂)` a positive functional is a finite measure, but `Ψ_x`
  has symbol `k(τ) − Re Σλ_n n^{iτ}` growing like `log τ`: unbounded, so it is not in the C*-dual. One needs the unbounded/pre-C* GNS (the
  scratch `.lake/scratch_specz/gns.lean` does this for real bilinear forms).
- Does the BC algebra with a natural state make it automatic? The KMS state `φ_β(a) = Tr(a e^{-βH})/ζ(β)` is positive on the BC algebra
  by construction and its GNS space is `ℓ²(ℕ)`; so GNS positivity is automatic *for that state*. But `φ_β(μ_m* μ_n) = δ_{mn} m^{-β}`-type
  (`μ_n` has no diagonal): the Gram matrix of the vectors `μ_n ξ` is diagonal, whereas Weil needs the Toeplitz Gram `A_g(log m − log n)`
  (that needs the continuous translation `L²(ℝ_w)`, absent from BC). The automatic positivity is the *time-correlation*
  `t ↦ φ(a*σ_t(a))` (positive-definite in `t`, spectral measure on `{log n}`), i.e. a "dual Weil" prime sum `Σλ_n ĝ(log n)²` with `g, ĝ` swapped.
  Weil's explicit formula has `ĝ²` at the zeros and `A_g` (convolution square) at the primes; positivity of the former is the question.
  I do not claim to have shown no other BC state/algebra pair works; I have shown the obvious ones do not.

## 4. Verdict

Bost–Connes gives **bookkeeping, not leverage**: it explains where `ζ(β)` is a trace (`β > 1`), why the primon gas has a wall at `β = 1`
(Hagedorn), the Euler-product/free-gas factorisation (all Lean-checked), and it supplies one positive piece of the Weil form — the Dirichlet form
`D_x` of the translation semigroup — but it reproduces the known gap: Weil positivity is the inequality
`2 S_x‖g‖² ≤ 2M₀² + arch + D_x` (arch minus primes), and the archimedean place is outside the system. GNS makes the positivity visible as the
only input (`exists_sqNorm_iff_nonneg`, `PositiveLinearMap.map_nonneg`). The BC transition (`β = 1`, `Re s = 3/2` in Tom's normalisation) and
the Lee–Yang / Newman transition (`Re s = 1/2`, `Λ = 0`) are different places; BC does not reach the second. The honest next candidate is
the Connes–Marcolli dual system (BC ⊗ `ℝ_+^*` scaling with the archimedean factor), where the Toeplitz Gram exists; that is where the
"natural construction" would have to be tested, and it needs an adele-class-space formalisation Mathlib lacks.
