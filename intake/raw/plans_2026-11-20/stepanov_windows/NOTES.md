# stepanov_windows — the alpo.ge tree's size bound, lifted and wired to our `Gz` door (2026-11-20)

Tom: "like you are supposed to understand what they did and wire it in my path", "no sealing / just commit and continue to
drive". `StepanovWindows.lean` (`RH.StepanovWindows`, imports the sealed `Vendor.Whole.Nov20.GzDoor`; standard axioms;
compiled with `lake env lean`; not sealed).

* Lifted as written (namespace only) from their `Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean`
  (`SZ.rp`, `nT_bound`, `T1`–`T4`, lines 17–115; `proposition_size_bound`, lines 507–592) and
  `Formalism/SizeWindowBrackets/GrowthBoundGivesRiemannHypothesis.lean` (`SizeWindows`). Mathlib-only real algebra, read end
  to end.
* `size_bound` (their `GrowthSizeBound`): the size windows plus
  `nT · m · b · (nT2/n)/2 · (Gx − 4x^{1/2+ε}) ≤ Err + 2 nT m b/x` give `Gx ≤ x^{1/2+(C+3)ε}`.
* **`riemannHypothesis_of_stepanov_windows`**: such data at every large `x`, for every small `ε`, give `RiemannHypothesis`,
  through `RH.GzDoor.riemannHypothesis_of_Gz_bound` with `σ = 1`. This is their `GrowthBoundGivesRiemannHypothesis` on our
  side.

## What feeds it in their tree (read, `GrowthBoundGivesRiemannHypothesis.lean`, 183 lines)
`GrowthInequalityForm`: under `AskMainBalance` and `HostFacts D`, and `GrowthInequalityHypotheses`, the inequality above
holds with `nT = |TT|`, `nT2 = |T2|`, `n = |H|` (a finite abelian group `H`). Its parts:
* `topExcess` = mean over `u0 ∈ H` of `Σ_{t∈TT} Σ_{j<m} (ASK(a_t, t, w_{u0,j}) − Re MAIN(a_t, w_{u0,j}))`, bounded by `Err`;
* `ThickPartTranslateMean`: the character average over the thick part is `(δ₂ b/2) · Gsig(A/b)`, with
  `Gsig = GPsi(1) + GPsi(ψ) − GPsi(χ) − GPsi(χψ)` (four characters of `E0 × H`);
* `ValuesAtX`: `‖GPsi(ψ, x)‖ ≤ x^{1/2+ε}` at the three nontrivial ones — a square-root bound at those characters, an input.
So `Gz` is the trivial-character term of a four-term sign combination whose total is the `ASK − MAIN` excess.

Like every door here, the hypothesis is RH-strength (a `Gz` power bound gives data satisfying it).

## What the pieces are (read, `FirstPrimeNeSecondPrime.lean`, 142 lines)
* `ArithData H`: two primes `q1, d` and, for each prime, an inertia subgroup and a Frobenius element of `E0 × H`
  (`E0 = (ℤ/2)²`): the Frobenius data of an abelian extension, given as data. `HostFacts`: unramified outside `2, q1, d`;
  split at `2, q1`; inertia at `d` is `{0, sgc0}`. Nothing ties the Frobenius at unramified primes to a number field.
* `GPsi(ψ, y) = Σ_{n≤y} Λ(n) ψ(Frob n)(y/n − 1) + y · ell ψ` (with `GPsi(1) = Gz`): the Guinand–Weil sum of the character
  `ψ ∘ Frob`, `ell ψ` playing the constant `L′/L(1)`.
* `ASK` = `Σ_{p inert} 2 log p · Σ_i max(a/p^i − w, 0)` (plus the `d` term): a sum of nonnegative terms over the inert primes.
  `MAIN` = `a (log a − 1 − γ + ell χ − mean log w)`. `AskMainBalance`: `ASK − MAIN = De`, De the character expansion
  `(1/|Φ|) Σ_{g∉Φ} Σ_ψ ψ̄(g) w GPsi(ψ, a/w)`: finite Fourier analysis on `E0 × H` (orthogonality, `ColourSum`, `PartnerBij`).
* So the growth inequality is: the inert primes' weighted count stays under its main term up to `Err`, and the character
  expansion turns that into the excess of `Gz` against the three twisted sums (each bounded by `ValuesAtX`).

## Where this branch stands in their tree (grep, read)
`GrowthInequalityDataExists` appears only in its defining file: nothing proves it. The chain above it, `SChain.lean`:
`chain_at_alt : ChainAt` (proved, `PChain.lean`: `ChainInputs` at `x` give `Gz x ≤ x^{1/2+(eD+eL+6)ε}`) and
`chain_weighted_mean_to_unit_weight : ChainGivesRiemannHypothesis` (proved: `ChainInputs` at every large `x` give RH); the
input `ChainInputs` (`ChainCore`: data with `HostFacts`, `ErrWindows`, sizes) is a hypothesis there. Their main path
(`Main.riemannHypothesis ← EveryCharacter`) closes through another engine,
`Formalism.HC.Level.ChebyshevGrowthImpliesZeroFree` (`…/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean`,
proved by `zero_free_of_Chebyshev_growth` in `Landau.lean`): for a level `Λ` (a set of primitive Dirichlet characters with
weights `wt`), `Gm y = Gz y + Σ_{ψ ∈ Λ, ψ ≠ 1} wt ψ · Re Gχ(ψ, y) ≤ y^θ` eventually gives every `L(ψ)` of the level zero-free
above `θ`. That is our `GzDoor` for a positive family; it is not lifted yet.
