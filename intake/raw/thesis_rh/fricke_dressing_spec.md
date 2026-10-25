# The Fricke dressing spec — level-167 quaternary theta functional equation (PROPOSED)

Date: 2026-07-02 (late). Status: PROPOSALS for Tom's red pen; nothing applied.
Source: propose-only agent over the vendored package + Mathlib + Rank4Theta +
ThetaShellWitness; full report in the session task output. Per the
self-containment rule, the implementation target is the RH tree (a twin of
Rank4Theta planted in ClassicalRH/Confluence once its transform proof lands in
the YM tree's port).

## THE COST REVISION (the headline)

The C9+C7 gap list priced items (i)/(ii) as if the package were the whole
world. Mathlib itself already has:
- `CongruenceSubgroup.Gamma0 N` with the membership lemma (γ 1 0 ≡ 0 mod N);
- `SlashAction` over **GL(2,ℝ)** generically — so a determinant-N Fricke
  matrix is a well-typed slash target TODAY (`f ∣[k] W_N` typechecks);
- `Matrix.GeneralLinearGroup.mkOfDetNeZero` (the W_N constructor);
- the character stack: `quadraticChar (ZMod 167) : MulChar (ZMod 167) ℤ`,
  `MulChar.ringHomComp` → `DirichletCharacter ℂ 167` (χ₁₆₇ = Legendre symbol,
  two-line definition). "Nebentypus" has zero named hits — built from these
  pieces, not missing.
And the scaled transform needs NO new Poisson: **the dilation identity
Θ_L(c²τ) = Θ_{c·L}(τ) is pure term reindexing** (‖c·x‖² = c²‖x‖², bijection
x ↦ c·x), so Θ_L(−1/(Nτ)) = (N²/covol)·(τ/i)²·Θ_{√N·L*}(τ) follows
ALGEBRAICALLY from the rank-4 S-transform + dilation. The genuinely hard new
content shrinks to exactly two lemmas: the Nebentypus transformation law and
the Fricke-slash bridge.

## Missing from Mathlib (must be proved, all bounded)

- covolume of a scaled lattice (derive from covolume_eq_det_mul_measureReal +
  Measure.addHaar_smul: covol(c·L) = |c|⁴·covol L — a handful of lines);
- dualSubmodule of a scaled lattice: dual(c·L) = c⁻¹·dual(L) (direct unfold);
- everything Fricke-named.

## The proposed statement set (drafted in full by the agent; keys)

- `smulLattice c hc L` := Submodule.map of `LinearEquiv.smulOfNeZero` (the
  package's own A/Aₗ pattern); instances via `ZLattice.comap`.
- `thetaSeries4_dilation : Θ_L(c²τ) = Θ_{c·L}(τ)` — reindexing, easy.
- `thetaSeries4_dilation_nat : Θ_L(Nτ) = Θ_{√N·L}(τ)`.
- `thetaSeries4_transform_fricke_pre : Θ_L(−1/(Nτ)) =
  (N²/covol L)·(τ/i)²·Θ_{√N·L*}(τ)` — composition; blocked on the rank-4
  S-transform port landing.
- `HasLevel L N` := L ≤ L* ∧ N·L* ≤ L ∧ minimality.
- `IsSelfSimilitude L N` := √N·L* = L (submodule EQUALITY — to be checked in
  Sage against the 15 Hom-lattices, covol 167/4, before asserting).
- `thetaSeries4_transform_fricke : Θ_L(−1/(Nτ)) = (N²/covol)·(τ/i)²·Θ_L(τ)`
  under IsSelfSimilitude — a 3-line rw once _pre lands.
- `chi167 : DirichletCharacter ℂ 167` := quadraticChar ∘ ringHomComp.
- `frickeInvolution N : GL(2,ℝ)` := mkOfDetNeZero !![0,−1;N,0].
- `thetaAsFunction_nebentypus` (HARD, 100+ lines: the character-twisted
  Γ₀(167) transformation law) and `thetaAsFunction_fricke_slash` (HARD,
  50–100+: denom(W_N) unfolding against the (τ/i)² factor) — the two real
  proof items.

## Order (agent's, concurred)

Statements-only first (HasLevel, IsSelfSimilitude, chi167, frickeInvolution,
smulLattice def — zero proof debt, commit as sorry targets), then dilation
(easy) → dual-scaling → instance transport → fricke_pre (once the rank-4
S-transform lands) → fricke (trivial) → the two hard lemmas last.

## Prerequisite reality check (Sage, before Lean asserts IsSelfSimilitude)

Verify √167·L* ≅ L on the 15 Hom-lattices (the level-167 self-similitude) —
registered instrument to be designed; the Fricke permutation twist (receipt
70: dual(L_ij) ≅ L_{π(i),j}) says the similitude holds UP TO the class
permutation π — the Lean Prop may need the π-twisted form. Flag for the
registration.
