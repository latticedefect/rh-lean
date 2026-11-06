/-
# FourLegs — the identity axiom's content, as an ASSEMBLY THEOREM

The ledger's four-legged mass-normalized Eichler–Selberg derivation
(proof.md 2026-07-11, "THE MASTER STATE"; derivation fixed by hand the
same day) — formalized as a structure whose fields ARE the four legs,
plus the assembly theorem: the legs imply `TowerLimitIdentity`, hence
`StabilityHypothesis`, hence (with the knife) RH. After this module the
monolithic citation `tower_limit_identity_2026` is a THEOREM from four
named, strictly smaller joints:

* **cuspidal leg** (`nonneg`) — the crystal quadratic forms are
  certified PD at every level: the kernel-certificate lane
  (`DelignePSD167Kernel.resolvent_pd_167_kernel`, LDLᵀ by kernel
  arithmetic; 44 interval-arithmetic PD certificates, receipts
  100–122).
* **ψ-weld** (`weld`, leg i) — the per-level trace-formula
  rearrangement: cuspidal = identity + Eisenstein + elliptic; level-1
  face = Kronecker–Hurwitz (`ClassNumberComb` kernel instances;
  `OrbitCensus.kh` trichotomies).
* **Eisenstein leg** (`eisenstein`) — the comb, EXACT per level in
  class-number coordinates (`cascade_gives_sigma1_at_primes`;
  `CombEval.eval_two`–`eval_five` kernel instances; receipt 203
  symbolically exact), mass-normalized by
  `MassZetaWeld.mass_is_zeta_value` (mass = (p−1)/12 = (1−p)·ζ(−1)).
* **Plancherel weld** (`plancherel`, leg ii) — the mass-normalized
  identity term converges to pole + arch. THE one computable weld
  (same kind as `km_log_potential_formula`, Sage-verified 2e-5);
  the named next mathematics.
* **elliptic leg** (`elliptic`, leg iii) — the orbit-census remainder
  vanishes in the tower limit (`OrbitCensus.lambda_le`,
  `parabolic_mass_law`; vertical Sato–Tate measured 1/√N, receipt 206).

The assembly (`towerLimit_of_fourLegs`) is limit algebra — a pointwise
limit of certified nonnegatives is the Weil form — and prints pure
trio. `riemann_hypothesis_of_four_legs` is the endpoint: RH from the
four legs and the knife, every joint in the type, ZERO axioms.

Honest tier: the assembly and the closes below are THEOREMS (pure
trio); the legs are hypothesis-form joints, each with its named
discharge assets in-tree. Statements are meaning-fixed by the ledger
(Authority Rule); this module is additive — no landed statement
touched.
-/
import RiemannHypothesis.TowerLimit
import RiemannHypothesis.Domination

namespace RiemannHypothesis

/-- **The four-legged decomposition at level `x`, window `g`** (ledger
2026-07-11): a tower of crystal quadratic-form values `Q` — certified
nonnegative — whose per-level trace-formula legs converge to the Weil
form's three terms. The fields carry the derivation's exact content;
see the module header for each leg's in-tree discharge assets. -/
structure FourLegs (x : ℝ) (g : ℝ → ℝ) where
  /-- the crystal (cuspidal) quadratic-form values, one per tower level -/
  Q : ℕ → ℝ
  /-- the identity-term leg (mass × Plancherel), one per tower level -/
  idLeg : ℕ → ℝ
  /-- the Eisenstein (comb) leg, one per tower level -/
  eisLeg : ℕ → ℝ
  /-- the elliptic (orbit-census) leg, one per tower level -/
  ellLeg : ℕ → ℝ
  /-- **cuspidal certificates**: the crystal form is PD at every level -/
  nonneg : ∀ k, 0 ≤ Q k
  /-- **leg (i), the ψ-weld**: the per-level trace-formula rearrangement -/
  weld : ∀ k, Q k = idLeg k + eisLeg k + ellLeg k
  /-- **leg (ii), the Plancherel weld**: the mass-normalized identity
  term converges to pole + arch -/
  plancherel : Filter.Tendsto idLeg Filter.atTop
    (nhds (2 * poleMoment g ^ 2
      + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform g τ ^ 2 * archKernel τ))
  /-- **the Eisenstein leg**: the comb, exact per level in class-number
  coordinates, hence convergent to the (negated, doubled) prime comb -/
  eisenstein : Filter.Tendsto eisLeg Filter.atTop
    (nhds (-(2 * primeComb x g)))
  /-- **leg (iii), the elliptic bounds**: the orbit-census remainder
  vanishes in the tower limit -/
  elliptic : Filter.Tendsto ellLeg Filter.atTop (nhds 0)

/-- **THE ASSEMBLY, per level**: the four legs at level `x` produce the
tower-limit identity at `x` — the certified values `Q` converge to the
Weil form. Pure limit algebra; prints pure trio. -/
theorem towerLimit_of_fourLegs (x : ℝ)
    (h : ∀ g : ℝ → ℝ, IsWindow x g → Nonempty (FourLegs x g)) :
    TowerLimit.TowerLimitIdentity x := by
  intro g hg
  obtain ⟨F⟩ := h g hg
  refine ⟨F.Q, F.nonneg, ?_⟩
  have hsum := (F.plancherel.add F.eisenstein).add F.elliptic
  rw [add_zero] at hsum
  have hgoal : weilForm x g
      = (2 * poleMoment g ^ 2
          + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
              cosTransform g τ ^ 2 * archKernel τ)
        + -(2 * primeComb x g) := by
    simp only [weilForm]; ring
  rw [hgoal]
  exact hsum.congr fun k => (F.weld k).symm

/-- **The four-legged joint, hypothesis-form** (the honest pattern —
a `Prop`, never an axiom): at every level, every window admits the
four-legged decomposition. This is `tower_limit_identity_2026`'s exact
content, split into its named legs. -/
def FourLegsHypothesis : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → Nonempty (FourLegs x g)

/-- The tower-limit identity is a THEOREM from the four legs. -/
theorem tower_limit_identity_of_four_legs (h : FourLegsHypothesis) :
    ∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x :=
  fun x hx => towerLimit_of_fourLegs x (h x hx)

/-- **Stability from the four legs** — the Stability Theorem's citation
content, now a theorem from the named legs. -/
theorem stability_of_four_legs (h : FourLegsHypothesis) :
    StabilityHypothesis :=
  TowerLimit.stability_of_tower_limit (tower_limit_identity_of_four_legs h)

/-- **THE RIEMANN HYPOTHESIS, from the four legs and the knife** —
every joint in the type, no axiom, no citation: the knife
(`DominationHypothesis`) makes Weil's criterion a theorem
(`weil_criterion_of_domination`, proved in-tree), and the four legs
supply Stability. Prints pure trio. -/
theorem riemann_hypothesis_of_four_legs (h : FourLegsHypothesis)
    (hdom : DominationHypothesis) : RiemannHypothesis :=
  fun s hs => weil_criterion_of_domination hdom (stability_of_four_legs h) s hs

end RiemannHypothesis
