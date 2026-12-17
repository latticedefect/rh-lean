# ArithmeticBound, subtree B: the high side and how the prime excess enters

Source: openai/math @ 0a7d702b, read-only copy at
(a session scratchpad; refetch from openai/math @ 0a7d702b) `/private/tmp/claude-501/s/713670678081/scratchpad/oai_fetch/math/lean/OAI/NumberTheory/`. Paths below are relative to
`ExtendedRiemannHypothesis/` unless they start with `Transcendence/`. Our join files are in this folder's parent
(`CountJoin.lean`, `LevelJoin.lean`, `GmJoin.lean`).

## 1. Statements

**`High.Law`** (`Activation/High/Statement.lean:27-43`), verbatim in content:

```
∀ K [Field K] [NumberField K] (_ : Chebotarev K) (q : ℕ) (P : ScaleParams) (C : ℝ),
∃ D > 0, ∀ᶠ s in Scale.large q P,
  ∀ h : Gal(K/ℚ), s.Excess h →
  ∀ ell : ℕ, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
  ∀ {A} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A), H.ProductFormulaAt i →
  ∀ {L} [Finite L] [Nonempty L] {n} [NeZero n] (V : View Plane L) (z : Fin n → L → 𝓞 K) (S : Sensors (𝓞 K) L),
    0 ≤ height s (finrank ℚ K) C →
    (∀ j l, WidthLE (z j l) (height s (finrank ℚ K) C)) →
    S.Charged V (H.global i) (n * budget s) →
    (∀ j, Eligible s h⁻¹ V S (z j)) →
    ∃ T, (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧
         (∀ j, T.CoversSmall (z j) ell (1/100) D) ∧
         T.bar V (H.global i) ≤ S.bar V (H.global i) + 3 * n
```

No `IsGalois`, no digit prime structure (only `q : ℕ`), and `ell` is any integer in `(1, exp(2m²)]`.

**The stage in `estimate`** (`Activation/Theorem.lean:76,93-94`): `high K cheb Q.q sa C` gives `⟨D, hD, stage⟩`; after
`filter_upwards`, `stage' g excess p.val p.property.one_lt hp' H i hPF V (g • y) S h0 hz hc (cert g)` returns
`⟨T, hST, cover', hT⟩`, with `z := g • y`, `h := g`, `ell := p` the auxiliary prime, `hp' : log p ≤ 2 m²`,
`hz` the conjugated width bound (`Theorem.lean:89-91`, `WidthLE` mapped through `MulSemiringAction.toRingHom _ _ g`),
`hc : S.Charged … (n * (m² b⁶⁰))` and `cert g : ∀ j, Eligible s g⁻¹ V S (g • y j)` from `LowSensors.Law`
(`Activation/Low/Statement.lean:24-35`).

**Main theorems of the subtree.**
- `High.law [Sensors.Law] [Gain.Law] : Law` (`Activation/High/Bridge.lean:116-130`). Proved modulo two interfaces,
  instantiated in `Theorem.lean:112-113` (`Sensors.law`, `Gain.law`, not in this subtree).
- `eventually_schedules (C) (hd : 0 < d) : ∀ᶠ s in Scale.large q P, Schedules s d C`
  (`Activation/High/ScheduleProof.lean:126-153`). `Schedules s d C` (`Schedule.lean:70-75`): for **any** weights
  `wa wb : Nat.Primes → ℝ`, `Density d wa → Density d wb → BandExcess s.b s.m q s.H s.core d wa →
  Step s wa wb (height s d C) cost → 1 < ell → log ell ≤ 2m² → ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + 3`.
- `seed` (`Seed.lean:173-189`), `Pool.propagate` (`Propagate.lean:108-141`), `Grow.pool` / `Grow.covers`
  (`Repeat.lean:104-108, 111-141`): the three stages.
- `select_places` (`Places.lean:50-72`): the place/tag accounting.
- `Covers.install_covers`, `normalize_bound` (`Install.lean:65-72, 95-113`); `shape_*` (`Tents.lean`).

Parameters (`Parameters.lean:19,22-23`): `budget s = m² b⁶⁰`; `height s d C = m·(log q / d) + C·√(log m)`.
Scale (`Primes/Scale.lean:33,52-53`): `X = m² b¹⁰⁰`, `m = b^J`, `J ≥ 100000`;
`BandExcess b m q H core d w := ∀ s ∈ H.carrier, log q / d + b/m ≤ core.weight (s / X) w`;
`Scale.Excess h := BandExcess … (finrank ℚ K) (primeWeight h⁻¹)` (`Primes/Excess.lean:17-19`).
`Band.weight x w = Σ_{p : x·p ∈ B} w p` (`Primes/Band.lean:82`). `primeWeight g p = mass g p · dLog p`,
`dLog p = (p−1)/p² · log p` (`Primes/Frob.lean:39-44`, `Primes/Dirichlet.lean:47`). Since `√X = m b⁵⁰`, the excess
`b/m` is `b⁵¹/√X`.

## 2. The proof as a numbered argument

Objects.
- **Sensor** (`Activation/Sensor/Tent.lean:243-248`): a tent (two-clause mask on the plane's horizontal coordinate) applied to
  an input signal `z : L → 𝓞 K`. Profile `W = min(f, g)` (`Tent.lean:97`).
- **High sensor**: `shape r b = Tent.near` (`Tents.lean:33-35`, `Low/Near.lean:22-26`), with
  `W(x) = a·x − (4/r.outer)·|x − e^{center}|` (`W_near`, `Near.lean:38`). The depth `a` is `1/2`, `1/5`, `1/16` for
  stages first, second, third (`Batch.lean:66-69`). `radius P` has `outer = min(1/4, P.c/4)` and
  `inner = outer/1000` (`Schedule.lean:32-35`, `Batch.lean:51`).
- **Batch** `(stage, center)` (`Batch.lean:84-86`). It has a window (log-radius `outer`), a core (log-radius `inner`) and a
  half-core. `install S hist` appends one sensor per batch per lane (`fresh`, `Install.lean:28-37`).
- **Cost** of a history: `bar(install hist)/n` (`Bridge.lean:84`). Here `bar` is the barred limit of the mask price
  (`Sensor/Defs.lean:47`).

Steps.

1. **Tent geometry** (`Tents.lean`).
   - `shape_high_core`: on a batch core, `W(x) ≥ x/100`.
   - `shape_small`: sites bounded by `bound r = 8/r.outer`. This bound is the `D` of the law (`Bridge.lean:119`) and
     depends only on `P`.
   - `shape_window`: `W < 0` off the window and `W < hi` when the scale is `≤ hi`.
   - `shape_low_core`: on the window, `W(x) + left/100 ≤ (3/4)·x`.
   - `shape_low_boost`: if `b₀.stage.CanBack b.stage` (depth at least halves) and `x·p ∈ b₀.halfCore`, then
     `W_b(y) + left/100 ≤ W_{b₀}(p·y)/p` near `x`.

2. **Gains at each new sensor** (`Bridge.gains`, `Bridge.lean:38-74`). Assume a `Surplus` (`Schedule.lean:47-58`) with
   `wa = primeWeight g` and `wb = primeWeight 1`. At each `x` in the window, `select_places` takes two sets of places.
   - The places over primes `p` with `x·p ∈ core` and `IsFrob v g`, at **tag `m`**.
   - The places over primes `p` with `x·p ∈ boost` and `IsFrob v 1` (degree one: `isFrob_one_iff`,
     `Primes/FrobAPI.lean:129-131`), at **tag 1**.

   Their weighted sum `Σ_v weight(v)·tag(v)·dLog(p_v)` equals exactly
   `m·core.weight x (primeWeight g) + boost.weight x (primeWeight 1)` (`accounting`, `Places.lean:32-45`; disjointness of
   the two bands is needed). It is `≥ h + gain` by `Surplus.enough`. Each place supplies a virtual tag (`Bose.VTag`,
   `Gain/VTag.lean:23`).
   - **Core place, tag `m`**: from `Eligible s g V S (z j)` (`Eligible.lean:27-33`), applied to the extension
     `T = install … hist`. This is the low sensors' certificate, profile `≥ (3/4)·y` near `x`. It dominates the new tent by
     `shape_low_core`. `Surplus.cutoff` gives `m < p`, so tag `m ≤ p`.
   - **Boost place, tag 1**: `Surplus.backing` gives an earlier batch `b₀` with `x·p ∈ b₀.halfCore`. The installed sensor
     `T.Has ((1:Gal) • z j) (shape b₀)` and `Has.frobTag` (`Low/Frob.lean:50-54`) give `Tag p 1`. At a place with
     Frobenius `1`, `p ∣ z^p − z`, and `Tag.frob` (`Pressure/Tag/Defs.lean:36`) applies. The profile is
     `W_{b₀}(p·P₀)/p`, which dominates the new tent by `shape_low_boost`.

   The conclusion is `Gain.Gains (install … hist) V (z j) (shape b) left right (h + gain)`
   (`Gain/Statement.lean:34-44`).

3. **Step: cost of one block** (`Bridge.step`, `Bridge.lean:77-113`). `Gain.Law.activation` (`Gain/Statement.lean:47-57`)
   gives `(r/2)(bar(S++T) − bar S) ≤ peak·(U + 4e^{−r/2} Σ 1/d_j)`, with `r = gain`, `peak = hi` and `d = left`. This is
   the product-formula comparison: finite-place tag weight `≥ h + r` pays the archimedean width `h`. The charge `U` is
   `n·budget s` on the empty history and `Sensors.Law.exists_charged` afterwards. `normalize_bound` turns this into
   `Step`: `cost(block::hist) ≤ cost hist + hi·U/n + 8e^{−gain/2}·|block|·(hi/lo)`.

4. **Stage 1, where the excess is used** (`Seed.lean`).
   - There is one block of `H.card` first-stage batches. Their centers are the log-midpoints of the intervals of `H`, minus
     `log X` (`mid`, `:63-64`), so every window point `x` has `x·X ∈ H` (`window_covered`).
   - The boost band is empty. `seed_surplus.enough` (`:162-170`):
     `height + gain = m·log q/d + C√log m + gain ≤ m·log q/d + b = m·(log q/d + b/m) ≤ m·core.weight x wa`.
     The last step is `BandExcess` at `s = x·X ∈ H`. The middle step uses `C√log m + 8 log m ≤ b`
     (`eventually_first`, `ScheduleProof.lean:68-82`).
   - Cost: `hi·budget = b⁶¹m²/(m²b¹⁰⁰) ≤ 1/2` (`old_cost`, `:48-55`) and `8e^{−4 log m}·H.card·b² ≤ 1/2`, so
     `≤ +1`. The pool has `≥ c·log m` centers, all below `cap = log(b/X)`, with `exp cap < 1/b`.

5. **Stage 2** (`Propagate.lean`, `ScheduleProof.lean:136-141`). The boost band `B` is the union of the stage-1
   half-cores. It has log-length `inner·#pool ≥ inner·c·log m` (`Pool.boost`, `:49-61`) and lies below `1/b`, so it is
   disjoint from `core ⊆ [1/b, b]`.
   - New second-stage batches are sent to `center → −∞` (`x → 0⁺`).
   - `enough_small` (`:85-104`) uses **only** `Density`. Eventually `m·core.weight x wa ≥ m·log q/d − 1`, which is the main
     term only, and `B.weight x wb ≥ B.logLength/d − 1`. The gain `ε·log m` is paid by the split-prime boost.
   - `cheap`: `e^{z}·U → 0`, so the cost per batch is `≤ 9e^{−gain/2}`. Adding `⌈A log m⌉` centers, with `A = 9d/inner`,
     costs `≤ +1` (`eventually_middle`, `:84-108`).

6. **Stage 3**. The same propagation is run from the stage-2 pool with gain `8 log m`. `Grow.covers` places `m³`
   centers hitting a grid of step `log ell/m³` modulo `log ell`. This mesh is `≤ inner` because `log ell ≤ 2m²`
   (`eventually_last`, `:110-121`). The result is `Covers r hist ell`, and the cost is `m³·9e^{−4 log m} ≤ 1`. Total
   `≤ 3`.

7. **Conclusion** (`Bridge.lean:120-130`). `T := install hist`. `Covers` becomes `CoversSmall (z j) ell (1/100) D` by
   `install_covers` with `shape_small` and `shape_high_core`. The bound `cost ≤ cost [] + 3` becomes
   `T.bar ≤ S.bar + 3n`.

   In `estimate` (`Theorem.lean:97-102`) three bounds are added:
   - `hS`: `S.bar ≤ center + charge + n`.
   - `hT`: `T.bar ≤ S.bar + 3n`.
   - Extraction: `J.center(withFinal … (g•y)) ≤ T.bar + n`.

   `withFinal_conj` (`:35-40`) removes `g`. The sum gives gain `≤ 5`.

**Where `Chebotarev K` is used.**
- `cheb.band` is used twice in `High.law` (`Bridge.lean:122-124`): `dens h⁻¹` (class of the excess) and `dens 1` (split
  primes). Both enter only through `enough_small` in stages 2 and 3. They give a qualitative lower bound at `x → 0⁺` with
  "no rate, no uniformity" (`Schedule.lean:37-40`).
- `cheb.auxPrime` is used in `Theorem.lean:79-84` only. It gives `p` with `m² ≤ log p ≤ 2m²` and `Splits K p`.
  - The high side uses `1 < p` and `log p ≤ 2m²` (the stage-3 mesh).
  - `Splits` gives `ρ : 𝓞K →+* ZMod p` (`Splits.exists_map`, `FrobAPI.lean:134-146`) and `m² ≤ log p` is an extraction
    hypothesis (`Extraction/Statement.lean:37`).
  - The `Statement.lean:25-26` docstring says the auxiliary prime is "really any integer > 1 and not too large" on the
    high side.

## 3. Plane positions, widths, heights, digit prime

**Plane positions.**
- Tents read only the horizontal coordinate. `Line.pair l = ⟨l.a • axis, l.b⟩` and `mask_profile : profile P = W (P 0)`
  (`Sensor/Mask.lean:15,53-57`).
- Sites are the slopes on `axis`. `Tent.Small D` bounds them (`Extraction/Cover.lean:18-19`).
- The coverage level `1/100` matches `finalSite = (1/100)•axis` (`Comparison/Gain.lean:35`).
- Frobenius moves positions by `P ↦ p•P` (the `Tag.frob` condition `p·f P ≤ g(p•P)`). This is what lets a sensor at scale
  `t₀` certify one at `t₀/p`.
- `CoversSmall` reads positions modulo dilation by `ell^n`.

**Widths and heights.**
- `WidthLE x h := ∀ σ : R →+* ℂ, ‖σ x‖ ≤ e^h` (`Primes/Digit/Defs.lean:28-29`). The outputs satisfy
  `WidthLE (y j e) (m·Q.c + C√log m)` (`Admissible.height`, `Comparison/Gain.lean:55-56`), and this is exactly
  `High.height`.
- `h` is the archimedean shift `h + r` of the new sensors in `Gain.Law.activation`. It is the target `h + gain` the place
  tags must reach.
- `height_bounds` (`Theorem.lean:42-54`) gives `0 ≤ h ≤ (Q.c + C)·m` for extraction.

**Digit prime `q`.** In the high side `q` appears only through `log q / d`, in two places:
- `height`: `m·Q.c`, with `Q.c = digitCost = log q/d` (`Digit/Defs.lean:32-33,73`; `Q.c_pos` at `Digit/Basic.lean:28-30`).
- The thresholds: `BandExcess`, and `core.logLength ≥ log q − m⁻³` (`RegularL`, `Scale.lean:42`) used in
  `enough_small`.

The tag-`m` main term `m·core.weight ≈ m·log q/d` cancels the output height's main term `m·log q/d` exactly. No
residue at `q` is used in the high side. The residue `Q.res` enters only in extraction (`Theorem.lean:69,97`).

## 4. Relation to our join

**What enters.** The excess enters the high side at one line: `seed_surplus.enough` (`Seed.lean:162-170`). There it is the
real number `core.weight x (primeWeight h⁻¹) = Σ_{p : x·p ∈ core} mass h⁻¹ p · dLog p` at `x = s/X`, `s ∈ H`. Bridge
then uses it per place (`select_places`). So the object is OpenAI's Frobenius-class count with weight `dLog`, sharp
cut-off to a band, in the class of `h⁻¹`.

**On `ℚ(ζ_N)`**, with `h⁻¹ = galPow N a`:
- `CountJoin.primeWeight_eq_charSums` (`CountJoin.lean:194-200`) with `S := s.core.primes x` gives
  `core.weight x (primeWeight (galPow N a)) = φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p∈S} χ(p)·dLog p` (as complex numbers).
  - Its hypothesis `∀ p ∈ S, p.Coprime N` holds once the band primes exceed `N`. In the seed, `Surplus.cutoff` gives
    `p > m` (`Seed.lean:154-161`). In `BandExcess` itself, `p ≥ X/b²` (my arithmetic, from `core ⊆ [1/b, b]` and
    `s ≤ b`).
- So `Scale.Excess h` reads: `log q/d + b/m ≤ φ(N)⁻¹ Re Σ_χ χ(a)⁻¹ Σ_{p∈S} χ(p) dLog p` for every `s ∈ H`.
  - `d = finrank ℚ ℚ(ζ_N) = φ(N)` is Mathlib's, not in our files.
  - The trivial character carries the main term `≈ core.logLength/φ(N)`. The nontrivial characters plus the trivial
    character's error must supply `≈ b/m`. This is a reading, not a Lean statement.
- The boost weight is `primeWeight 1`. For `p ∤ N` it is `[p ≡ 1 mod N]·dLog p` (`CountJoin.mass_galPow` at `a = 1`;
  `FrobAPI.mass_one` (`:169-174`) gives `[Splits K p]` under `IsGalois`). It enters only through `Density`.

**What does not apply.** `frobRiesz_eq_sumLamChi` (`CountJoin.lean:238`), `levelRiesz_eq` / `levelRiesz_eq_zpowers`
(`LevelJoin.lean:126,156`) and `gm_cyc_eq` (`GmJoin.lean:113`) are about a different count:
- weight `log p·(y/p − 1)⁺`, not `(p−1)/p²·log p`;
- primes `p ≤ y`, not a band of multiplicative positions;
- class `a = 1` at a level, not an arbitrary class.

So these theorems do not reach the excess as stated. `LevelJoin.levelCount_eq` (`:90-98`) takes any weight and would
apply with `w = dLog`. But `levelMass` is defined on `ℚ(ζ_N)`; that it is the subfield's `mass` is a docstring reading.
The tool for proving it would be `FrobAPI.weight_push` (`:63-70`), which our files do not use.

**Can the high-side step be stated on these objects?**
- **Scheduling.** `Schedules` / `eventually_schedules` already take arbitrary `wa wb : Nat.Primes → ℝ`, so they could be
  instantiated with the character-sum weights directly.
- **Gains.** `Bridge.gains` / `step` need `wa = primeWeight g` for `g ∈ Gal(K/ℚ)`, because certificates live at places with
  `IsFrob v g`. On `ℚ(ζ_N)` it can be stated with `primeWeight (galPow N a)`. `BandExcess` and `Density` can then be
  rewritten by `primeWeight_eq_charSums` pointwise on the band primes. This needs `Band.weight` congruence on primes
  `> N`.
- **Not written.** No door `BandExcess … (primeWeight (galPow N a)) ↔ (character-sum form)` exists in this folder. A grep
  for `BandExcess` and `core.weight` finds only `CountJoin.lean:183`'s docstring and `NOTES.md` / `FILL.md` prose.
- **Boundary case.** For `p ∣ N` the two sides can differ, e.g. `p = 2` with `N ≡ 2 mod 4`, where `2` is unramified. This
  is irrelevant at band primes `> m`.

**What the high side shows about where the RH-strength input is.**
- Only stage 1 needs the excess, and it needs it at one regular scale, for every `s ∈ H` at once.
- Stages 2–3 need only qualitative density (PNT-in-progressions strength on `ℚ(ζ_N)`, by my reading), applied at `x → 0⁺`.
- So the attack point named by this subtree is exactly the `BandExcess` lower bound on the band-windowed `dLog`
  Frobenius count. `FILL.md` lists it as (P2).

## 5. Not read

- **Read in full.**
  - All 13 files of `Activation/High/`, `Activation/LogInterval.lean`, `Activation/Theorem.lean`.
  - `Primes/{FrobAPI, Digit/Basic, Digit/Defs, Excess, Chebotarev, Band, Scale, Frob}.lean`.
  - `Label/Restriction.lean`.
  - `Activation/{Gain/Statement, Gain/VTag, Gain/VTagLift, Gain/Window, Low/Frob, Low/Local, Low/Near, Low/Statement,
    Sensor/Defs, Sensor/Law, Sensor/Mask, Sensor/Read, Extraction/Cover, Extraction/Statement, Statement}.lean`.
  - `Comparison/Gain.lean`; the `Tag` inductive (`Pressure/Tag/Defs.lean`); lines 1-49 of `Primes/Dirichlet.lean`.
- **Skimmed.**
  - `Activation/Sensor/Tent.lean`: declarations and the `Tent` / `Sensors` structures only.
  - `Low/Test.lean:70-120` and `Low/Final.lean:20-45`: where `Eligible s h⁻¹ V S (h • y j)` is produced from
    `Admissible.tag` via Transfer. I did not follow that proof.
- **Not read.**
  - The proofs of `Gain.Law` and `Sensors.Law` (`Gain/Final`, `Sensor/ProductFormula`, `Arch/*`) and of
    `Extraction.Law` and `LowSensors.Law`. These are instance arguments here.
  - `Bose.Tag` semantics beyond the constructors; `PL.rescale`; `View.withFinal` internals; `MaskPrice/*`;
    `Primes/{FrobRestrict, FrobHecke, FrobZeta, ChebotarevProof}`; `Transcendence/`.
- **Not checked in Lean.** Nothing was built or run. Claims about `ℚ(ζ_N)` beyond what `CountJoin`/`LevelJoin`/`GmJoin`
  state (`finrank = φ(N)`, the band-prime size bound, the `p ∣ N` edge case) are my reading.
- **Not found.** `IsFrob.pow_smul_sub_mem` (`FrobAPI.lean:72`) has no use in the ERH tree (grep).
