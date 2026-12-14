import Mathlib
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder

/-!
# The ζ ladder: the regular rungs of `ζ(1 − k)` and the Eisenstein congruence primes

Tom, 2026-12-14: "Yes, build them". The fresh_start notes 47, 48 and 51 read the values `ζ(−1), ζ(−3), …` as a
ladder whose "regular" rungs carry framework integers and whose breaks start at the "matter prime 11"; their reader
corrected it (`intake/raw/plans_2026-12-14/fresh_start_dig/LOOKED_AT.md`, item 4). This module proves the corrected
statements. `ζ(1 − k) = −B_k/k` is `zetaNeg k` with Mathlib's `bernoulli` (`riemannZeta_one_sub_nat`, from Mathlib's
`riemannZeta_neg_nat_eq_bernoulli`); `S_k` is Mathlib's `CuspForm 𝒮ℒ k`.

* **Mathlib's Bernoulli numbers to 100** (`bTable_rec`, `bernoulli'_eq_bT`, `bernoulli_eq_bT`): a table of `B'₀ … B'₁₀₀`
  satisfies Mathlib's recursion `bernoulli'_def` at every `n ≤ 100` (one `decide +kernel`, seconds), so by strong
  induction it is `bernoulli'`. `RH.Rank24Ladder` went step by step to 22.
* **The ladder** (`zetaNeg_values`, `riemannZeta_neg_odd_values`, `zetaNumTable`, `zetaNeg_num`, `breaks_primes`,
  `breaks_primeFactors`): the values of `riemannZeta` at `−1, −3, …, −23`; the numerator of `ζ(1 − k)` at every even
  `k ≤ 100`; and at the breaks of weight 12 to 32 the numerator in primes: `691`; `3617`; `−43867`; `283·617`;
  `−131·593`; `103·2294797` (`236364091` is not prime); `−657931`; `9349·362903`; `−1721·1001259881`;
  `37·683·305065927`. `37` is the smallest irregular prime, not `691` (`irregular_thirtyseven`).
* **The regular rungs at every weight** (`ladder_regular`, `factorial_growth`, `abs_bernoulli_gt`,
  `one_lt_abs_zetaNeg`, `zetaNeg_num_natAbs_eq_one_iff`, `zetaNeg_eq_neg_twelfth_iff`): for every even `k ≥ 2` the
  numerator of `ζ(1 − k)` is `±1` exactly for `k ∈ {2, 4, 6, 8, 10, 14}`. The table settles `k ≤ 100`; from `k = 18` on,
  `|B_k| > k` (Mathlib's `hasSum_zeta_nat`: `ζ(k) ≥ 1`, so `|B_k| ≥ 2 k!/(2π)^k`, and `π < 3.15`), so `|ζ(1 − k)| > 1`.
  `ζ(1 − k) = −1/12` only at `k = 2, 14`.
* **The regular rungs are the weights with no cusp form** (`rank_cuspForm`, `rank_cuspForm_eq_zero_iff`,
  `regular_iff_no_cuspForm`, `riemannZeta_inv_int_iff_no_cuspForm`): Mathlib's dimension formula
  (`ModularForm.dimension_level_one`, `CuspForm.discriminantEquiv`) gives `dim S_k = ⌊k/12⌋ − [k ≡ 2 mod 12]` for every
  even `k`, so `S_k = 0` exactly at `2, 4, 6, 8, 10, 14`; for every even `k ≥ 2`, `ζ(1 − k)` is the reciprocal of an
  integer iff `S_k = 0`.
* **The breaks of weight 12 to 22 are the tree's cusp forms** (`breaks_cuspForms`, `breaks_eisenstein_two`,
  `siegelMass_24_num_eq_breaks`): `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ` are nonzero and `dim S_k = 1` there (`2` at 24); the
  numerator `N_k` divides the Eisenstein factor at 2, `1 + 2^{k−1} − a_k(2) = 3·691, 9·3617, 3·43867, 3·174611,
  27·77683`; the rank-24 Siegel mass numerator is `691 · N₁₂N₁₆N₁₈N₂₀N₂₂`.
* **The readings** (`E_coeff_eq_zeta`, `lockConst_eq_two_div_zeta`, `two_forty`, `leech_two_ladder`,
  `eleven_eq_weight_sub_one`, `vonStaudt_twelve`, `den_ladder`): `E_k`'s coefficients are `(2/ζ(1 − k)) σ_{k−1}(n)`.
  `240 = 2/ζ(−3)` is the `E₄` coefficient; it equals `1/ζ(−7)` only because `B₈ = B₄` (the weight-8 Eisenstein
  series has `q¹` coefficient `2/ζ(−7) = 480`). `196560 = (2/ζ(−11))(1 + 2¹¹ − τ(2)) = (65520/691)·2073 = 3·65520 =
  72·2730`, with the primes of `2730`. The "matter prime 11" is `12 − 1`, the exponent in `σ₁₁`; at the next breaks
  it is `15, 17, 19, 21`. `7` and `13` are von Staudt–Clausen primes of `B₁₂`: its denominator is
  `2730 = 2·3·5·7·13`, the primes with `p − 1 ∣ 12`; and the denominator of every `B_k`, `k ≤ 100`, is that product.

Cited, not proved: that every prime factor `ℓ` of the numerator of `B_k/k` (`k ≥ 12`, `k ≠ 14`) is an Eisenstein
congruence prime, `a_f(p) ≡ 1 + p^{k−1}` at every `p` modulo a prime above `ℓ` for some eigenform `f` of weight `k`
(classical; the Lean checks it at `p = 2` for weights 12 to 22 only, where `S_k` is one-dimensional, and
`RH.Rank24Ladder` derives 691 and 3617 at every prime from the integrality of the Leech and Barnes–Wall counts);
Kummer's criterion behind "irregular".
-/

set_option autoImplicit false

namespace RH.ZetaLadder

open Finset UpperHalfPlane ModularForm
open scoped MatrixGroups ArithmeticFunction.sigma Real Nat
open RH.LeechLock (tau ThetaLeech f16)
open RH.Rank24Ladder (f18 f20 f22 E12)

/-! ## 1. Mathlib's Bernoulli numbers `B₀, …, B₁₀₀`, from the recursion -/

/-- The table `B'₀, B'₁, …, B'₁₀₀` (Mathlib's `bernoulli'`; `B'₁ = 1/2`). -/
def bTable : List ℚ :=
  [1, 1/2, 1/6, 0, -1/30, 0, 1/42, 0, -1/30, 0, 5/66, 0, -691/2730, 0, 7/6, 0, -3617/510, 0, 43867/798, 0,
    -174611/330, 0, 854513/138, 0, -236364091/2730, 0, 8553103/6, 0, -23749461029/870, 0, 8615841276005/14322, 0,
    -7709321041217/510, 0, 2577687858367/6, 0, -26315271553053477373/1919190, 0, 2929993913841559/6, 0,
    -261082718496449122051/13530, 0, 1520097643918070802691/1806, 0, -27833269579301024235023/690, 0,
    596451111593912163277961/282, 0, -5609403368997817686249127547/46410, 0, 495057205241079648212477525/66, 0,
    -801165718135489957347924991853/1590, 0, 29149963634884862421418123812691/798, 0,
    -2479392929313226753685415739663229/870, 0, 84483613348880041862046775994036021/354, 0,
    -1215233140483755572040304994079820246041491/56786730, 0, 12300585434086858541953039857403386151/6, 0,
    -106783830147866529886385444979142647942017/510, 0, 1472600022126335654051619428551932342241899101/64722, 0,
    -78773130858718728141909149208474606244347001/30, 0, 1505381347333367003803076567377857208511438160235/4686, 0,
    -5827954961669944110438277244641067365282488301844260429/140100870, 0,
    34152417289221168014330073731472635186688307783087/6, 0,
    -24655088825935372707687196040585199904365267828865801/30, 0,
    414846365575400828295179035549542073492199375372400483487/3318, 0,
    -4603784299479457646935574969019046849794257872751288919656867/230010, 0,
    1677014149185145836823154509786269900207736027570253414881613/498, 0,
    -2024576195935290360231131160111731009989917391198090877281083932477/3404310, 0,
    660714619417678653573847847426261496277830686653388931761996983/6, 0,
    -1311426488674017507995511424019311843345750275572028644296919890574047/61410, 0,
    1179057279021082799884123351249215083775254949669647116231545215727922535/272118, 0,
    -1295585948207537527989427828538576749659341483719435143023316326829946247/1410, 0,
    1220813806579744469607301679413201203958508415202696621436215105284649447/6, 0,
    -211600449597266513097597728109824233673043954389060234150638733420050668349987259/4501770, 0,
    67908260672905495624051117546403605607342195728504487509073961249992947058239/6, 0,
    -94598037819122125295227433069493721872702841533066936133385696204311395415197247711/33330]

/-- `B'ₙ` read off the table. -/
def bT (n : ℕ) : ℚ := bTable.getD n 0

/-- One step of Mathlib's recursion `bernoulli'_def` read on the table, with `n.choose k` written with factorials. -/
def bStep (n : ℕ) : ℚ :=
  1 - ∑ k ∈ range n, ((n ! / (k ! * (n - k)!) : ℕ) : ℚ) / (n - k + 1) * bT k

set_option maxRecDepth 100000 in
/-- The table satisfies the recursion at every `n ≤ 100` (checked by the kernel). -/
theorem bTable_rec : ∀ n, n ≤ 100 → bT n = bStep n := by
  decide +kernel

/-- **`B'ₙ` is the table's entry for every `n ≤ 100`**, by strong induction on Mathlib's recursion. -/
theorem bernoulli'_eq_bT : ∀ n, n ≤ 100 → bernoulli' n = bT n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [bernoulli'_def, bTable_rec n hn, bStep]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [ih k hk' (by omega), Nat.choose_eq_factorial_div_factorial hk'.le]

/-- `Bₙ = B'ₙ` is the table's entry for `n ≤ 100`, `n ≠ 1`. -/
theorem bernoulli_eq_bT {n : ℕ} (h1 : n ≠ 1) (hn : n ≤ 100) : bernoulli n = bT n := by
  rw [bernoulli_eq_bernoulli'_of_ne_one h1, bernoulli'_eq_bT n hn]

/-! ## 2. `ζ(1 − k) = −B_k/k`, and the ladder to `k = 100` -/

/-- `ζ(1 − k)` as a rational number: `−B_k/k` (`riemannZeta_one_sub_nat`). -/
def zetaNeg (k : ℕ) : ℚ := -bernoulli k / k

/-- **`ζ(1 − k) = −B_k/k` for every `k ≥ 2`**, from Mathlib's `riemannZeta_neg_nat_eq_bernoulli` (at odd `k` both
sides are `0`). -/
theorem riemannZeta_one_sub_nat {k : ℕ} (hk : 2 ≤ k) : riemannZeta (1 - k) = (zetaNeg k : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h : (1 : ℂ) - ((m + 1 : ℕ) : ℂ) = -(m : ℂ) := by push_cast; ring
  rw [h, riemannZeta_neg_nat_eq_bernoulli, zetaNeg]
  rcases Nat.even_or_odd m with hm | hm
  · have hb : bernoulli (m + 1) = 0 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
      exact bernoulli'_eq_zero_of_odd hm.add_one (by omega)
    simp [hb]
  · rw [hm.neg_one_pow]
    push_cast
    ring

/-- `ζ(1 − k)` read off the table. -/
def zetaT (k : ℕ) : ℚ := -bT k / k

/-- `ζ(1 − k)` is the table's value for `2 ≤ k ≤ 100`. -/
theorem zetaNeg_eq_zetaT {k : ℕ} (hk : 2 ≤ k) (hK : k ≤ 100) : zetaNeg k = zetaT k := by
  rw [zetaNeg, zetaT, bernoulli_eq_bT (by omega) hK]

/-- A value of `ζ` at `s = 1 − k` from a value of `−B_k/k`. -/
theorem riemannZeta_of_zetaNeg {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : s = 1 - k) {q : ℚ} (hq : zetaNeg k = q) :
    riemannZeta s = q := by
  rw [hs, riemannZeta_one_sub_nat hk, hq]

/-- The values `ζ(1 − k) = −B_k/k` for `k = 2, 4, …, 32`. -/
theorem zetaNeg_values :
    zetaNeg 2 = -1 / 12 ∧ zetaNeg 4 = 1 / 120 ∧ zetaNeg 6 = -1 / 252 ∧ zetaNeg 8 = 1 / 240 ∧
      zetaNeg 10 = -1 / 132 ∧ zetaNeg 12 = 691 / 32760 ∧ zetaNeg 14 = -1 / 12 ∧ zetaNeg 16 = 3617 / 8160 ∧
      zetaNeg 18 = -43867 / 14364 ∧ zetaNeg 20 = 174611 / 6600 ∧ zetaNeg 22 = -77683 / 276 ∧
      zetaNeg 24 = 236364091 / 65520 ∧ zetaNeg 26 = -657931 / 12 ∧ zetaNeg 28 = 3392780147 / 3480 ∧
      zetaNeg 30 = -1723168255201 / 85932 ∧ zetaNeg 32 = 7709321041217 / 16320 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [zetaNeg_eq_zetaT (by norm_num) (by norm_num)]; decide +kernel)

/-- **The values of Mathlib's `riemannZeta` at `−1, −3, …, −23`.** -/
theorem riemannZeta_neg_odd_values :
    riemannZeta (-1) = -1 / 12 ∧ riemannZeta (-3) = 1 / 120 ∧ riemannZeta (-5) = -1 / 252 ∧
      riemannZeta (-7) = 1 / 240 ∧ riemannZeta (-9) = -1 / 132 ∧ riemannZeta (-11) = 691 / 32760 ∧
      riemannZeta (-13) = -1 / 12 ∧ riemannZeta (-15) = 3617 / 8160 ∧ riemannZeta (-17) = -43867 / 14364 ∧
      riemannZeta (-19) = 174611 / 6600 ∧ riemannZeta (-21) = -77683 / 276 ∧
      riemannZeta (-23) = 236364091 / 65520 := by
  obtain ⟨h2, h4, h6, h8, h10, h12, h14, h16, h18, h20, h22, h24, -⟩ := zetaNeg_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [riemannZeta_of_zetaNeg (k := 2) (by norm_num) (by norm_num) h2]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 4) (by norm_num) (by norm_num) h4]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 6) (by norm_num) (by norm_num) h6]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 8) (by norm_num) (by norm_num) h8]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 10) (by norm_num) (by norm_num) h10]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 12) (by norm_num) (by norm_num) h12]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 14) (by norm_num) (by norm_num) h14]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 16) (by norm_num) (by norm_num) h16]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 18) (by norm_num) (by norm_num) h18]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 20) (by norm_num) (by norm_num) h20]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 22) (by norm_num) (by norm_num) h22]; push_cast; ring
  · rw [riemannZeta_of_zetaNeg (k := 24) (by norm_num) (by norm_num) h24]; push_cast; ring

/-- The numerators of `ζ(1 − k) = −B_k/k` at `k = 2, 4, …, 100` (entry `j` is `k = 2j + 2`). -/
def zetaNumTable : List ℤ :=
  [-1, 1, -1, 1, -1, 691, -1, 3617, -43867, 174611, -77683, 236364091, -657931, 3392780147, -1723168255201,
    7709321041217, -151628697551, 26315271553053477373, -154210205991661, 261082718496449122051,
    -1520097643918070802691, 2530297234481911294093, -25932657025822267968607, 5609403368997817686249127547,
    -19802288209643185928499101, 61628132164268458257532691681, -29149963634884862421418123812691,
    354198989901889536240773677094747, -2913228046513104891794716413587449,
    1215233140483755572040304994079820246041491, -396793078518930920708162576045270521,
    106783830147866529886385444979142647942017, -133872729284212332186510857141084758385627191,
    4633713579924631067171126424027918014373353, -43010895638096200108659330496510205957469661721,
    5827954961669944110438277244641067365282488301844260429, -923038305114085622008920911661422572613197507651,
    1297636253996598563562484002136063152861329885729779,
    -31911258890415448330398387349964774884015336567107729499,
    4603784299479457646935574969019046849794257872751288919656867,
    -40902784126466971629833036824055363419700878721225693045893,
    2024576195935290360231131160111731009989917391198090877281083932477,
    -15365456265527410548229019707587476657623969457055556552604581,
    119220589879456137090501038547210167576886388688366240390629080961277,
    -235811455804216559976824670249843016755050989933929423246309043145584507,
    56329823835110327303888166458198989115623542770410223609709405514345489,
    -25974761842122222757602163391770238382095923727716949392259895857120201,
    211600449597266513097597728109824233673043954389060234150638733420050668349987259,
    -1385882870875622359674512602987828685864126443438867092021917576530468307311,
    94598037819122125295227433069493721872702841533066936133385696204311395415197247711]

/-- The numerator table against the Bernoulli table (checked by the kernel). -/
theorem zetaT_num_table : ∀ j, j < 50 → (zetaT (2 * j + 2)).num = zetaNumTable.getD j 0 := by
  decide +kernel

/-- **The ladder.** For every even `k` with `2 ≤ k ≤ 100` the numerator of `ζ(1 − k) = −B_k/k` is the entry
`k/2 − 1` of `zetaNumTable`. -/
theorem zetaNeg_num {k : ℕ} (hk : 2 ≤ k) (hK : k ≤ 100) (he : Even k) :
    (zetaNeg k).num = zetaNumTable.getD (k / 2 - 1) 0 := by
  obtain ⟨r, rfl⟩ := he
  have h1 : r + r = 2 * (r - 1) + 2 := by omega
  have h2 : (r + r) / 2 - 1 = r - 1 := by omega
  rw [zetaNeg_eq_zetaT hk hK, h2, h1]
  exact zetaT_num_table (r - 1) (by omega)

/-- The regular rungs of the table (checked by the kernel). -/
theorem zetaT_regular : ∀ k, k ≤ 100 → 2 ≤ k → k % 2 = 0 →
    ((zetaT k).num.natAbs = 1 ↔ k ∈ ({2, 4, 6, 8, 10, 14} : Finset ℕ)) := by
  decide +kernel

/-- No even rung of the table is `0` (checked by the kernel). -/
theorem zetaT_ne_zero : ∀ k, k ≤ 100 → 2 ≤ k → k % 2 = 0 → zetaT k ≠ 0 := by
  decide +kernel

/-- **The regular rungs to `k = 100`**: for even `k` with `2 ≤ k ≤ 100` the numerator of `ζ(1 − k)` is `±1` exactly
for `k ∈ {2, 4, 6, 8, 10, 14}`. (Every weight: `zetaNeg_num_natAbs_eq_one_iff`.) -/
theorem ladder_regular {k : ℕ} (hk : 2 ≤ k) (hK : k ≤ 100) (he : Even k) :
    (zetaNeg k).num.natAbs = 1 ↔ k ∈ ({2, 4, 6, 8, 10, 14} : Finset ℕ) := by
  rw [zetaNeg_eq_zetaT hk hK]
  exact zetaT_regular k hK hk (Nat.even_iff.mp he)

/-- A list of primes multiplies to a number whose prime factors are the list. -/
theorem primeFactors_prod (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) : l.prod.primeFactors = l.toFinset := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have hp : p.Prime := hl p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hl q (by simp [hq])
    have h0 : t.prod ≠ 0 := List.prod_ne_zero fun h => Nat.not_prime_zero (ht 0 h)
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero h0, hp.primeFactors, ih ht, List.toFinset_cons]
    rfl

set_option maxRecDepth 100000 in
/-- **The breaks of weights 12 to 32: the numerators of `ζ(1 − k)` and their primes**, the Eisenstein congruence
primes of weight `k` (`103 · 2294797` at 24: `236364091` is not prime). -/
theorem breaks_primes :
    (zetaNeg 12).num = 691 ∧ (zetaNeg 16).num = 3617 ∧ (zetaNeg 18).num = -43867 ∧
      (zetaNeg 20).num = 283 * 617 ∧ (zetaNeg 22).num = -(131 * 593) ∧ (zetaNeg 24).num = 103 * 2294797 ∧
      (zetaNeg 26).num = -657931 ∧ (zetaNeg 28).num = 9349 * 362903 ∧
      (zetaNeg 30).num = -(1721 * 1001259881) ∧ (zetaNeg 32).num = 37 * 683 * 305065927 ∧
      (∀ p ∈ [691, 3617, 43867, 283, 617, 131, 593, 103, 2294797, 657931, 9349, 362903, 1721, 1001259881, 37, 683,
        305065927], Nat.Prime p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [zetaNeg_num (by norm_num) (by norm_num) (by decide)]; decide +kernel)
    | norm_num

/-- **The Eisenstein congruence primes of weights 12 to 32**: the prime factors of the numerator of `ζ(1 − k)`. -/
theorem breaks_primeFactors :
    (zetaNeg 12).num.natAbs.primeFactors = {691} ∧ (zetaNeg 16).num.natAbs.primeFactors = {3617} ∧
      (zetaNeg 18).num.natAbs.primeFactors = {43867} ∧ (zetaNeg 20).num.natAbs.primeFactors = {283, 617} ∧
      (zetaNeg 22).num.natAbs.primeFactors = {131, 593} ∧
      (zetaNeg 24).num.natAbs.primeFactors = {103, 2294797} ∧ (zetaNeg 26).num.natAbs.primeFactors = {657931} ∧
      (zetaNeg 28).num.natAbs.primeFactors = {9349, 362903} ∧
      (zetaNeg 30).num.natAbs.primeFactors = {1721, 1001259881} ∧
      (zetaNeg 32).num.natAbs.primeFactors = {37, 683, 305065927} := by
  obtain ⟨h12, h16, h18, h20, h22, h24, h26, h28, h30, h32, hp⟩ := breaks_primes
  have key : ∀ (l : List ℕ), (∀ p ∈ l, p ∈ [691, 3617, 43867, 283, 617, 131, 593, 103, 2294797, 657931, 9349,
      362903, 1721, 1001259881, 37, 683, 305065927]) → l.prod.primeFactors = l.toFinset :=
    fun l hl => primeFactors_prod l fun p h => hp p (hl p h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h12]; exact key [691] (by decide)
  · rw [h16]; exact key [3617] (by decide)
  · rw [h18]; exact key [43867] (by decide)
  · rw [h20]; exact key [283, 617] (by decide)
  · rw [h22]; exact key [131, 593] (by decide)
  · rw [h24]; exact key [103, 2294797] (by decide)
  · rw [h26]; exact key [657931] (by decide)
  · rw [h28]; exact key [9349, 362903] (by decide)
  · rw [h30]; exact key [1721, 1001259881] (by decide)
  · rw [h32]; exact key [37, 683, 305065927] (by decide)

/-- **`37` is the smallest irregular prime (Kummer), not `691`**: `37` divides the numerator of `B₃₂` with
`32 ≤ 37 − 3`, and no prime `p < 37` divides the numerator of any `B_k` with even `2 ≤ k ≤ p − 3`. `691` is the first
break of the ladder (weight 12); `37` is a break at weight 32. -/
theorem irregular_thirtyseven :
    (37 : ℤ) ∣ (bernoulli 32).num ∧ 32 ≤ 37 - 3 ∧
      ∀ p : ℕ, p < 37 → p.Prime → ∀ k, 2 ≤ k → k ≤ p - 3 → Even k → ¬ (p : ℤ) ∣ (bernoulli k).num := by
  refine ⟨by rw [bernoulli_eq_bT (by norm_num) (by norm_num)]; decide +kernel, by norm_num, ?_⟩
  intro p hp hpr k hk hkp he
  rw [bernoulli_eq_bT (by omega) (by omega), Int.dvd_iff_emod_eq_zero]
  have : ∀ p : ℕ, p < 37 → ∀ k, k ≤ p - 3 → (p.Prime ∧ 2 ≤ k ∧ k % 2 = 0) → (bT k).num % (p : ℤ) ≠ 0 := by
    decide +kernel
  exact this p hp k hkp ⟨hpr, hk, Nat.even_iff.mp he⟩

/-! ## 3. Every weight: `|B_k| > k` for even `k ≥ 18`, so the ladder has no regular rung above 14 -/

/-- `2m · 63^{2m} < 2 (2m)! · 10^{2m}` for `m ≥ 9`, that is `2(2m)!/6.3^{2m} > 2m`. -/
theorem factorial_growth : ∀ m, 9 ≤ m → 2 * m * 63 ^ (2 * m) < 2 * (2 * m)! * 10 ^ (2 * m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have e1 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e1, Nat.factorial_succ, Nat.factorial_succ]
    simp only [pow_succ]
    set P := 63 ^ (2 * m)
    set T := 10 ^ (2 * m)
    set F := (2 * m)!
    have h3969 : 3969 ≤ 100 * (2 * m + 1) * (2 * m) := by nlinarith
    calc (2 * m + 1 + 1) * (P * 63 * 63) = (2 * m + 2) * 3969 * P := by ring
      _ ≤ (2 * m + 2) * (100 * (2 * m + 1) * (2 * m)) * P := by gcongr
      _ = (2 * m + 2) * (100 * (2 * m + 1)) * (2 * m * P) := by ring
      _ < (2 * m + 2) * (100 * (2 * m + 1)) * (2 * F * T) := by gcongr
      _ = 2 * ((2 * m + 1 + 1) * ((2 * m + 1) * F)) * (T * 10 * 10) := by ring

/-- **`|B_{2m}| > 2m` for `m ≥ 9`**, from Mathlib's `hasSum_zeta_nat` (`ζ(2m) ≥ 1`, so
`|B_{2m}| ≥ 2 (2m)!/(2π)^{2m}`) and `π < 3.15`. -/
theorem abs_bernoulli_gt {m : ℕ} (hm : 9 ≤ m) : (2 * m : ℝ) < |(bernoulli (2 * m) : ℝ)| := by
  have hs := hasSum_zeta_nat (k := m) (by omega)
  have hg' : (2 * m : ℝ) * 63 ^ (2 * m) < 2 * ((2 * m)! : ℝ) * 10 ^ (2 * m) := by
    exact_mod_cast factorial_growth m hm
  set B : ℝ := (bernoulli (2 * m) : ℝ) with hB
  set F : ℝ := ((2 * m)! : ℝ) with hF
  have hF0 : 0 < F := by positivity
  have h1 : (1 : ℝ) ≤ (-1 : ℝ) ^ (m + 1) * 2 ^ (2 * m - 1) * π ^ (2 * m) * B / F := by
    have := le_hasSum hs 1 (fun j _ => by positivity)
    simp only [Nat.cast_one, one_pow, div_one] at this
    exact this
  have h2 : F ≤ 2 ^ (2 * m - 1) * π ^ (2 * m) * |B| := by
    have habs : |(-1 : ℝ) ^ (m + 1) * 2 ^ (2 * m - 1) * π ^ (2 * m) * B / F| =
        2 ^ (2 * m - 1) * π ^ (2 * m) * |B| / F := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hF0,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * m - 1)),
        abs_of_pos (by positivity : (0 : ℝ) < π ^ (2 * m))]
    have := h1.trans (le_abs_self _)
    rw [habs, le_div_iff₀ hF0, one_mul] at this
    exact this
  have hpi : π ^ (2 * m) ≤ (63 / 20 : ℝ) ^ (2 * m) := by
    have := Real.pi_lt_d2
    exact pow_le_pow_left₀ Real.pi_pos.le (by norm_num at this ⊢; linarith) _
  have h2m : (2 : ℝ) ^ (2 * m - 1) * 2 = 2 ^ (2 * m) := by
    rw [← pow_succ]
    congr 1
    omega
  by_contra hcon
  have hcon' : |B| ≤ 2 * m := not_lt.mp hcon
  have h3 : F ≤ 2 ^ (2 * m - 1) * (63 / 20 : ℝ) ^ (2 * m) * (2 * m) := by
    calc F ≤ 2 ^ (2 * m - 1) * π ^ (2 * m) * |B| := h2
      _ ≤ 2 ^ (2 * m - 1) * (63 / 20) ^ (2 * m) * (2 * m) := by gcongr
  have h4 : (2 : ℝ) ^ (2 * m - 1) * (63 / 20 : ℝ) ^ (2 * m) * 10 ^ (2 * m) * 2 = 63 ^ (2 * m) := by
    calc (2 : ℝ) ^ (2 * m - 1) * (63 / 20 : ℝ) ^ (2 * m) * 10 ^ (2 * m) * 2
        = ((2 : ℝ) ^ (2 * m - 1) * 2) * (63 / 20 : ℝ) ^ (2 * m) * 10 ^ (2 * m) := by ring
      _ = (2 * (63 / 20) * 10 : ℝ) ^ (2 * m) := by rw [h2m, mul_pow, mul_pow]
      _ = 63 ^ (2 * m) := by norm_num
  have h5 : F * (10 ^ (2 * m) * 2) ≤
      (2 ^ (2 * m - 1) * (63 / 20 : ℝ) ^ (2 * m) * (2 * m)) * (10 ^ (2 * m) * 2) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h6 : (2 ^ (2 * m - 1) * (63 / 20 : ℝ) ^ (2 * m) * (2 * m)) * (10 ^ (2 * m) * 2) =
      2 * m * 63 ^ (2 * m) := by
    rw [← h4]
    ring
  linarith

/-- For even `k ≥ 18`, `|ζ(1 − k)| = |B_k|/k > 1`. -/
theorem one_lt_abs_zetaNeg {k : ℕ} (hk : 18 ≤ k) (he : Even k) : 1 < |zetaNeg k| := by
  obtain ⟨m, rfl⟩ := he
  have h := abs_bernoulli_gt (m := m) (by omega)
  rw [show m + m = 2 * m by ring]
  have hpos : (0 : ℚ) < 2 * m := by
    have : (9 : ℚ) ≤ m := by exact_mod_cast (show 9 ≤ m by omega)
    linarith
  have h' : (2 * m : ℚ) < |bernoulli (2 * m)| := by exact_mod_cast h
  rw [zetaNeg, neg_div, abs_neg, abs_div, Nat.cast_mul, Nat.cast_ofNat, abs_of_pos hpos, lt_div_iff₀ hpos,
    one_mul]
  exact h'

/-- A rational number with numerator `±1` has absolute value at most `1`. -/
theorem abs_le_one_of_natAbs_num {q : ℚ} (h : q.num.natAbs = 1) : |q| ≤ 1 := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hq : |q| = 1 / q.den := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, h]
    simp
  rw [hq, div_le_one (by linarith)]
  exact hd

/-- The numerator is `±1` exactly when the number is the reciprocal of an integer (for `q ≠ 0`). -/
theorem natAbs_num_eq_one_iff {q : ℚ} (hq : q ≠ 0) : q.num.natAbs = 1 ↔ ∃ n : ℤ, q = 1 / n := by
  constructor
  · intro h
    rcases Int.natAbs_eq q.num with hn | hn
    · refine ⟨q.den, ?_⟩
      conv_lhs => rw [← Rat.num_div_den q]
      rw [hn, h]
      simp
    · refine ⟨-q.den, ?_⟩
      conv_lhs => rw [← Rat.num_div_den q]
      rw [hn, h]
      push_cast
      rw [neg_div, div_neg]
  · rintro ⟨n, rfl⟩
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hq
    rw [one_div, Rat.inv_intCast_num, Int.natAbs_sign_of_ne_zero hn]

/-- `ζ(1 − k) ≠ 0` for even `k ≥ 2`. -/
theorem zetaNeg_ne_zero {k : ℕ} (hk : 2 ≤ k) (he : Even k) : zetaNeg k ≠ 0 := by
  rcases le_or_gt k 100 with hK | hK
  · rw [zetaNeg_eq_zetaT hk hK]
    exact zetaT_ne_zero k hK hk (Nat.even_iff.mp he)
  · intro h0
    have := one_lt_abs_zetaNeg (by omega) he
    rw [h0, abs_zero] at this
    norm_num at this

/-- **The regular rungs, at every weight.** For every even `k ≥ 2`, the numerator of `ζ(1 − k) = −B_k/k` is `±1`
exactly for `k ∈ {2, 4, 6, 8, 10, 14}`: the table to `k = 100`, and `|ζ(1 − k)| > 1` from `k = 18` on. -/
theorem zetaNeg_num_natAbs_eq_one_iff {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    (zetaNeg k).num.natAbs = 1 ↔ k ∈ ({2, 4, 6, 8, 10, 14} : Finset ℕ) := by
  rcases le_or_gt k 100 with hK | hK
  · exact ladder_regular hk hK he
  · have h1 := one_lt_abs_zetaNeg (by omega) he
    have h2 : (zetaNeg k).num.natAbs ≠ 1 := fun h => absurd (abs_le_one_of_natAbs_num h) (not_le.mpr h1)
    simp only [h2, false_iff, Finset.mem_insert, Finset.mem_singleton]
    omega

/-- **`ζ(1 − k) = −1/12` only at `k = 2` and `k = 14`** (even `k ≥ 2`): the old notes' "`−12` keeps reappearing"
happens once. -/
theorem zetaNeg_eq_neg_twelfth_iff {k : ℕ} (hk : 2 ≤ k) (he : Even k) : zetaNeg k = -1 / 12 ↔ k = 2 ∨ k = 14 := by
  rcases le_or_gt k 100 with hK | hK
  · rw [zetaNeg_eq_zetaT hk hK]
    have : ∀ k, k ≤ 100 → 2 ≤ k → k % 2 = 0 → (zetaT k = -1 / 12 ↔ k = 2 ∨ k = 14) := by decide +kernel
    exact this k hK hk (Nat.even_iff.mp he)
  · have h1 := one_lt_abs_zetaNeg (by omega) he
    constructor
    · intro h
      rw [h] at h1
      norm_num [abs_div] at h1
    · omega

/-! ## 4. The cusp-form side: Mathlib's dimension formula -/

/-- **`dim S_k(SL₂(ℤ)) = ⌊k/12⌋ − [k ≡ 2 mod 12]`** for every even `k` (natural subtraction: at `k = 2` it is `0`),
from Mathlib's `ModularForm.dimension_level_one` and `CuspForm.discriminantEquiv` (`S_k ≅ M_{k−12}`). -/
theorem rank_cuspForm {k : ℕ} (he : Even k) :
    Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = ((k / 12 - if k % 12 = 2 then 1 else 0 : ℕ) : Cardinal) := by
  rcases lt_or_ge k 12 with hk | hk
  · rw [CuspForm.rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hk), Nat.div_eq_of_lt hk]
    simp
  · obtain ⟨r, hr⟩ := he
    rw [CuspForm.discriminantEquiv.rank_eq, show ((k : ℤ) - 12) = ((k - 12 : ℕ) : ℤ) by omega,
      ModularForm.dimension_level_one (k - 12) ⟨r - 6, by omega⟩]
    have key : (if k - 12 ≡ 2 [MOD 12] then (k - 12) / 12 else (k - 12) / 12 + 1) =
        k / 12 - (if k % 12 = 2 then 1 else 0) := by
      by_cases h1 : k - 12 ≡ 2 [MOD 12] <;> by_cases h2 : k % 12 = 2
      · have h1' : (k - 12) % 12 = 2 % 12 := h1
        rw [if_pos h1, if_pos h2]; omega
      · have h1' : (k - 12) % 12 = 2 % 12 := h1
        rw [if_pos h1, if_neg h2]; omega
      · have h1' : ¬ (k - 12) % 12 = 2 % 12 := h1
        rw [if_neg h1, if_pos h2]; omega
      · have h1' : ¬ (k - 12) % 12 = 2 % 12 := h1
        rw [if_neg h1, if_neg h2]; omega
    rw [key]

/-- **The weights with no cusp form for `SL₂(ℤ)` are exactly `2, 4, 6, 8, 10, 14`** (even `k ≥ 2`). -/
theorem rank_cuspForm_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 0 ↔ k ∈ ({2, 4, 6, 8, 10, 14} : Finset ℕ) := by
  rw [rank_cuspForm he, Nat.cast_eq_zero]
  obtain ⟨r, rfl⟩ := he
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

/-- **The regular rungs are the weights with no cusp form.** For every even `k ≥ 2`: the numerator of
`ζ(1 − k) = −B_k/k` is `±1` if and only if `S_k(SL₂(ℤ)) = 0`. -/
theorem regular_iff_no_cuspForm {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    (zetaNeg k).num.natAbs = 1 ↔ Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 0 := by
  rw [zetaNeg_num_natAbs_eq_one_iff hk he, rank_cuspForm_eq_zero_iff hk he]

/-- **The same with Mathlib's `riemannZeta`**: for every even `k ≥ 2`, `ζ(1 − k)` is the reciprocal of an integer if
and only if there is no nonzero cusp form of weight `k` for `SL₂(ℤ)`, that is iff `k ∈ {2, 4, 6, 8, 10, 14}`. -/
theorem riemannZeta_inv_int_iff_no_cuspForm {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    ((∃ n : ℤ, riemannZeta (1 - k) = 1 / n) ↔ Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 0) ∧
      ((∃ n : ℤ, riemannZeta (1 - k) = 1 / n) ↔ k ∈ ({2, 4, 6, 8, 10, 14} : Finset ℕ)) := by
  have key : (∃ n : ℤ, riemannZeta (1 - k) = 1 / n) ↔ (zetaNeg k).num.natAbs = 1 := by
    rw [natAbs_num_eq_one_iff (zetaNeg_ne_zero hk he), riemannZeta_one_sub_nat hk]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by exact_mod_cast hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [hn]; push_cast; rfl⟩
  rw [key]
  exact ⟨regular_iff_no_cuspForm hk he, zetaNeg_num_natAbs_eq_one_iff hk he⟩

/-! ## 5. The breaks of weights 12 to 22 are the tree's cusp forms -/

/-- A cusp form with `q¹` coefficient `1` is not zero. -/
theorem cuspForm_ne_zero_of_coeff_one {k : ℤ} (f : CuspForm 𝒮ℒ k) (h : (qExpansion 1 f).coeff 1 = 1) : f ≠ 0 := by
  rintro rfl
  rw [show (⇑(0 : CuspForm 𝒮ℒ k) : ℍ → ℂ) = 0 from rfl, qExpansion_zero] at h
  simp at h

/-- **A cusp form exists at each break of weight 12 to 22**: `Δ`, `E₄Δ`, `E₆Δ`, `E₄²Δ`, `E₄E₆Δ` (`RH.LeechLock`,
`RH.Rank24Ladder`) are nonzero, and each space has dimension 1 (Mathlib's formula); at 24 the dimension is 2. -/
theorem breaks_cuspForms :
    CuspForm.discriminant ≠ 0 ∧ f16 ≠ 0 ∧ f18 ≠ 0 ∧ f20 ≠ 0 ∧ f22 ≠ 0 ∧
      Module.rank ℂ (CuspForm 𝒮ℒ 12) = 1 ∧ Module.rank ℂ (CuspForm 𝒮ℒ 16) = 1 ∧
      Module.rank ℂ (CuspForm 𝒮ℒ 18) = 1 ∧ Module.rank ℂ (CuspForm 𝒮ℒ 20) = 1 ∧
      Module.rank ℂ (CuspForm 𝒮ℒ 22) = 1 ∧ Module.rank ℂ (CuspForm 𝒮ℒ 24) = 2 := by
  refine ⟨cuspForm_ne_zero_of_coeff_one _ RH.LeechLock.tau_one,
    cuspForm_ne_zero_of_coeff_one _ RH.LeechLock.f16_coeff_one,
    cuspForm_ne_zero_of_coeff_one _ RH.Rank24Ladder.f18_coeff_one,
    cuspForm_ne_zero_of_coeff_one _ RH.Rank24Ladder.f20_coeff_one,
    cuspForm_ne_zero_of_coeff_one _ RH.Rank24Ladder.f22_coeff_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using rank_cuspForm (k := 12) ⟨6, rfl⟩
  · simpa using rank_cuspForm (k := 16) ⟨8, rfl⟩
  · simpa using rank_cuspForm (k := 18) ⟨9, rfl⟩
  · simpa using rank_cuspForm (k := 20) ⟨10, rfl⟩
  · simpa using rank_cuspForm (k := 22) ⟨11, rfl⟩
  · simpa using rank_cuspForm (k := 24) ⟨12, rfl⟩

/-- **Each break of weight 12 to 22 is an Eisenstein congruence at `p = 2` for the tree's cusp form**: the numerator
`N_k` of `ζ(1 − k)` divides `1 + 2^{k−1} − a_k(2)` (`a_k(2) = τ(2), 216, −528, 456, −288`;
`RH.Rank24Ladder.gaps_two_factor`). -/
theorem breaks_eisenstein_two :
    (zetaNeg 12).num = 691 ∧ 1 + (2 : ℂ) ^ 11 - tau 2 = 3 * 691 ∧
      (zetaNeg 16).num = 3617 ∧ 1 + (2 : ℂ) ^ 15 - (qExpansion 1 f16).coeff 2 = 9 * 3617 ∧
      (zetaNeg 18).num = -43867 ∧ 1 + (2 : ℂ) ^ 17 - (qExpansion 1 f18).coeff 2 = 3 * 43867 ∧
      (zetaNeg 20).num = 174611 ∧ 1 + (2 : ℂ) ^ 19 - (qExpansion 1 f20).coeff 2 = 3 * 174611 ∧
      (zetaNeg 22).num = -77683 ∧ 1 + (2 : ℂ) ^ 21 - (qExpansion 1 f22).coeff 2 = 27 * 77683 := by
  obtain ⟨h12, h16, h18, h20, h22, -⟩ := breaks_primes
  refine ⟨h12, ?_, h16, ?_, h18, ?_, by rw [h20]; norm_num, ?_, by rw [h22]; norm_num, ?_⟩
  · rw [RH.LeechLock.tau_two]; norm_num
  · rw [RH.Rank24Ladder.f16_coeff_two]; norm_num
  · rw [RH.Rank24Ladder.f18_coeff_two]; norm_num
  · rw [RH.Rank24Ladder.f20_coeff_two]; norm_num
  · rw [RH.Rank24Ladder.f22_coeff_two]; norm_num

/-- **The rank-24 Siegel mass numerator is the ladder's breaks below 24, with 691 twice**:
`131·283·593·617·691²·3617·43867 = 691 · N₁₂ N₁₆ N₁₈ N₂₀ N₂₂`, `N_k` the numerator of `ζ(1 − k)`. -/
theorem siegelMass_24_num_eq_breaks :
    (RH.Rank24Ladder.siegelMass 24).num =
      691 * ((zetaNeg 12).num * (zetaNeg 16).num * (zetaNeg 18).num * (zetaNeg 20).num * (zetaNeg 22).num) := by
  obtain ⟨h12, h16, h18, h20, h22, -⟩ := breaks_primes
  rw [RH.Rank24Ladder.siegelMass_24_num_den.1, h12, h16, h18, h20, h22]
  norm_num

/-! ## 6. The readings: 240, 196560, the "matter prime 11", and 7 and 13 -/

/-- **`2/ζ(1 − k)` is `E_k`'s constant**: `(E_k)ₙ = (2/ζ(1 − k)) σ_{k−1}(n)` for `n ≥ 1` (Mathlib's normalised `E_k`,
even `k ≥ 4`). -/
theorem E_coeff_eq_zeta {k : ℕ} (hk : 3 ≤ k) (he : Even k) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (ModularForm.E hk)).coeff n = 2 / riemannZeta (1 - k) * σ (k - 1) n := by
  rw [EisensteinSeries.E_qExpansion_coeff hk he, if_neg hn, riemannZeta_one_sub_nat (by omega), zetaNeg]
  congr 1
  push_cast
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rcases eq_or_ne (bernoulli k : ℂ) 0 with hb | hb
  · simp [hb]
  · field_simp

/-- `RH.LeechLock.lockConst k = −2k/B_k` is `2/ζ(1 − k)`, as its docstring reads. -/
theorem lockConst_eq_two_div_zeta {k : ℕ} (hk : 2 ≤ k) : RH.LeechLock.lockConst k = 2 / riemannZeta (1 - k) := by
  rw [RH.LeechLock.lockConst, riemannZeta_one_sub_nat hk, zetaNeg]
  push_cast
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rcases eq_or_ne (bernoulli k : ℂ) 0 with hb | hb
  · simp [hb]
  · field_simp

/-- **`240 = 2/ζ(−3)` is the `E₄` coefficient; it equals `1/ζ(−7)` only because `B₈ = B₄`.** The weight-8 Eisenstein
series has `q¹` coefficient `2/ζ(−7) = 480` (`E₈ = E₄²`, the `E₈` lattice's theta series squared). -/
theorem two_forty :
    (qExpansion 1 E₄).coeff 1 = 240 ∧ (qExpansion 1 E₄).coeff 1 = 2 / riemannZeta (-3) ∧
      riemannZeta (-3) = 1 / 120 ∧ riemannZeta (-7) = 1 / 240 ∧ 1 / riemannZeta (-7) = 240 ∧
      bernoulli 8 = bernoulli 4 ∧ riemannZeta (-7) = riemannZeta (-3) / 2 ∧
      (qExpansion 1 (ModularForm.E (k := 8) (by norm_num))).coeff 1 = 2 / riemannZeta (-7) ∧
      (qExpansion 1 (ModularForm.E (k := 8) (by norm_num))).coeff 1 = 480 := by
  obtain ⟨-, h3, -, h7, -⟩ := riemannZeta_neg_odd_values
  have hE4 : (qExpansion 1 E₄).coeff 1 = 2 / riemannZeta (-3) := by
    have := E_coeff_eq_zeta (k := 4) (by norm_num) ⟨2, rfl⟩ one_ne_zero
    rw [show (1 : ℂ) - ((4 : ℕ) : ℂ) = -3 by norm_num] at this
    simpa [ArithmeticFunction.sigma_apply] using this
  have hE8 : (qExpansion 1 (ModularForm.E (k := 8) (by norm_num))).coeff 1 = 2 / riemannZeta (-7) := by
    have := E_coeff_eq_zeta (k := 8) (by norm_num) ⟨4, rfl⟩ one_ne_zero
    rw [show (1 : ℂ) - ((8 : ℕ) : ℂ) = -7 by norm_num] at this
    simpa [ArithmeticFunction.sigma_apply] using this
  have hb : bernoulli 8 = bernoulli 4 := by
    rw [bernoulli_eq_bT (by norm_num) (by norm_num), bernoulli_eq_bT (by norm_num) (by norm_num)]
    decide +kernel
  refine ⟨RH.Rank24Ladder.E4_coeff_one, hE4, h3, h7, by rw [h7]; norm_num, hb, by rw [h3, h7]; norm_num, hE8,
    by rw [hE8, h7]; norm_num⟩

/-- **`196560 = (65520/691)(1 + 2¹¹ − τ(2)) = 3 · 65520`**: the Leech lattice's `q²` coefficient is `2/ζ(−11)` times
the weight-12 Eisenstein factor at 2, `2073 = 3·691`. `65520 = 24 · 2730` with `2730` the denominator of `B₁₂`, so
`196560 = 72 · 2730 = 2⁴·3³·5·7·13`: its primes are exactly those of `2730` (the old `240·7·9·13` is the same
number). -/
theorem leech_two_ladder :
    (qExpansion 1 ThetaLeech).coeff 2 = 196560 ∧
      (qExpansion 1 ThetaLeech).coeff 2 = 2 / riemannZeta (-11) * (1 + 2 ^ 11 - tau 2) ∧
      2 / riemannZeta (-11) = 65520 / 691 ∧ 1 + (2 : ℂ) ^ 11 - tau 2 = 3 * 691 ∧
      (196560 : ℕ) = 3 * 65520 ∧ (65520 : ℕ) = 24 * 2730 ∧ (196560 : ℕ) = 72 * 2730 ∧
      (196560 : ℕ) = 2 ^ 4 * 3 ^ 3 * 5 * 7 * 13 ∧ (196560 : ℕ) = 240 * 7 * 9 * 13 ∧
      Nat.primeFactors 196560 = Nat.primeFactors 2730 := by
  obtain ⟨-, h2, -⟩ := RH.LeechLock.leech_coeff_thermo47
  obtain ⟨-, -, -, -, -, h11, -⟩ := riemannZeta_neg_odd_values
  have hz : 2 / riemannZeta (-11) = 65520 / 691 := by rw [h11]; norm_num
  refine ⟨h2, ?_, hz, by rw [RH.LeechLock.tau_two]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  · rw [h2, hz, RH.LeechLock.tau_two]; norm_num
  · rw [show (196560 : ℕ) = [2, 2, 2, 2, 3, 3, 3, 5, 7, 13].prod by norm_num,
      show (2730 : ℕ) = [2, 3, 5, 7, 13].prod by norm_num, primeFactors_prod _ (by norm_num),
      primeFactors_prod _ (by norm_num)]
    decide

/-- **The "matter prime 11" is `12 − 1`**, the weight of `Δ` minus one: the exponent in `E₁₂`'s coefficients
`(2/ζ(−11)) σ₁₁(n)` and so in Ramanujan's `691 ∣ 1 + p¹¹ − τ(p)`. The same exponent `k − 1` at the next breaks is
`15, 17, 19, 21`, and `15`, `21` are not prime: the primality of 11 plays no part. -/
theorem eleven_eq_weight_sub_one :
    (∀ n : ℕ, n ≠ 0 → (qExpansion 1 E12).coeff n = 2 / riemannZeta (-11) * σ (12 - 1) n) ∧ 12 - 1 = 11 ∧
      ¬ Nat.Prime (16 - 1) ∧ ¬ Nat.Prime (22 - 1) := by
  refine ⟨fun n hn => ?_, rfl, by norm_num, by norm_num⟩
  have := E_coeff_eq_zeta (k := 12) (by norm_num) ⟨6, rfl⟩ hn
  rwa [show (1 : ℂ) - ((12 : ℕ) : ℂ) = -11 by norm_num] at this

/-- **`7` and `13` are the von Staudt–Clausen primes of `B₁₂`**: the denominator of `B₁₂` is `2730 = 2·3·5·7·13`, and
the primes `p` with `p − 1 ∣ 12` are exactly `2, 3, 5, 7, 13`. -/
theorem vonStaudt_twelve :
    (bernoulli 12).den = 2730 ∧ (2730 : ℕ) = 2 * 3 * 5 * 7 * 13 ∧
      Nat.primeFactors (bernoulli 12).den = {2, 3, 5, 7, 13} ∧
      (∀ p : ℕ, p.Prime → (p - 1 ∣ 12 ↔ p ∈ ({2, 3, 5, 7, 13} : Finset ℕ))) ∧
      bernoulli 12 + (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 13) = 1 := by
  have hb : bernoulli 12 = -691 / 2730 := RH.LeechLock.bernoulli_twelve
  have hden : (bernoulli 12).den = 2730 := by rw [hb]; decide +kernel
  refine ⟨hden, by norm_num, ?_, fun p hp => ?_, by rw [hb]; norm_num⟩
  · rw [hden, show (2730 : ℕ) = [2, 3, 5, 7, 13].prod by norm_num, primeFactors_prod _ (by norm_num)]
    decide
  · constructor
    · intro h
      have h12 : p - 1 ≤ 12 := Nat.le_of_dvd (by norm_num) h
      have h2 := hp.two_le
      have h13 : p ≤ 13 := by omega
      interval_cases p <;> first | decide | (revert hp; norm_num; done) | (revert h; norm_num)
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **Von Staudt–Clausen on the ladder**: for every even `k` with `2 ≤ k ≤ 100` the denominator of `B_k` is the
product of the primes `p` with `p − 1 ∣ k` (Mathlib proves the integrality form, `Bernoulli.vonStaudt_clausen`; here
each denominator is checked). -/
theorem den_ladder {k : ℕ} (hk : 2 ≤ k) (hK : k ≤ 100) (he : Even k) :
    (bernoulli k).den = ∏ p ∈ (range (k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ k), p := by
  rw [bernoulli_eq_bT (by omega) hK]
  have : ∀ k, k ≤ 100 → 2 ≤ k → k % 2 = 0 →
      (bT k).den = ∏ p ∈ (range (k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ k), p := by
    decide +kernel
  exact this k hK hk (Nat.even_iff.mp he)

end RH.ZetaLadder
