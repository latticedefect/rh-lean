import RHClose.CertifiedLog
import RiemannHypothesis.LevyEnergy

/-!
# Brick 4 (μ): `∑ₙ termK n 45` to eleven digits

`termK n 45 = 32400/d(n)`, `d(n) = (4n+1)((4n+1)² + 8100)` (`termK45_eq`). Head `n < 2000`: integer floors
`⌊32400·10²⁵/d(n)⌋` summed by the kernel (`headNat_2000`, `decide +kernel`) bracket the real head within
`2000·10⁻²⁵` (`head_bounds`). Tail `n ≥ 2000`: with `F(t) = ½ log(1 + (45/2)²/(t+¼)²)`,
`termK n 45 ≤ F(n−½) − F(n+½)` and `F(n) − F(n+1) ≤ (termK n 45 + termK (n+1) 45)/2` (`upper_step`, `lower_step`:
one artanh term, then a rational function of `k = n − 2000` with positive coefficients, sympy-generated), so
`F(2000) + termK 2000 45 / 2 ≤ tail ≤ F(1999.5)`. Result (`termK45_tsum_bounds`):
`7.340948264668 ≤ ∑' n, termK n 45 ≤ 7.340948264681`. Independent check (not in the kernel):
`Re ψ(¼ + 22.5i) − ψ(¼) = 7.340948264676305195…` (mpmath, 50 digits).
-/

set_option maxRecDepth 100000

namespace RHClose.CertifiedTermK45

open Real Filter Topology Finset RHClose.CertifiedLog RiemannHypothesis.LevyEnergy

def dNat (n : ℕ) : ℕ := (4 * n + 1) * ((4 * n + 1) ^ 2 + 8100)

theorem dNat_pos (n : ℕ) : 0 < dNat n := by unfold dNat; positivity

theorem termK45_eq (n : ℕ) : termK n 45 = 32400 / (dNat n : ℝ) := by
  unfold termK dNat
  have h1 : (n : ℝ) + 1 / 4 ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1 / 4) ^ 2 + (45 / 2) ^ 2 ≠ 0 := by positivity
  have h3 : (4 * (n : ℝ) + 1) * ((4 * (n : ℝ) + 1) ^ 2 + 8100) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-! ## The head, by the kernel -/

def scale : ℕ := 10 ^ 25

def headTerm (n : ℕ) : ℕ := 32400 * scale / dNat n

def headNat (N : ℕ) : ℕ := ((List.range N).map headTerm).sum

theorem headNat_succ (N : ℕ) : headNat (N + 1) = headNat N + headTerm N := by
  simp [headNat, List.range_succ, List.map_append, List.sum_append]

theorem headNat_eq_sum (N : ℕ) : (headNat N : ℝ) = ∑ n ∈ range N, (headTerm n : ℝ) := by
  induction N with
  | zero => simp [headNat]
  | succ N ih => rw [headNat_succ, Finset.sum_range_succ]; push_cast; rw [ih]

theorem scale_pos : (0 : ℝ) < scale := by unfold scale; positivity

theorem headTerm_le (n : ℕ) : (headTerm n : ℝ) / scale ≤ termK n 45 := by
  rw [termK45_eq]
  have hd : (0 : ℝ) < dNat n := by exact_mod_cast dNat_pos n
  have h' : (headTerm n : ℝ) * dNat n ≤ 32400 * scale := by
    unfold headTerm; exact_mod_cast Nat.div_mul_le_self (32400 * scale) (dNat n)
  rw [div_le_div_iff₀ scale_pos hd]; nlinarith

theorem termK_le_headTerm_succ (n : ℕ) : termK n 45 ≤ ((headTerm n : ℝ) + 1) / scale := by
  rw [termK45_eq]
  have hd : (0 : ℝ) < dNat n := by exact_mod_cast dNat_pos n
  have h' : (32400 * scale : ℝ) < (headTerm n : ℝ) * dNat n + dNat n := by
    unfold headTerm; exact_mod_cast Nat.lt_div_mul_add (dNat_pos n)
  rw [div_le_div_iff₀ hd scale_pos]; nlinarith

theorem head_bounds (N : ℕ) :
    (headNat N : ℝ) / scale ≤ ∑ n ∈ range N, termK n 45 ∧
      ∑ n ∈ range N, termK n 45 ≤ ((headNat N : ℝ) + N) / scale := by
  rw [headNat_eq_sum]
  constructor
  · rw [Finset.sum_div]; exact Finset.sum_le_sum fun n _ => headTerm_le n
  · calc ∑ n ∈ range N, termK n 45 ≤ ∑ n ∈ range N, ((headTerm n : ℝ) + 1) / scale :=
          Finset.sum_le_sum fun n _ => termK_le_headTerm_succ n
      _ = ((∑ n ∈ range N, (headTerm n : ℝ)) + N) / scale := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]; simp

theorem headNat_2000 : headNat 2000 = 73408849716131634962785689 := by decide +kernel

/-! ## The tail, by telescoping -/

noncomputable def Fq (t : ℝ) : ℝ := 1 / 2 * Real.log (1 + (2025 / 4) / (t + 1 / 4) ^ 2)

theorem Fq_nonneg (t : ℝ) : 0 ≤ Fq t := by
  unfold Fq
  have : (1 : ℝ) ≤ 1 + (2025 / 4) / (t + 1 / 4) ^ 2 := by
    have : (0 : ℝ) ≤ (2025 / 4) / (t + 1 / 4) ^ 2 := by positivity
    linarith
  have := Real.log_nonneg this
  positivity

/-- `F(a) − F(b)` as half a log of the ratio. -/
theorem Fq_sub (a b : ℝ) : Fq a - Fq b =
    1 / 2 * Real.log ((1 + (2025 / 4) / (a + 1 / 4) ^ 2) / (1 + (2025 / 4) / (b + 1 / 4) ^ 2)) := by
  unfold Fq
  have h1 : (0 : ℝ) < 1 + (2025 / 4) / (a + 1 / 4) ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + (2025 / 4) / (b + 1 / 4) ^ 2 := by positivity
  rw [Real.log_div h1.ne' h2.ne']; ring

theorem upper_step (k : ℕ) :
    termK (2000 + k) 45 ≤ Fq ((k : ℝ) + 3999 / 2) - Fq ((k : ℝ) + 4001 / 2) := by
  rw [Fq_sub]
  set A : ℝ := (k : ℝ) + 3999 / 2 + 1 / 4 with hA
  set B : ℝ := (k : ℝ) + 4001 / 2 + 1 / 4 with hB
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  set R : ℝ := (1 + (2025 / 4) / A ^ 2) / (1 + (2025 / 4) / B ^ 2) with hR
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ (by positivity), one_mul]
    have hAB : A ^ 2 ≤ B ^ 2 := by rw [hA, hB]; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2025 / 4) (by positivity) hAB
    linarith
  have hL := log_ge_artanh hR1 1
  have hsum : artanhSum ((R - 1) / (R + 1)) 1 = 2 * ((R - 1) / (R + 1)) := by
    simp [artanhSum]
  rw [hsum] at hL
  have hx : (R - 1) / (R + 1) =
      (2025 / 4) * (B ^ 2 - A ^ 2) / ((A ^ 2 + 2025 / 4) * B ^ 2 + (B ^ 2 + 2025 / 4) * A ^ 2) := by
    rw [hR]; field_simp; ring
  have key : termK (2000 + k) 45 ≤
      (2025 / 4) * (B ^ 2 - A ^ 2) / ((A ^ 2 + 2025 / 4) * B ^ 2 + (B ^ 2 + 2025 / 4) * A ^ 2) := by
    rw [termK45_eq]
    have hdiff : (2025 / 4) * (B ^ 2 - A ^ 2) / ((A ^ 2 + 2025 / 4) * B ^ 2 + (B ^ 2 + 2025 / 4) * A ^ 2) -
        32400 / (dNat (2000 + k) : ℝ) = ((8294400 : ℝ) * (k : ℝ) ^ 2 + (33181747200 : ℝ) * (k : ℝ) + (33183794361600 : ℝ)) / ((32768 : ℝ) * (k : ℝ) ^ 7 + (458809344 : ℝ) * (k : ℝ) ^ 6 + (2753233332224 : ℝ) * (k : ℝ) ^ 5 + (9178812723709440 : ℝ) * (k : ℝ) ^ 4 + (18360583549130185088 : ℝ) * (k : ℝ) ^ 3 + (22036515943680851161248 : ℝ) * (k : ℝ) ^ 2 + (14693731813943267264059320 : ℝ) * (k : ℝ) + (4199037282021570587782966818 : ℝ)) := by
      rw [hA, hB]; unfold dNat; push_cast; field_simp; ring
    have : 0 ≤ ((8294400 : ℝ) * (k : ℝ) ^ 2 + (33181747200 : ℝ) * (k : ℝ) + (33183794361600 : ℝ)) / ((32768 : ℝ) * (k : ℝ) ^ 7 + (458809344 : ℝ) * (k : ℝ) ^ 6 + (2753233332224 : ℝ) * (k : ℝ) ^ 5 + (9178812723709440 : ℝ) * (k : ℝ) ^ 4 + (18360583549130185088 : ℝ) * (k : ℝ) ^ 3 + (22036515943680851161248 : ℝ) * (k : ℝ) ^ 2 + (14693731813943267264059320 : ℝ) * (k : ℝ) + (4199037282021570587782966818 : ℝ)) := by positivity
    linarith
  rw [hx] at hL
  linarith

theorem lower_step (k : ℕ) :
    Fq ((k : ℝ) + 2000) - Fq ((k : ℝ) + 2001) ≤
      (termK (2000 + k) 45 + termK (2000 + (k + 1)) 45) / 2 := by
  rw [Fq_sub]
  set A : ℝ := (k : ℝ) + 2000 + 1 / 4 with hA
  set B : ℝ := (k : ℝ) + 2001 + 1 / 4 with hB
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  set R : ℝ := (1 + (2025 / 4) / A ^ 2) / (1 + (2025 / 4) / B ^ 2) with hR
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ (by positivity), one_mul]
    have hAB : A ^ 2 ≤ B ^ 2 := by rw [hA, hB]; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2025 / 4) (by positivity) hAB
    linarith
  have hU := log_le_artanh hR1 1
  have hsum : artanhSum ((R - 1) / (R + 1)) 1 = 2 * ((R - 1) / (R + 1)) := by
    simp [artanhSum]
  rw [hsum] at hU
  set x : ℝ := (R - 1) / (R + 1) with hxdef
  have hx : x = (2025 / 4) * (B ^ 2 - A ^ 2) / ((A ^ 2 + 2025 / 4) * B ^ 2 + (B ^ 2 + 2025 / 4) * A ^ 2) := by
    rw [hxdef, hR]; field_simp; ring
  have hx0 : 0 ≤ x := by rw [hxdef]; exact div_nonneg (by linarith) (by linarith)
  have hR3 : R ≤ 3 := by
    rw [hR, div_le_iff₀ (by positivity)]
    have hA2 : (2025 / 4 : ℝ) / A ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; rw [hA]; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have : (0 : ℝ) ≤ (2025 / 4) / B ^ 2 := by positivity
    nlinarith
  have hxh : x ≤ 1 / 2 := by
    rw [hxdef, div_le_iff₀ (by linarith)]; linarith
  have htail : 2 / (2 * ((1 : ℕ) : ℝ) + 1) * x ^ (2 * 1 + 1) / (1 - x ^ 2) ≤ 8 / 9 * x ^ 3 := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hpos : 0 < 1 - x ^ 2 := by linarith
    rw [div_le_iff₀ hpos]; push_cast; norm_num
    nlinarith [pow_nonneg hx0 3, pow_nonneg hx0 5]
  have key : 1 / 2 * (2 * x + 8 / 9 * x ^ 3) ≤
      (termK (2000 + k) 45 + termK (2000 + (k + 1)) 45) / 2 := by
    rw [termK45_eq, termK45_eq, hx]
    have hdiff : (32400 / (dNat (2000 + k) : ℝ) + 32400 / (dNat (2000 + (k + 1)) : ℝ)) / 2 -
        1 / 2 * (2 * ((2025 / 4) * (B ^ 2 - A ^ 2) / ((A ^ 2 + 2025 / 4) * B ^ 2 + (B ^ 2 + 2025 / 4) * A ^ 2)) +
          8 / 9 * ((2025 / 4) * (B ^ 2 - A ^ 2) / ((A ^ 2 + 2025 / 4) * B ^ 2 + (B ^ 2 + 2025 / 4) * A ^ 2)) ^ 3)
        = ((278313880780800 : ℝ) * (k : ℝ) ^ 13 + (7238874460638412800 : ℝ) * (k : ℝ) ^ 12 + (86899420286268368486400 : ℝ) * (k : ℝ) ^ 11 + (637506550851957996650496000 : ℝ) * (k : ℝ) ^ 10 + (3188766808808712520429731840000 : ℝ) * (k : ℝ) ^ 9 + (11484051320899882915363950900019200 : ℝ) * (k : ℝ) ^ 8 + (30636241059875594775810271121453875200 : ℝ) * (k : ℝ) ^ 7 + (61296948247966924207036971731037821337600 : ℝ) * (k : ℝ) ^ 6 + (91982508589710398210911982641992020262912000 : ℝ) * (k : ℝ) ^ 5 + (102244424758911087945705157211306804764016640000 : ℝ) * (k : ℝ) ^ 4 + (81829194583620798581369814601748333226816307200000 : ℝ) * (k : ℝ) ^ 3 + (44652651597408286815997089971331663535075903488000000 : ℝ) * (k : ℝ) ^ 2 + (14890461864427602920367596274402575254354159466880000000 : ℝ) * (k : ℝ) + (2291810684681553887045359075061197830332450264320800000000 : ℝ)) / ((549755813888 : ℝ) * (k : ℝ) ^ 18 + (19798631003455488 : ℝ) * (k : ℝ) ^ 17 + (336704333663843647488 : ℝ) * (k : ℝ) ^ 16 + (3592889381297318126419968 : ℝ) * (k : ℝ) ^ 15 + (26957109292617225338552844288 : ℝ) * (k : ℝ) ^ 14 + (151018916279414643891148425265152 : ℝ) * (k : ℝ) ^ 13 + (654674225706387131971395693274202112 : ℝ) * (k : ℝ) ^ 12 + (2245494700130275744805969270900955021312 : ℝ) * (k : ℝ) ^ 11 + (6177604644759790657130714041011617484767232 : ℝ) * (k : ℝ) ^ 10 + (13733611974992836084374322349062656992856768512 : ℝ) * (k : ℝ) ^ 9 + (24730690754765324132839223704259171781486717173760 : ℝ) * (k : ℝ) ^ 8 + (35986889171278742988309124018918638075113127857356800 : ℝ) * (k : ℝ) ^ 7 + (42002355961963318480309922818639464339490829268762624000 : ℝ) * (k : ℝ) ^ 6 + (38787866586857855222980334922811807887122160197348106240000 : ℝ) * (k : ℝ) ^ 5 + (27717496336471587918293348974571112263447901701476328678400000 : ℝ) * (k : ℝ) ^ 4 + (14789063071798407856377400202256427190214345440904722578560000000 : ℝ) * (k : ℝ) ^ 3 + (5548321981972041599049284114774961665731765998922473503171490000000 : ℝ) * (k : ℝ) ^ 2 + (1306063361814500515049754978856740534736471184883126087941388675000000 : ℝ) * (k : ℝ) + (145182760777342535410469051558380763466947195137819830230080967578125000 : ℝ)) := by
      rw [hA, hB]; unfold dNat; push_cast; field_simp; ring
    have : 0 ≤ ((278313880780800 : ℝ) * (k : ℝ) ^ 13 + (7238874460638412800 : ℝ) * (k : ℝ) ^ 12 + (86899420286268368486400 : ℝ) * (k : ℝ) ^ 11 + (637506550851957996650496000 : ℝ) * (k : ℝ) ^ 10 + (3188766808808712520429731840000 : ℝ) * (k : ℝ) ^ 9 + (11484051320899882915363950900019200 : ℝ) * (k : ℝ) ^ 8 + (30636241059875594775810271121453875200 : ℝ) * (k : ℝ) ^ 7 + (61296948247966924207036971731037821337600 : ℝ) * (k : ℝ) ^ 6 + (91982508589710398210911982641992020262912000 : ℝ) * (k : ℝ) ^ 5 + (102244424758911087945705157211306804764016640000 : ℝ) * (k : ℝ) ^ 4 + (81829194583620798581369814601748333226816307200000 : ℝ) * (k : ℝ) ^ 3 + (44652651597408286815997089971331663535075903488000000 : ℝ) * (k : ℝ) ^ 2 + (14890461864427602920367596274402575254354159466880000000 : ℝ) * (k : ℝ) + (2291810684681553887045359075061197830332450264320800000000 : ℝ)) / ((549755813888 : ℝ) * (k : ℝ) ^ 18 + (19798631003455488 : ℝ) * (k : ℝ) ^ 17 + (336704333663843647488 : ℝ) * (k : ℝ) ^ 16 + (3592889381297318126419968 : ℝ) * (k : ℝ) ^ 15 + (26957109292617225338552844288 : ℝ) * (k : ℝ) ^ 14 + (151018916279414643891148425265152 : ℝ) * (k : ℝ) ^ 13 + (654674225706387131971395693274202112 : ℝ) * (k : ℝ) ^ 12 + (2245494700130275744805969270900955021312 : ℝ) * (k : ℝ) ^ 11 + (6177604644759790657130714041011617484767232 : ℝ) * (k : ℝ) ^ 10 + (13733611974992836084374322349062656992856768512 : ℝ) * (k : ℝ) ^ 9 + (24730690754765324132839223704259171781486717173760 : ℝ) * (k : ℝ) ^ 8 + (35986889171278742988309124018918638075113127857356800 : ℝ) * (k : ℝ) ^ 7 + (42002355961963318480309922818639464339490829268762624000 : ℝ) * (k : ℝ) ^ 6 + (38787866586857855222980334922811807887122160197348106240000 : ℝ) * (k : ℝ) ^ 5 + (27717496336471587918293348974571112263447901701476328678400000 : ℝ) * (k : ℝ) ^ 4 + (14789063071798407856377400202256427190214345440904722578560000000 : ℝ) * (k : ℝ) ^ 3 + (5548321981972041599049284114774961665731765998922473503171490000000 : ℝ) * (k : ℝ) ^ 2 + (1306063361814500515049754978856740534736471184883126087941388675000000 : ℝ) * (k : ℝ) + (145182760777342535410469051558380763466947195137819830230080967578125000 : ℝ)) := by positivity
    linarith
  linarith

theorem summable_tail : Summable (fun k : ℕ => termK (k + 2000) 45) :=
  (summable_nat_add_iff 2000).mpr (summable_termK 45)

theorem tail_le : ∑' k : ℕ, termK (k + 2000) 45 ≤ Fq (3999 / 2) := by
  refine tsum_le_of_sum_range_le (fun k => termK_nonneg _ _) (fun K => ?_)
  have hstep : ∀ k : ℕ, termK (k + 2000) 45 ≤
      Fq ((k : ℝ) + 3999 / 2) - Fq (((k + 1 : ℕ) : ℝ) + 3999 / 2) := by
    intro k
    have h := upper_step k
    rw [add_comm 2000 k] at h
    have e : (((k + 1 : ℕ) : ℝ) + 3999 / 2) = (k : ℝ) + 4001 / 2 := by push_cast; ring
    rw [e]; exact h
  calc ∑ k ∈ range K, termK (k + 2000) 45
      ≤ ∑ k ∈ range K, (Fq ((k : ℝ) + 3999 / 2) - Fq (((k + 1 : ℕ) : ℝ) + 3999 / 2)) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = Fq (((0 : ℕ) : ℝ) + 3999 / 2) - Fq (((K : ℕ) : ℝ) + 3999 / 2) :=
        Finset.sum_range_sub' (fun k : ℕ => Fq ((k : ℝ) + 3999 / 2)) K
    _ ≤ Fq (3999 / 2) := by
        have := Fq_nonneg (((K : ℕ) : ℝ) + 3999 / 2); simp at this ⊢; linarith

theorem tendsto_Fq : Tendsto (fun K : ℕ => Fq ((K : ℝ) + 2000)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℕ => (K : ℝ) + 2000 + 1 / 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun K : ℕ => (2025 / 4 : ℝ) / ((K : ℝ) + 2000 + 1 / 4) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp h1)
  have h3 : Tendsto (fun K : ℕ => Real.log (1 + (2025 / 4) / ((K : ℝ) + 2000 + 1 / 4) ^ 2)) atTop
      (𝓝 (Real.log (1 + 0))) :=
    ((Real.continuousAt_log (by norm_num)).tendsto).comp (tendsto_const_nhds.add h2)
  rw [add_zero, Real.log_one] at h3
  have := h3.const_mul (1 / 2 : ℝ)
  rw [mul_zero] at this
  exact this.congr fun K => by unfold Fq; ring_nf

theorem le_tail : Fq 2000 + termK 2000 45 / 2 ≤ ∑' k : ℕ, termK (k + 2000) 45 := by
  set f : ℕ → ℝ := fun k => termK (k + 2000) 45 with hf
  have hstep : ∀ k : ℕ, Fq ((k : ℝ) + 2000) - Fq (((k + 1 : ℕ) : ℝ) + 2000) ≤ (f k + f (k + 1)) / 2 := by
    intro k
    have h := lower_step k
    rw [add_comm 2000 k, show 2000 + (k + 1) = (k + 1) + 2000 by ring] at h
    have e : (((k + 1 : ℕ) : ℝ) + 2000) = (k : ℝ) + 2001 := by push_cast; ring
    rw [e]; exact h
  have hK : ∀ K : ℕ, Fq 2000 + f 0 / 2 ≤ ∑ k ∈ range K, f k + f K / 2 + Fq ((K : ℝ) + 2000) := by
    intro K
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
    rw [Finset.sum_range_sub' (fun k : ℕ => Fq ((k : ℝ) + 2000)) K] at hsum
    have e1 := Finset.sum_range_succ' f K
    have e2 := Finset.sum_range_succ f K
    have hs1 : ∑ k ∈ range K, f (k + 1) = ∑ k ∈ range K, f k + f K - f 0 := by linarith
    have hshift : ∑ k ∈ range K, (f k + f (k + 1)) / 2 =
        (∑ k ∈ range K, f k) + (f K - f 0) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hs1]; ring
    rw [hshift] at hsum
    simp only [Nat.cast_zero, zero_add] at hsum
    linarith
  have hlim : Tendsto (fun K : ℕ => ∑ k ∈ range K, f k + f K / 2 + Fq ((K : ℝ) + 2000)) atTop
      (𝓝 (∑' k, f k + 0 / 2 + 0)) :=
    ((summable_tail.hasSum.tendsto_sum_nat.add
      ((summable_tail.tendsto_atTop_zero).div_const 2)).add tendsto_Fq)
  rw [zero_div, add_zero, add_zero] at hlim
  have := ge_of_tendsto hlim (Eventually.of_forall hK)
  simpa [hf] using this

/-- **`∑ₙ termK n 45` to eleven digits, kernel-checked.** -/
theorem termK45_tsum_bounds :
    (7340948264668 / 10 ^ 12 : ℝ) ≤ ∑' n : ℕ, termK n 45 ∧
      ∑' n : ℕ, termK n 45 ≤ (7340948264681 / 10 ^ 12 : ℝ) := by
  rw [← (summable_termK 45).sum_add_tsum_nat_add 2000]
  obtain ⟨hh1, hh2⟩ := head_bounds 2000
  rw [headNat_2000] at hh1 hh2
  have ht1 := tail_le
  have ht2 := le_tail
  have hk2000 := termK45_eq 2000
  -- enclose F(3999/2) from above and F(2000) from below
  have hU := log_le_artanh (r := 1 + (2025 / 4) / ((3999 / 2 : ℝ) + 1 / 4) ^ 2)
    (by have : (0 : ℝ) ≤ (2025 / 4) / ((3999 / 2 : ℝ) + 1 / 4) ^ 2 := by positivity
        linarith) 2
  have hL := log_ge_artanh (r := 1 + (2025 / 4) / ((2000 : ℝ) + 1 / 4) ^ 2)
    (by have : (0 : ℝ) ≤ (2025 / 4) / ((2000 : ℝ) + 1 / 4) ^ 2 := by positivity
        linarith) 2
  unfold Fq at ht1 ht2
  simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at hU hL
  unfold dNat scale at *
  norm_num at hh1 hh2 ht1 ht2 hk2000 hU hL ⊢
  constructor <;> linarith

end RHClose.CertifiedTermK45

#print axioms RHClose.CertifiedTermK45.tail_le
#print axioms RHClose.CertifiedTermK45.le_tail
#print axioms RHClose.CertifiedTermK45.termK45_tsum_bounds

#print axioms RHClose.CertifiedTermK45.termK45_eq
#print axioms RHClose.CertifiedTermK45.head_bounds
#print axioms RHClose.CertifiedTermK45.headNat_2000
#print axioms RHClose.CertifiedTermK45.upper_step
#print axioms RHClose.CertifiedTermK45.lower_step
