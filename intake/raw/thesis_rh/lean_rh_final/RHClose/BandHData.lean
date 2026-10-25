import RHClose.HValue
import RHClose.NodeData

/-!
# Brick 4d: the 45 `hᵢ` windows as checked literals (`q = 192`, `J = 20`), and the cosh truncation bound

Literals from `verification/September27Engine/engine_mirror.py`; each re-derived by `decide +kernel`.
`hLo_tr`: `√(2a/(4i+1))·tailCosh a 20 ≤ 2^{−200}` for `a = halfWidth(2.99)`.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandHData

open RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate RHClose.NodeData
open scoped Nat

def hLoL : List ℤ := [1782112631079390325044900780864772370314979860921003870694400, 8844635982607864052492668248687371902718259948582640395497, 10505572728514224274312940120584096151150955334350824612, 5503187669039995867957742624264631185459037766205425, 1617226338637624873518149941221225071918528174828, 303790373671950809988236311053829428284175293, 39602846252993874443690263699688453729797, 3791507587373216937261732935519569795, 277844220805781308230659107726695, 16084552464927553806605540648, 754130967780288419767503, 29218550829952939083, 951179879092118, 26382649849, 626545, -4684, -4999, -5268, -5568, -5861, -6143, -6457, -6736, -7018, -7319, -7612, -7901, -8192, -8484, -8765, -9068, -9380, -9636, -9939, -10229, -10510, -10824, -11104, -11384, -11685, -11975, -12267, -12558, -12849, -13130]

def hHiL : List ℤ := [1782112631079390325044910786204738023521126022009661679487308, 8844635982607864052492814122018967046272798017442195045207, 10505572728514224274313228264712419590926838405205312670, 5503187669039995867957953803391349736286593577491388, 1617226338637624873518229709895256121529198749262, 303790373671950809988254622560326108932035043, 39602846252993874443693084622592823327816, 3791507587373216937262044538726148919, 277844220805781308230684985911633, 16084552464927553806607220831, 754130967780288419774047, 29218550829952946123, 951179879099740, 26382658053, 635329, 4686, 4951, 5266, 5546, 5835, 6135, 6403, 6704, 7006, 7285, 7576, 7867, 8158, 8448, 8749, 9030, 9300, 9624, 9905, 10195, 10498, 10764, 11066, 11368, 11649, 11939, 12231, 12520, 12813, 13114]

theorem hlo_0 : RHClose.HValue.hLo 192 0 20 = 1782112631079390325044900780864772370314979860921003870694400 := by decide +kernel

theorem hhi_0 : RHClose.HValue.hHi 192 0 20 = 1782112631079390325044910786204738023521126022009661679487308 := by decide +kernel

theorem hlo_1 : RHClose.HValue.hLo 192 1 20 = 8844635982607864052492668248687371902718259948582640395497 := by decide +kernel

theorem hhi_1 : RHClose.HValue.hHi 192 1 20 = 8844635982607864052492814122018967046272798017442195045207 := by decide +kernel

theorem hlo_2 : RHClose.HValue.hLo 192 2 20 = 10505572728514224274312940120584096151150955334350824612 := by decide +kernel

theorem hhi_2 : RHClose.HValue.hHi 192 2 20 = 10505572728514224274313228264712419590926838405205312670 := by decide +kernel

theorem hlo_3 : RHClose.HValue.hLo 192 3 20 = 5503187669039995867957742624264631185459037766205425 := by decide +kernel

theorem hhi_3 : RHClose.HValue.hHi 192 3 20 = 5503187669039995867957953803391349736286593577491388 := by decide +kernel

theorem hlo_4 : RHClose.HValue.hLo 192 4 20 = 1617226338637624873518149941221225071918528174828 := by decide +kernel

theorem hhi_4 : RHClose.HValue.hHi 192 4 20 = 1617226338637624873518229709895256121529198749262 := by decide +kernel

theorem hlo_5 : RHClose.HValue.hLo 192 5 20 = 303790373671950809988236311053829428284175293 := by decide +kernel

theorem hhi_5 : RHClose.HValue.hHi 192 5 20 = 303790373671950809988254622560326108932035043 := by decide +kernel

theorem hlo_6 : RHClose.HValue.hLo 192 6 20 = 39602846252993874443690263699688453729797 := by decide +kernel

theorem hhi_6 : RHClose.HValue.hHi 192 6 20 = 39602846252993874443693084622592823327816 := by decide +kernel

theorem hlo_7 : RHClose.HValue.hLo 192 7 20 = 3791507587373216937261732935519569795 := by decide +kernel

theorem hhi_7 : RHClose.HValue.hHi 192 7 20 = 3791507587373216937262044538726148919 := by decide +kernel

theorem hlo_8 : RHClose.HValue.hLo 192 8 20 = 277844220805781308230659107726695 := by decide +kernel

theorem hhi_8 : RHClose.HValue.hHi 192 8 20 = 277844220805781308230684985911633 := by decide +kernel

theorem hlo_9 : RHClose.HValue.hLo 192 9 20 = 16084552464927553806605540648 := by decide +kernel

theorem hhi_9 : RHClose.HValue.hHi 192 9 20 = 16084552464927553806607220831 := by decide +kernel

theorem hlo_10 : RHClose.HValue.hLo 192 10 20 = 754130967780288419767503 := by decide +kernel

theorem hhi_10 : RHClose.HValue.hHi 192 10 20 = 754130967780288419774047 := by decide +kernel

theorem hlo_11 : RHClose.HValue.hLo 192 11 20 = 29218550829952939083 := by decide +kernel

theorem hhi_11 : RHClose.HValue.hHi 192 11 20 = 29218550829952946123 := by decide +kernel

theorem hlo_12 : RHClose.HValue.hLo 192 12 20 = 951179879092118 := by decide +kernel

theorem hhi_12 : RHClose.HValue.hHi 192 12 20 = 951179879099740 := by decide +kernel

theorem hlo_13 : RHClose.HValue.hLo 192 13 20 = 26382649849 := by decide +kernel

theorem hhi_13 : RHClose.HValue.hHi 192 13 20 = 26382658053 := by decide +kernel

theorem hlo_14 : RHClose.HValue.hLo 192 14 20 = 626545 := by decide +kernel

theorem hhi_14 : RHClose.HValue.hHi 192 14 20 = 635329 := by decide +kernel

theorem hlo_15 : RHClose.HValue.hLo 192 15 20 = -4684 := by decide +kernel

theorem hhi_15 : RHClose.HValue.hHi 192 15 20 = 4686 := by decide +kernel

theorem hlo_16 : RHClose.HValue.hLo 192 16 20 = -4999 := by decide +kernel

theorem hhi_16 : RHClose.HValue.hHi 192 16 20 = 4951 := by decide +kernel

theorem hlo_17 : RHClose.HValue.hLo 192 17 20 = -5268 := by decide +kernel

theorem hhi_17 : RHClose.HValue.hHi 192 17 20 = 5266 := by decide +kernel

theorem hlo_18 : RHClose.HValue.hLo 192 18 20 = -5568 := by decide +kernel

theorem hhi_18 : RHClose.HValue.hHi 192 18 20 = 5546 := by decide +kernel

theorem hlo_19 : RHClose.HValue.hLo 192 19 20 = -5861 := by decide +kernel

theorem hhi_19 : RHClose.HValue.hHi 192 19 20 = 5835 := by decide +kernel

theorem hlo_20 : RHClose.HValue.hLo 192 20 20 = -6143 := by decide +kernel

theorem hhi_20 : RHClose.HValue.hHi 192 20 20 = 6135 := by decide +kernel

theorem hlo_21 : RHClose.HValue.hLo 192 21 20 = -6457 := by decide +kernel

theorem hhi_21 : RHClose.HValue.hHi 192 21 20 = 6403 := by decide +kernel

theorem hlo_22 : RHClose.HValue.hLo 192 22 20 = -6736 := by decide +kernel

theorem hhi_22 : RHClose.HValue.hHi 192 22 20 = 6704 := by decide +kernel

theorem hlo_23 : RHClose.HValue.hLo 192 23 20 = -7018 := by decide +kernel

theorem hhi_23 : RHClose.HValue.hHi 192 23 20 = 7006 := by decide +kernel

theorem hlo_24 : RHClose.HValue.hLo 192 24 20 = -7319 := by decide +kernel

theorem hhi_24 : RHClose.HValue.hHi 192 24 20 = 7285 := by decide +kernel

theorem hlo_25 : RHClose.HValue.hLo 192 25 20 = -7612 := by decide +kernel

theorem hhi_25 : RHClose.HValue.hHi 192 25 20 = 7576 := by decide +kernel

theorem hlo_26 : RHClose.HValue.hLo 192 26 20 = -7901 := by decide +kernel

theorem hhi_26 : RHClose.HValue.hHi 192 26 20 = 7867 := by decide +kernel

theorem hlo_27 : RHClose.HValue.hLo 192 27 20 = -8192 := by decide +kernel

theorem hhi_27 : RHClose.HValue.hHi 192 27 20 = 8158 := by decide +kernel

theorem hlo_28 : RHClose.HValue.hLo 192 28 20 = -8484 := by decide +kernel

theorem hhi_28 : RHClose.HValue.hHi 192 28 20 = 8448 := by decide +kernel

theorem hlo_29 : RHClose.HValue.hLo 192 29 20 = -8765 := by decide +kernel

theorem hhi_29 : RHClose.HValue.hHi 192 29 20 = 8749 := by decide +kernel

theorem hlo_30 : RHClose.HValue.hLo 192 30 20 = -9068 := by decide +kernel

theorem hhi_30 : RHClose.HValue.hHi 192 30 20 = 9030 := by decide +kernel

theorem hlo_31 : RHClose.HValue.hLo 192 31 20 = -9380 := by decide +kernel

theorem hhi_31 : RHClose.HValue.hHi 192 31 20 = 9300 := by decide +kernel

theorem hlo_32 : RHClose.HValue.hLo 192 32 20 = -9636 := by decide +kernel

theorem hhi_32 : RHClose.HValue.hHi 192 32 20 = 9624 := by decide +kernel

theorem hlo_33 : RHClose.HValue.hLo 192 33 20 = -9939 := by decide +kernel

theorem hhi_33 : RHClose.HValue.hHi 192 33 20 = 9905 := by decide +kernel

theorem hlo_34 : RHClose.HValue.hLo 192 34 20 = -10229 := by decide +kernel

theorem hhi_34 : RHClose.HValue.hHi 192 34 20 = 10195 := by decide +kernel

theorem hlo_35 : RHClose.HValue.hLo 192 35 20 = -10510 := by decide +kernel

theorem hhi_35 : RHClose.HValue.hHi 192 35 20 = 10498 := by decide +kernel

theorem hlo_36 : RHClose.HValue.hLo 192 36 20 = -10824 := by decide +kernel

theorem hhi_36 : RHClose.HValue.hHi 192 36 20 = 10764 := by decide +kernel

theorem hlo_37 : RHClose.HValue.hLo 192 37 20 = -11104 := by decide +kernel

theorem hhi_37 : RHClose.HValue.hHi 192 37 20 = 11066 := by decide +kernel

theorem hlo_38 : RHClose.HValue.hLo 192 38 20 = -11384 := by decide +kernel

theorem hhi_38 : RHClose.HValue.hHi 192 38 20 = 11368 := by decide +kernel

theorem hlo_39 : RHClose.HValue.hLo 192 39 20 = -11685 := by decide +kernel

theorem hhi_39 : RHClose.HValue.hHi 192 39 20 = 11649 := by decide +kernel

theorem hlo_40 : RHClose.HValue.hLo 192 40 20 = -11975 := by decide +kernel

theorem hhi_40 : RHClose.HValue.hHi 192 40 20 = 11939 := by decide +kernel

theorem hlo_41 : RHClose.HValue.hLo 192 41 20 = -12267 := by decide +kernel

theorem hhi_41 : RHClose.HValue.hHi 192 41 20 = 12231 := by decide +kernel

theorem hlo_42 : RHClose.HValue.hLo 192 42 20 = -12558 := by decide +kernel

theorem hhi_42 : RHClose.HValue.hHi 192 42 20 = 12520 := by decide +kernel

theorem hlo_43 : RHClose.HValue.hLo 192 43 20 = -12849 := by decide +kernel

theorem hhi_43 : RHClose.HValue.hHi 192 43 20 = 12813 := by decide +kernel

theorem hlo_44 : RHClose.HValue.hLo 192 44 20 = -13130 := by decide +kernel

theorem hhi_44 : RHClose.HValue.hHi 192 44 20 = 13114 := by decide +kernel

theorem hLo_eq (i : ℕ) (hi : i < 45) : RHClose.HValue.hLo 192 i 20 = hLoL.getD i 0 := by
  interval_cases i
  · exact hlo_0
  · exact hlo_1
  · exact hlo_2
  · exact hlo_3
  · exact hlo_4
  · exact hlo_5
  · exact hlo_6
  · exact hlo_7
  · exact hlo_8
  · exact hlo_9
  · exact hlo_10
  · exact hlo_11
  · exact hlo_12
  · exact hlo_13
  · exact hlo_14
  · exact hlo_15
  · exact hlo_16
  · exact hlo_17
  · exact hlo_18
  · exact hlo_19
  · exact hlo_20
  · exact hlo_21
  · exact hlo_22
  · exact hlo_23
  · exact hlo_24
  · exact hlo_25
  · exact hlo_26
  · exact hlo_27
  · exact hlo_28
  · exact hlo_29
  · exact hlo_30
  · exact hlo_31
  · exact hlo_32
  · exact hlo_33
  · exact hlo_34
  · exact hlo_35
  · exact hlo_36
  · exact hlo_37
  · exact hlo_38
  · exact hlo_39
  · exact hlo_40
  · exact hlo_41
  · exact hlo_42
  · exact hlo_43
  · exact hlo_44

theorem hHi_eq (i : ℕ) (hi : i < 45) : RHClose.HValue.hHi 192 i 20 = hHiL.getD i 0 := by
  interval_cases i
  · exact hhi_0
  · exact hhi_1
  · exact hhi_2
  · exact hhi_3
  · exact hhi_4
  · exact hhi_5
  · exact hhi_6
  · exact hhi_7
  · exact hhi_8
  · exact hhi_9
  · exact hhi_10
  · exact hhi_11
  · exact hhi_12
  · exact hhi_13
  · exact hhi_14
  · exact hhi_15
  · exact hhi_16
  · exact hhi_17
  · exact hhi_18
  · exact hhi_19
  · exact hhi_20
  · exact hhi_21
  · exact hhi_22
  · exact hhi_23
  · exact hhi_24
  · exact hhi_25
  · exact hhi_26
  · exact hhi_27
  · exact hhi_28
  · exact hhi_29
  · exact hhi_30
  · exact hhi_31
  · exact hhi_32
  · exact hhi_33
  · exact hhi_34
  · exact hhi_35
  · exact hhi_36
  · exact hhi_37
  · exact hhi_38
  · exact hhi_39
  · exact hhi_40
  · exact hhi_41
  · exact hhi_42
  · exact hhi_43
  · exact hhi_44

theorem hLo_tr (i : ℕ) (hi : i < 45) :
    Real.sqrt (2 * aw / (4 * (i : ℝ) + 1)) * tailCosh aw 20 ≤ 1 / 2 ^ 200 := by
  obtain ⟨a1, -⟩ := aw_bounds
  have ha : 0 < aw := lt_of_lt_of_le (by unfold RHClose.HValue.ALO; positivity) a1
  have ha' : aw ≤ 11 / 20 := (RHClose.BandHypotheses299.halfWidth_299_lt).le
  have hs : Real.sqrt (2 * aw / (4 * (i : ℝ) + 1)) ≤ Real.sqrt (2 * aw) :=
    Real.sqrt_le_sqrt (div_le_self (by positivity) (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]))
  have hq : 0 ≤ 2 * (aw / 2) ^ (2 * 20) / ((2 * 20)! : ℝ) := by positivity
  unfold tailCosh
  have hss : Real.sqrt (2 * aw) * Real.sqrt (2 * aw) = 2 * aw := Real.mul_self_sqrt (by positivity)
  have hp : (aw / 2) ^ (2 * 20) ≤ (11 / 40 : ℝ) ^ (2 * 20) := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc Real.sqrt (2 * aw / (4 * (i : ℝ) + 1)) * (Real.sqrt (2 * aw) * (2 * (aw / 2) ^ (2 * 20) / ((2 * 20)! : ℝ)))
      ≤ Real.sqrt (2 * aw) * (Real.sqrt (2 * aw) * (2 * (aw / 2) ^ (2 * 20) / ((2 * 20)! : ℝ))) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 2 * aw * (2 * (aw / 2) ^ (2 * 20) / ((2 * 20)! : ℝ)) := by rw [← mul_assoc, hss]
    _ ≤ 2 * (11 / 20) * (2 * (11 / 40 : ℝ) ^ (2 * 20) / ((2 * 20)! : ℝ)) := by
        apply mul_le_mul (by linarith) _ hq (by norm_num)
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 / 2 ^ 200 := by norm_num [Nat.factorial]

end RHClose.BandHData

#print axioms RHClose.BandHData.hLo_eq
#print axioms RHClose.BandHData.hLo_tr
