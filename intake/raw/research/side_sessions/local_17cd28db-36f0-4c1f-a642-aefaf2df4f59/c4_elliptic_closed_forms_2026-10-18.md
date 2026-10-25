# C4 elliptic constants: closed forms vs declared nulls (2026-10-18, corrected)

Folder: thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-18/route3_periods (README section "Second pass").
Nothing committed.

- B3 = 16 M(1,5,1)/(sqrt3 pi) = (8 sqrt3 pi/3) L(f46,2). [T] Zhou 1801.02182 + 1706.08308; not new to the literature.
- C3 = (16 sqrt3/(7 pi)) (M(1,5,1) - 8 M(1,5,3)) = (8 sqrt3 pi/7) L(f46,2) - (128 sqrt3/(7 pi)) M(1,5,3)
  = (8 sqrt3 pi^3/63)(10 E2 - 9 D2) (Acres-Broadhurst quasi-period E2). [T] Zhou 1801.02182. It needs the quasi-period.
- f2(0,0,1) = (324 sqrt3/(5 pi)) L(f46,4), so sqrt3 E5a = (483913/400) L(f46,4). [C] residual 1.3e-125. Found by the
  m24_k3 session. route3 first declared it null: Stage 1 fixed L(f,4)'s pi-power at pi^0 by a weight guess, and the
  relation needs 1/pi. That was my error. Stage 3 (common pi-shift -2..+2 on all non-critical values) recovers it.
- Auxiliary (not in eqs 39-47): f1(0,0,0) = 63 zeta(3)/10, f2(0,0,0) = 3 sqrt3 pi^3/10, both [C] at 125 digits.
- The other 17 log-weighted f1/f2 triples and the blocks E6a/pi, E7a/pi, E7b/zeta2: declared null [C], certified, after
  Stages 1-3. The basis covered core periods/quasi-periods x {pi, ln2, ln3, zeta3, sqrt3}, products, L(f,4..6),
  L'(f,3..5), the twists at 4 and 5, and the vacuum moments, with pi-shifts. That is 1558 trials (family-wise
  <= 1e-20) plus 2.07M single/pair trials (0 hits).
- For C4 assembly: E4a [T] and E5a [C] are closed-form; E6a-E7b stay as Laporta's integrals, evaluated to 120 digits
  in elliptic_constants_all_certify.json.
