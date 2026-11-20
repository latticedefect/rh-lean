-- VENDORED from intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/Cert.lean@0cd4e515e (whole file, sealed as it is; source sha256 d16dde48079631d4cf49f7a226e290856d9cca313bab8170eac7f943203337e4): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov19.KernelBlock4.XExpand
import Vendor.Whole.Nov19.KernelBlock4.HalfWidth
import Vendor.Nov08.Lvl3Ball
import Vendor.Whole.Nov19.KernelBlock4.Poly

/-!
# Cert — positivity of the level-4 block (ported from the level-3 `Cert`) from kernel-checked tables

`Glue.hK_of_block` reduces the level-4 block `Block4` to `0 ≤ dᵀBd` for the Legendre-coordinate block
`B = blockB ℓ a μ_lo lam` (`Defs`). This file proves that positivity (`block_psd_of_data`) from three facts about the minorant
`ℓ` (integrable on `(0, 130]`, bounded by `sup`, with moments `∫₀^{130} τ^{2s} ℓ = μ_s` for `s < 639`) and Bool checks on data tables
(`CertTables`) that the kernel evaluates. The checks encode, in integer and rational arithmetic:

* the Legendre numerators `legN_{ij} = 4^i legC_{ij}` (binomials as `descFactorial / factorial`), the Taylor coefficients
  `kc_{in} = 2 Σ_j legN_{ij} (L_n/(2j+2n+1)) / (4^i (2n)! L_n)`, their orthogonality `kc_{in} = 0` for `n < i` (which makes
  the Gram matrix diagonal, `gramQ_eq`) and the floors `Km`, `Mm` of `(−1)^n kc_{in} (130 aLo)^{2n}` and `kc_{in} (aLo/2)^{2n}`;
* the floors `Hm_s` of the scaled moments and the Hankel products `Y = Km · Hm`, `Xc = Y · Kmᵀ`;
* uniform radii: `(a/aLo)^{2s} ≤ Rint/2^384`, the moment radius `rh`, the cosh-transform radius `mR`, the τ-part radius `xR`
  (`XExpand.blockX_expand` at `N = 320` plus the rounding, `Ball.ball_mul3`), the entry radius of `B`;
* the rounded normalised block `Ã` within `R` of `s_i s_k B_{ik}` and an `LDLᵀ` with a diagonally dominant remainder
  (`Ball.psd_of_cert`).

The kernel's half of the certificate is the Bool `certCheck`; `CertData` holds the tables and `CertTest` runs the checks.
-/

set_option exponentiation.threshold 1300

namespace RH.LevelFour.KernelBlock

open MeasureTheory Finset
open RH.LevelThree.KernelBlock (ball_mul ball_mul3 psd_of_cert)

/-! ## List walks the kernel evaluates -/

/-- `Σ_t l₁[t] l₂[t]` over the common length, by direct recursion. -/
def ckDot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + ckDot l m
  | _, _ => 0

/-- `Σ_t l₁[t] l₂[t] l₃[t]` over the common length. -/
def ckDot3 : List ℤ → List ℤ → List ℤ → ℤ
  | a :: l, b :: m, c :: r => a * b * c + ckDot3 l m r
  | _, _, _ => 0

/-- `Σ_t f (k₀ + t) l[t]`. -/
def ckSumI {α : Type} (f : ℕ → α → ℤ) : ℕ → List α → ℤ
  | _, [] => 0
  | k, a :: l => f k a + ckSumI f (k + 1) l

/-- `p (i₀ + t) l[t]` for every position `t`. -/
def ckAll {α : Type} (p : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | i, a :: l => p i a && ckAll p (i + 1) l

/-- `p (i₀ + t) l[t] m[t]` for every position `t` of `l` (`m` read with a default). -/
def ckAll2 {α β : Type} (p : ℕ → α → β → Bool) (db : β) : ℕ → List α → List β → Bool
  | _, [], _ => true
  | i, a :: l, m => p i a (m.headD db) && ckAll2 p db (i + 1) l m.tail

/-- `p (i₀ + t) l[t] m[t] r[t]` for every position `t` of `l` (`m`, `r` read with defaults). -/
def ckAll3 {α β γ : Type} (p : ℕ → α → β → γ → Bool) (db : β) (dc : γ) : ℕ → List α → List β → List γ → Bool
  | _, [], _, _ => true
  | i, a :: l, m, r => p i a (m.headD db) (r.headD dc) && ckAll3 p db dc (i + 1) l m.tail r.tail

/-- `y[m] = Σ_n km[n] H[m + n]` for every position `m` of `y`. -/
def ckYRow (km : List ℤ) : List ℤ → List ℤ → Bool
  | _, [] => true
  | H, y :: ys => (ckDot km H == y) && ckYRow km H.tail ys

/-- `[L/(2j + d), L/(2(j+1) + d), …]`, `k` entries. -/
def ckWgt (L d : ℕ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | j, k + 1 => ((L / (2 * j + d) : ℕ) : ℤ) :: ckWgt L d (j + 1) k

/-- `(−1)^n x`. -/
def ckSign (n : ℕ) (x : ℤ) : ℤ := if n % 2 = 0 then x else -x

/-! ## The tables -/

/-- One row `i` of the tables: `leg[j] = legN_{ij}` (`j ≤ i`), `km[n] = Km_{in}` (`n < 320`), `mm[n] = Mm_{in}` (`n < 60`),
`y[m] = Y_{im}` (`m < 320`), `ats[t] = Ã_{i,i+t}` (upper triangle), `lrow[t] = L_{it}` (`t ≤ i`), `mmS = Σ_n Mm_{in}`,
`s = s_i 2^64`. -/
structure CkRow where
  leg : List ℤ
  km : List ℤ
  mm : List ℤ
  y : List ℤ
  ats : List ℤ
  lrow : List ℤ
  mmS : ℤ
  s : ℕ

instance : Inhabited CkRow := ⟨⟨[], [], [], [], [], [], 0, 0⟩⟩

/-- The certificate's tables: the rows, the column constants `((2n)!, L_n)`, the rounded moments `Hm`, the rounded `D`, and the
scalar bounds. -/
structure CertTables where
  rows : List CkRow
  cols : List (ℕ × ℕ)
  Hm : List ℤ
  D : List ℤ
  LA : ℕ
  RintU : ℕ
  KAN : ℕ
  MAN : ℕ
  mMaxN : ℕ
  sMaxN : ℕ
  xMaxN : ℕ
  RN : ℕ
  rhoN : ℕ
  rh : ℚ
  Hmax : ℚ
  mR : ℚ
  xR : ℚ
  ipm : ℚ
  ipr : ℚ
  cent : ℚ

/-! ## Constants -/

/-- The numerator of `aLo` over `2^420`. -/
def aLoN : ℕ := 1876824395609227333012827928779323266191743313097702438946411434594075065122341625559620327432671006135712522364620446458635100

/-- The fixed-point scale `2^384` of `Km`, `Mm`, `Hm`. -/
def ckP : ℕ := 2 ^ 384

def aLoQ : ℚ := (aLoN : ℚ) / ((2 ^ 420 : ℕ) : ℚ)
def aHiQ : ℚ := ((aLoN + 1 : ℕ) : ℚ) / ((2 ^ 420 : ℕ) : ℚ)
def cmuQ : ℚ := 8768139331384 / 10 ^ 14 - 1 / 10 ^ 40
def piLoQ : ℚ := 314159265358979323846 / 10 ^ 20
def piHiQ : ℚ := 314159265358979323847 / 10 ^ 20

/-- `(aHi/aLo)` to the power `2s ≤ 1276` is at most `Rr`. -/
def ckRr (T : CertTables) : ℚ := (T.RintU : ℚ) / ckP

/-! ## The Bool checks -/

/-- The binomial formula the kernel evaluates for `4^i legC i j`. -/
def legNF (i j : ℕ) : ℤ :=
  if j ≤ i then ckSign (i - j) ((((2 * i).descFactorial (i - j) / (i - j).factorial : ℕ) : ℤ)
      * (((2 * i + 2 * j).descFactorial (2 * j) / (2 * j).factorial : ℕ) : ℤ)) else 0

/-- `kcN_{in} = 2 Σ_j legN_{ij} (L/(2j+2n+1))`. -/
def kcNZ (leg : List ℤ) (n L : ℕ) : ℤ := 2 * ckDot leg (ckWgt L (2 * n + 1) 0 150)

/-- The denominators `4^i (2n)! L_n 2^{440n}` and `4^i (2n)! L_n 2^{442n}` of the floors. -/
def denK (i n f L : ℕ) : ℕ := 4 ^ i * f * L * 2 ^ (840 * n)
def denM (i n f L : ℕ) : ℕ := 4 ^ i * f * L * 2 ^ (842 * n)

/-- One `(i, n)` entry of the Taylor-table check. -/
def kEntryOK (i : ℕ) (leg : List ℤ) (n : ℕ) (km : ℤ) (col : ℕ × ℕ) (mm : ℤ) : Bool :=
  (if n < i then kcNZ leg n col.2 == 0 else true) &&
  ((if n = i then leg.getD i 0 * kcNZ leg n col.2 * (4 * i + 1) == 2 * ((16 ^ i : ℕ) : ℤ) * (col.2 : ℤ) else true) &&
  (decide (km * (denK i n col.1 col.2 : ℤ) ≤ ckSign n (kcNZ leg n col.2) * ((130 * aLoN) ^ (2 * n) : ℕ) * (ckP : ℤ)) &&
  (decide (ckSign n (kcNZ leg n col.2) * ((130 * aLoN) ^ (2 * n) : ℕ) * (ckP : ℤ) < (km + 1) * (denK i n col.1 col.2 : ℤ)) &&
  (if n < 60 then
    decide (mm * (denM i n col.1 col.2 : ℤ) ≤ kcNZ leg n col.2 * ((aLoN ^ (2 * n) : ℕ) : ℤ) * (ckP : ℤ)) &&
    decide (kcNZ leg n col.2 * ((aLoN ^ (2 * n) : ℕ) : ℤ) * (ckP : ℤ) < (mm + 1) * (denM i n col.1 col.2 : ℤ))
  else true))))

/-- The row checks that do not involve the moments. -/
def rowAOK (T : CertTables) (i : ℕ) (r : CkRow) : Bool :=
  (r.leg.length == i + 1) && ((r.km.length == 320) && ((r.mm.length == 60) && ((r.y.length == 320) &&
  ((r.ats.length == 150 - i) && ((r.lrow.length == i + 1) &&
  (ckAll (fun j x => x == legNF i j) 0 r.leg &&
  (decide (ckSumI (fun _ x => |x|) 0 r.leg ≤ ((T.LA * 4 ^ i : ℕ) : ℤ)) &&
  (ckAll3 (kEntryOK i r.leg) (0, 0) 0 0 r.km T.cols r.mm &&
  (decide (ckSumI (fun _ x => |x|) 0 r.km ≤ (T.KAN : ℤ)) &&
  (decide (ckSumI (fun _ x => |x|) 0 r.mm ≤ (T.MAN : ℤ)) &&
  ((ckSumI (fun _ x => x) 0 r.mm == r.mmS) &&
  (decide (|r.mmS| ≤ (T.mMaxN : ℤ)) &&
  (decide (0 < r.s) && decide (r.s ≤ T.sMaxN))))))))))))))

def ckRowsA (T : CertTables) : Bool := ckAll (rowAOK T) 0 T.rows

/-- The column constants: `(2n)!` and a positive common multiple of the `2j + 2n + 1`, `j < 150`. -/
def colOK (n : ℕ) (c : ℕ × ℕ) : Bool :=
  (c.1 == (2 * n).factorial) && (decide (0 < c.2) && (List.range 150).all (fun j => c.2 % (2 * j + (2 * n + 1)) == 0))

def ckCols (T : CertTables) : Bool := (T.cols.length == 320) && ckAll colOK 0 T.cols

/-- The Hankel products of row `i`. -/
def rowYOK (T : CertTables) (_i : ℕ) (r : CkRow) : Bool := ckYRow r.km T.Hm r.y

def ckRowsY (T : CertTables) : Bool := ckAll (rowYOK T) 0 T.rows

/-- The moment `s`: `Hm_s = ⌊μ_s 2^384/130^{2s}⌋`, the radius `rh` and the bound `Hmax`. -/
def hOK (T : CertTables) (s : ℕ) (hm : ℤ) (q : ℚ) : Bool :=
  decide ((hm : ℚ) ≤ q * (ckP : ℚ) / ((130 ^ (2 * s) : ℕ) : ℚ)) &&
  (decide (q * (ckP : ℚ) / ((130 ^ (2 * s) : ℕ) : ℚ) < hm + 1) &&
  (decide (|q| / ((130 ^ (2 * s) : ℕ) : ℚ) * (ckRr T - 1) + 1 / (ckP : ℚ) ≤ T.rh) &&
  decide (|(hm : ℚ)| / (ckP : ℚ) + T.rh ≤ T.Hmax)))

def ckH (T : CertTables) (μ : List ℚ) : Bool := (T.Hm.length == 639) && ckAll2 (hOK T) 0 0 T.Hm μ

/-- The centre of `B_{ik}`: `(aLo + aHi) mm_i mm_k + (μ_lo − lam) 2/(4i+1) δ_{ik} + (aLo + aHi)/2 · ipm · Xc_{ik}/2^1152`. -/
def bmQ (T : CertTables) (i k : ℕ) (mi mk xc : ℤ) : ℚ :=
  (aLoQ + aHiQ) * ((mi : ℚ) / ckP) * ((mk : ℚ) / ckP) + (if i = k then cmuQ * (2 / (4 * (i : ℚ) + 1)) else 0)
    + (aLoQ + aHiQ) / 2 * T.ipm * ((xc : ℚ) / ((ckP ^ 3 : ℕ) : ℚ))

/-- The entry `(i, k)`, `k ≥ i`: `|Xc_{ik}| ≤ xMax` and `|s_i s_k Bm_{ik} − Ã_{ik}/2^600| ≤ cent`. -/
def entryOK (T : CertTables) (i : ℕ) (ri : CkRow) (k : ℕ) (a : ℤ) (rk : CkRow) : Bool :=
  decide (|ckDot ri.y rk.km| ≤ (T.xMaxN : ℤ)) &&
  decide (|(ri.s : ℚ) / ((2 ^ 64 : ℕ) : ℚ) * ((rk.s : ℚ) / ((2 ^ 64 : ℕ) : ℚ)) * bmQ T i k ri.mmS rk.mmS (ckDot ri.y rk.km)
      - (a : ℚ) / ((2 ^ 600 : ℕ) : ℚ)| ≤ T.cent)

def rowEOK (T : CertTables) (i : ℕ) (r : CkRow) : Bool :=
  ckAll2 (fun k a rk => entryOK T i r k a rk) default i r.ats (T.rows.drop i)

def ckEntries (T : CertTables) : Bool := ckAll (rowEOK T) 0 T.rows

/-- `Ã_{ik}` from the upper triangle. -/
def symAt (i k : ℕ) (ri rk : CkRow) : ℤ := if i ≤ k then ri.ats.getD (k - i) 0 else rk.ats.getD (i - k) 0

/-- `E_{ik} = Ã_{ik} − ρ δ_{ik} − (L D Lᵀ)_{ik}` at scale `2^600`. -/
def eZ (T : CertTables) (i k : ℕ) (ri rk : CkRow) : ℤ :=
  symAt i k ri rk - (if i = k then (T.rhoN : ℤ) else 0) - ckDot3 ri.lrow T.D rk.lrow

/-- Diagonal dominance of row `i` of `E`. -/
def rowDOK (T : CertTables) (i : ℕ) (r : CkRow) : Bool :=
  decide (ckSumI (fun k rk => if k = i then 0 else |eZ T i k r rk|) 0 T.rows ≤ eZ T i i r r)

def ckDom (T : CertTables) : Bool := ckAll (rowDOK T) 0 T.rows

/-- The uniform bounds `KA = KAN/2^384 ≥ Σ_n |Km_{in}|/2^384`, `KA + 320/2^384`, the Taylor remainder `ε ≥ ε_i` and
`Π ≥ Π_i` of `XExpand.blockX_expand` at `N = 320`. -/
def ckKA (T : CertTables) : ℚ := (T.KAN : ℚ) / ckP
def ckKA2 (T : CertTables) : ℚ := ((T.KAN + 320 : ℕ) : ℚ) / ckP
def ckEpsU (T : CertTables) : ℚ := (T.LA : ℚ) * (2 / (((Nat.factorial 640 : ℕ) : ℚ) * 641)) * (130 * aHiQ) ^ 640
def ckPiU (T : CertTables) : ℚ := ckKA2 T * ckRr T

/-- The cosh-transform radius bound: `60 Rr/2^384 + (Rr − 1) MA + LA · 2/(120! · 121) · 2 · (aHi/2)^{120}`. -/
def mRBound (T : CertTables) : ℚ :=
  60 * ckRr T / ckP + (ckRr T - 1) * ((T.MAN : ℚ) / ckP)
    + (T.LA : ℚ) * (2 / (((Nat.factorial 120 : ℕ) : ℚ) * 121)) * 2 * (aHiQ / 2) ^ 120

/-- The τ-part radius bound: rounding `((KA + 160e)² − KA²) Hmax + KA² rh` plus Taylor `130 sup (2 ε Π + ε²)`. -/
def xRBound (T : CertTables) (sup : ℚ) : ℚ :=
  (ckKA2 T ^ 2 - ckKA T ^ 2) * T.Hmax + ckKA T ^ 2 * T.rh + 130 * sup * (2 * ckEpsU T * ckPiU T + ckEpsU T ^ 2)

/-- The entry radius of `B` from the balls of `2a`, `m_i`, `a/π`, `X_{ik}`. -/
def ckR1 (T : CertTables) : ℚ := (aLoQ + aHiQ) * T.mR + (T.mMaxN : ℚ) / ckP * (aHiQ - aLoQ) + (aHiQ - aLoQ) * T.mR
def ckT1 (T : CertTables) : ℚ :=
  (aLoQ + aHiQ) * ((T.mMaxN : ℚ) / ckP) * T.mR + (T.mMaxN : ℚ) / ckP * ckR1 T + ckR1 T * T.mR
def ckR3 (T : CertTables) : ℚ :=
  (aLoQ + aHiQ) / 2 * T.ipr + |T.ipm| * ((aHiQ - aLoQ) / 2) + (aHiQ - aLoQ) / 2 * T.ipr
def ckT3 (T : CertTables) : ℚ :=
  |(aLoQ + aHiQ) / 2 * T.ipm| * T.xR + (T.xMaxN : ℚ) / ((ckP ^ 3 : ℕ) : ℚ) * ckR3 T + ckR3 T * T.xR
def brU (T : CertTables) : ℚ := ckT1 T + ckT3 T

/-- The scalar checks. -/
def ckGlobal (T : CertTables) (sup : ℚ) : Bool :=
  decide ((aLoN + 1) ^ 1276 * ckP ≤ T.RintU * aLoN ^ 1276) &&
  (decide (1 / piLoQ ≤ T.ipm + T.ipr) && (decide (T.ipm - T.ipr ≤ 1 / piHiQ) &&
  (decide (mRBound T ≤ T.mR) && (decide (0 ≤ sup) && (decide (xRBound T sup ≤ T.xR) &&
  (decide (((T.sMaxN : ℚ) / ((2 ^ 64 : ℕ) : ℚ)) ^ 2 * brU T + T.cent ≤ (T.RN : ℚ) / ((2 ^ 600 : ℕ) : ℚ)) &&
  (decide (150 * T.RN ≤ T.rhoN) && (T.D.all (fun x => decide (0 ≤ x)) && (T.rows.length == 150)))))))))

/-- **The kernel's half of the certificate.** -/
def certCheck (T : CertTables) (sup : ℚ) (μ : List ℚ) : Bool :=
  ckGlobal T sup && (ckCols T && (ckRowsA T && (ckRowsY T && (ckH T μ && (ckEntries T && ckDom T)))))

/-! ## What the list walks compute -/

theorem ckDot_nil_left (l : List ℤ) : ckDot [] l = 0 := by cases l <;> rfl
theorem ckDot_nil_right (l : List ℤ) : ckDot l [] = 0 := by cases l <;> rfl

theorem ckDot_eq_sum : ∀ (l₁ l₂ : List ℤ) (n : ℕ), l₁.length ≤ n →
    ckDot l₁ l₂ = ∑ t ∈ range n, l₁.getD t 0 * l₂.getD t 0
  | [], l₂, n, _ => by simp [ckDot_nil_left]
  | a :: l, [], n, _ => by simp [ckDot_nil_right]
  | a :: l, b :: m, n, h => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ckDot_eq_sum l m n (by simp at h; omega)]
    show a * b + ckDot l m = _
    ring

theorem ckDot3_nil_left (l m : List ℤ) : ckDot3 [] l m = 0 := by cases l <;> cases m <;> rfl
theorem ckDot3_nil_mid (l m : List ℤ) : ckDot3 l [] m = 0 := by cases l <;> cases m <;> rfl
theorem ckDot3_nil_right (l m : List ℤ) : ckDot3 l m [] = 0 := by cases l <;> cases m <;> rfl

theorem ckDot3_eq_sum : ∀ (l₁ l₂ l₃ : List ℤ) (n : ℕ), l₁.length ≤ n →
    ckDot3 l₁ l₂ l₃ = ∑ t ∈ range n, l₁.getD t 0 * l₂.getD t 0 * l₃.getD t 0
  | [], l₂, l₃, n, _ => by simp [ckDot3_nil_left]
  | a :: l, [], l₃, n, _ => by simp [ckDot3_nil_mid]
  | a :: l, b :: m, [], n, _ => by simp [ckDot3_nil_right]
  | a :: l, b :: m, c :: r, n, h => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ckDot3_eq_sum l m r n (by simp at h; omega)]
    show a * b * c + ckDot3 l m r = _
    ring

theorem ckSumI_eq {α : Type} (f : ℕ → α → ℤ) (d : α) : ∀ (l : List α) (k : ℕ),
    ckSumI f k l = ∑ t ∈ range l.length, f (k + t) (l.getD t d)
  | [], k => by simp [ckSumI]
  | a :: l, k => by
    rw [List.length_cons, Finset.sum_range_succ', ckSumI, ckSumI_eq f d l (k + 1)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [show k + 1 + t = k + (t + 1) by ring]

theorem ckAll_spec {α : Type} (p : ℕ → α → Bool) (d : α) : ∀ (l : List α) (i : ℕ), ckAll p i l = true →
    ∀ t < l.length, p (i + t) (l.getD t d) = true
  | [], _, _, t, ht => by simp at ht
  | a :: l, i, h, t, ht => by
    simp only [ckAll, Bool.and_eq_true] at h
    cases t with
    | zero => simpa using h.1
    | succ t =>
      have := ckAll_spec p d l (i + 1) h.2 t (by simpa using ht)
      simpa [show i + (t + 1) = i + 1 + t by ring] using this

theorem ckAll_append {α : Type} (p : ℕ → α → Bool) : ∀ (l₁ l₂ : List α) (i : ℕ),
    ckAll p i (l₁ ++ l₂) = (ckAll p i l₁ && ckAll p (i + l₁.length) l₂)
  | [], l₂, i => by simp [ckAll]
  | a :: l, l₂, i => by
    simp only [List.cons_append, ckAll, ckAll_append p l l₂ (i + 1), Bool.and_assoc, List.length_cons]
    rw [show i + 1 + l.length = i + (l.length + 1) by ring]

theorem headD_eq_getD {β : Type} (m : List β) (db : β) : m.headD db = m.getD 0 db := by cases m <;> rfl
theorem tail_getD {β : Type} (m : List β) (db : β) (t : ℕ) : m.tail.getD t db = m.getD (t + 1) db := by
  cases m <;> simp

theorem ckAll2_spec {α β : Type} (p : ℕ → α → β → Bool) (da : α) (db : β) : ∀ (l : List α) (m : List β) (i : ℕ),
    ckAll2 p db i l m = true → ∀ t < l.length, p (i + t) (l.getD t da) (m.getD t db) = true
  | [], _, _, _, t, ht => by simp at ht
  | a :: l, m, i, h, t, ht => by
    simp only [ckAll2, Bool.and_eq_true] at h
    cases t with
    | zero => simp only [add_zero, List.getD_cons_zero]; rw [← headD_eq_getD]; exact h.1
    | succ t =>
      have := ckAll2_spec p da db l m.tail (i + 1) h.2 t (by simpa using ht)
      simpa [show i + (t + 1) = i + 1 + t by ring, tail_getD] using this

theorem ckAll3_spec {α β γ : Type} (p : ℕ → α → β → γ → Bool) (da : α) (db : β) (dc : γ) :
    ∀ (l : List α) (m : List β) (r : List γ) (i : ℕ),
    ckAll3 p db dc i l m r = true → ∀ t < l.length, p (i + t) (l.getD t da) (m.getD t db) (r.getD t dc) = true
  | [], _, _, _, _, t, ht => by simp at ht
  | a :: l, m, r, i, h, t, ht => by
    simp only [ckAll3, Bool.and_eq_true] at h
    cases t with
    | zero => simp only [add_zero, List.getD_cons_zero]; rw [← headD_eq_getD, ← headD_eq_getD]; exact h.1
    | succ t =>
      have := ckAll3_spec p da db dc l m.tail r.tail (i + 1) h.2 t (by simpa using ht)
      simpa [show i + (t + 1) = i + 1 + t by ring, tail_getD] using this

theorem ckYRow_spec (km : List ℤ) : ∀ (H ys : List ℤ), ckYRow km H ys = true →
    ∀ m < ys.length, ys.getD m 0 = ckDot km (H.drop m)
  | _, [], _, m, hm => by simp at hm
  | H, y :: ys, h, m, hm => by
    simp only [ckYRow, Bool.and_eq_true, beq_iff_eq] at h
    cases m with
    | zero => simp [h.1]
    | succ m =>
      rw [List.getD_cons_succ, ckYRow_spec km H.tail ys h.2 m (by simpa using hm), List.drop_tail]

theorem getD_drop {β : Type} (l : List β) (d : β) (m t : ℕ) : (l.drop m).getD t d = l.getD (m + t) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem ckWgt_length (L d : ℕ) : ∀ (j k : ℕ), (ckWgt L d j k).length = k
  | _, 0 => rfl
  | j, k + 1 => by simp [ckWgt, ckWgt_length L d (j + 1) k]

theorem ckWgt_getD (L d : ℕ) : ∀ (k j t : ℕ), t < k → (ckWgt L d j k).getD t 0 = ((L / (2 * (j + t) + d) : ℕ) : ℤ)
  | 0, _, t, h => absurd h (by omega)
  | k + 1, j, 0, _ => by simp [ckWgt]
  | k + 1, j, t + 1, h => by
    rw [ckWgt, List.getD_cons_succ, ckWgt_getD L d k (j + 1) t (by omega)]
    rw [show j + 1 + t = j + (t + 1) by ring]

theorem ckSign_eq (n : ℕ) (x : ℤ) : ckSign n x = (-1) ^ n * x := by
  unfold ckSign
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h), one_mul]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_one_mul]

theorem all_getD_nonneg (l : List ℤ) (h : l.all (fun x => decide (0 ≤ x)) = true) (t : ℕ) : 0 ≤ l.getD t 0 := by
  rcases lt_or_ge t l.length with ht | ht
  · rw [List.getD_eq_getElem _ _ ht]
    rw [List.all_eq_true] at h
    simpa using h _ (List.getElem_mem ht)
  · rw [List.getD_eq_default _ _ ht]

/-! ## The Legendre coefficients, the Taylor coefficients, the Gram matrix -/

theorem legC_eq_legNF (i j : ℕ) : legC i j = (legNF i j : ℚ) / 4 ^ i := by
  unfold legC legNF
  split_ifs with h
  · rw [ckSign_eq, ← Nat.choose_eq_descFactorial_div_factorial, ← Nat.choose_eq_descFactorial_div_factorial,
      ← Nat.choose_symm_add]
    push_cast
    rw [show (2 : ℚ) ^ (2 * i) = 4 ^ i by rw [pow_mul]; norm_num]
    ring
  · simp

theorem legC_of_row {i : ℕ} {leg : List ℤ} (hlen : leg.length = i + 1)
    (h : ckAll (fun j x => x == legNF i j) 0 leg = true) (j : ℕ) : legC i j = (leg.getD j 0 : ℚ) / 4 ^ i := by
  rcases le_or_gt j i with hj | hj
  · have := ckAll_spec _ 0 leg 0 h j (by omega)
    simp only [zero_add, beq_iff_eq] at this
    rw [this, legC_eq_legNF]
  · rw [legC_eq_zero_of_lt hj, List.getD_eq_default _ _ (by omega)]
    simp

theorem kc_eq (i n : ℕ) (leg : List ℤ) (L : ℕ) (hleg : ∀ j, legC i j = (leg.getD j 0 : ℚ) / 4 ^ i)
    (hlen : leg.length ≤ 150) (hL : ∀ j < 150, (2 * j + (2 * n + 1)) ∣ L) (hL0 : 0 < L) :
    kc i n = (kcNZ leg n L : ℚ) / (4 ^ i * (2 * n).factorial * L) := by
  unfold kc kcNZ
  rw [ckDot_eq_sum leg _ 150 hlen]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < 150 := Finset.mem_range.mp hj
  rw [hleg j, ckWgt_getD L (2 * n + 1) 150 0 j hj', zero_add, Int.cast_natCast, Nat.cast_div (hL j hj') (by positivity)]
  push_cast
  have h1 : (L : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (2 * (j : ℚ) + (2 * n + 1)) ≠ 0 := by positivity
  have h3' : (2 * (j : ℚ) + 2 * n + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `(−1)^n kc_{in} (130 aLo)^{2n}`, the Taylor coefficient of `Ĉ_i(aτ)` against `(τ/130)^{2n} (a/aLo)^{2n}`. -/
def Khat (i n : ℕ) : ℚ := (-1) ^ n * kc i n * (130 * aLoQ) ^ (2 * n)

/-- `kc_{in} (aLo/2)^{2n}`, the Taylor coefficient of `coshQ_i(a/2)` against `(a/aLo)^{2n}`. -/
def Mhat (i n : ℕ) : ℚ := kc i n * (aLoQ / 2) ^ (2 * n)

theorem aLoQ_pow (n : ℕ) (c : ℚ) : (c * aLoQ) ^ (2 * n) = (c * aLoN) ^ (2 * n) / 2 ^ (840 * n) := by
  unfold aLoQ
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_assoc', div_pow, ← pow_mul, show 420 * (2 * n) = 840 * n by ring]

theorem aLoQ_half_pow (n : ℕ) : (aLoQ / 2) ^ (2 * n) = (aLoN : ℚ) ^ (2 * n) / 2 ^ (842 * n) := by
  unfold aLoQ
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [div_div, ← pow_succ, div_pow, ← pow_mul, show (420 + 1) * (2 * n) = 842 * n by ring]

theorem floor_of_int {z num : ℤ} {den : ℕ} (hden : 0 < den) (h1 : z * (den : ℤ) ≤ num) (h2 : num < (z + 1) * den) :
    (z : ℚ) ≤ (num : ℚ) / den ∧ (num : ℚ) / den < z + 1 := by
  have hd : (0 : ℚ) < den := by exact_mod_cast hden
  constructor
  · rw [le_div_iff₀ hd]; exact_mod_cast h1
  · rw [div_lt_iff₀ hd]; exact_mod_cast h2

theorem Khat_floor {i n : ℕ} {leg : List ℤ} {f L : ℕ} {km : ℤ} (hf : f = (2 * n).factorial) (hL0 : 0 < L)
    (hkc : kc i n = (kcNZ leg n L : ℚ) / (4 ^ i * (2 * n).factorial * L))
    (h1 : km * (denK i n f L : ℤ) ≤ ckSign n (kcNZ leg n L) * ((130 * aLoN) ^ (2 * n) : ℕ) * (ckP : ℤ))
    (h2 : ckSign n (kcNZ leg n L) * ((130 * aLoN) ^ (2 * n) : ℕ) * (ckP : ℤ) < (km + 1) * (denK i n f L : ℤ)) :
    (km : ℚ) ≤ Khat i n * ckP ∧ Khat i n * ckP < km + 1 := by
  subst hf
  have hden : 0 < denK i n (2 * n).factorial L := by unfold denK; positivity
  have key : Khat i n * ckP = ((ckSign n (kcNZ leg n L) * ((130 * aLoN) ^ (2 * n) : ℕ) * (ckP : ℤ) : ℤ) : ℚ)
      / (denK i n (2 * n).factorial L : ℕ) := by
    unfold Khat denK
    rw [hkc, ckSign_eq, aLoQ_pow]
    unfold ckP
    push_cast
    have h1 : (L : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [key]
  exact floor_of_int hden h1 h2

theorem Mhat_floor {i n : ℕ} {leg : List ℤ} {f L : ℕ} {mm : ℤ} (hf : f = (2 * n).factorial) (hL0 : 0 < L)
    (hkc : kc i n = (kcNZ leg n L : ℚ) / (4 ^ i * (2 * n).factorial * L))
    (h1 : mm * (denM i n f L : ℤ) ≤ kcNZ leg n L * ((aLoN ^ (2 * n) : ℕ) : ℤ) * (ckP : ℤ))
    (h2 : kcNZ leg n L * ((aLoN ^ (2 * n) : ℕ) : ℤ) * (ckP : ℤ) < (mm + 1) * (denM i n f L : ℤ)) :
    (mm : ℚ) ≤ Mhat i n * ckP ∧ Mhat i n * ckP < mm + 1 := by
  subst hf
  have hden : 0 < denM i n (2 * n).factorial L := by unfold denM; positivity
  have key : Mhat i n * ckP = ((kcNZ leg n L * ((aLoN ^ (2 * n) : ℕ) : ℤ) * (ckP : ℤ) : ℤ) : ℚ)
      / (denM i n (2 * n).factorial L : ℕ) := by
    unfold Mhat denM
    rw [hkc, aLoQ_half_pow]
    unfold ckP
    push_cast
    have h1 : (L : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [key]
  exact floor_of_int hden h1 h2

theorem diag_eq {i : ℕ} {leg : List ℤ} {L : ℕ} (hL0 : 0 < L) (hleg : legC i i = (leg.getD i 0 : ℚ) / 4 ^ i)
    (hkc : kc i i = (kcNZ leg i L : ℚ) / (4 ^ i * (2 * i).factorial * L))
    (h : leg.getD i 0 * kcNZ leg i L * (4 * i + 1) = 2 * ((16 ^ i : ℕ) : ℤ) * (L : ℤ)) :
    legC i i * ((2 * i).factorial * kc i i) = 2 / (4 * (i : ℚ) + 1) := by
  rw [hleg, hkc]
  have h' : ((leg.getD i 0 * kcNZ leg i L * (4 * i + 1) : ℤ) : ℚ) = ((2 * ((16 ^ i : ℕ) : ℤ) * (L : ℤ) : ℤ) : ℚ) := by
    rw [h]
  push_cast at h'
  rw [show (16 : ℚ) ^ i = 4 ^ i * 4 ^ i by rw [← mul_pow]; norm_num] at h'
  have hL : (L : ℚ) ≠ 0 := by positivity
  have hf : ((2 * i).factorial : ℚ) ≠ 0 := by positivity
  have h4 : (4 * (i : ℚ) + 1) ≠ 0 := by positivity
  have h4' : (4 : ℚ) ^ i ≠ 0 := by positivity
  field_simp
  linear_combination h'

theorem gramQ_comm (i k : ℕ) : gramQ i k = gramQ k i := by
  unfold gramQ
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

theorem gramQ_eq_sum_kc (i k : ℕ) : gramQ i k = ∑ l ∈ range nJ, legC k l * ((2 * l).factorial * kc i l) := by
  unfold gramQ kc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ((2 * l).factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- **The Gram matrix is diagonal**, from the orthogonality `kc_{in} = 0` (`n < i`) and the diagonal values. -/
theorem gramQ_eq (hortho : ∀ i < 150, ∀ n < i, kc i n = 0)
    (hdiag : ∀ i < 150, legC i i * ((2 * i).factorial * kc i i) = 2 / (4 * (i : ℚ) + 1))
    {i k : ℕ} (hi : i < 150) (hk : k < 150) : gramQ i k = if i = k then 2 / (4 * (i : ℚ) + 1) else 0 := by
  have hlow : ∀ i k, i < 150 → k < i → gramQ i k = 0 := by
    intro i k hi hki
    rw [gramQ_eq_sum_kc]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases le_or_gt l k with hlk | hlk
    · rw [hortho i hi l (by omega)]; ring
    · rw [legC_eq_zero_of_lt hlk]; ring
  split_ifs with h
  · subst h
    rw [gramQ_eq_sum_kc, Finset.sum_eq_single i]
    · exact hdiag i hi
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with h' | h'
      · rw [hortho i hi l h']; ring
      · rw [legC_eq_zero_of_lt h']; ring
    · intro h'; exact absurd (Finset.mem_range.mpr hi) h'
  · rcases lt_or_gt_of_ne h with h' | h'
    · rw [gramQ_comm]; exact hlow k i hk h'
    · exact hlow i k hi h'

/-! ## What the row and column checks say -/

theorem ite_true_imp {c : Prop} [Decidable c] {b : Bool} (h : (if c then b else true) = true) (hc : c) : b = true := by
  simpa [hc] using h

theorem sum_getD_extend {β : Type*} [AddCommMonoid β] (l : List ℤ) (f : ℤ → β) (hf : f 0 = 0) {n : ℕ}
    (h : l.length ≤ n) : ∑ t ∈ range n, f (l.getD t 0) = ∑ t ∈ range l.length, f (l.getD t 0) := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro t _ ht'
  simp only [Finset.mem_range, not_lt] at ht'
  rw [List.getD_eq_default _ _ ht', hf]

theorem colOK_spec {T : CertTables} (hC : ckCols T = true) {n : ℕ} (hn : n < 320) :
    (T.cols.getD n (0, 0)).1 = (2 * n).factorial ∧ 0 < (T.cols.getD n (0, 0)).2 ∧
      ∀ j < 150, (2 * j + (2 * n + 1)) ∣ (T.cols.getD n (0, 0)).2 := by
  simp only [ckCols, Bool.and_eq_true, beq_iff_eq] at hC
  have h := ckAll_spec colOK (0, 0) T.cols 0 hC.2 n (by rw [hC.1]; exact hn)
  simp only [colOK, zero_add, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1, h.2.1, fun j hj => Nat.dvd_of_mod_eq_zero (h.2.2 j hj)⟩

/-- What the row check of row `i` gives, in the form the enclosures use. -/
structure RowFacts (T : CertTables) (i : ℕ) (r : CkRow) : Prop where
  lenKm : r.km.length = 320
  lenMm : r.mm.length = 60
  lenY : r.y.length = 320
  lenAts : r.ats.length = 150 - i
  lenLrow : r.lrow.length = i + 1
  legEq : ∀ j, legC i j = (r.leg.getD j 0 : ℚ) / 4 ^ i
  laSum : ∑ j ∈ range nJ, |legC i j| ≤ T.LA
  khatFloor : ∀ n < 320, (r.km.getD n 0 : ℚ) ≤ Khat i n * ckP ∧ Khat i n * ckP < r.km.getD n 0 + 1
  mhatFloor : ∀ n < 60, (r.mm.getD n 0 : ℚ) ≤ Mhat i n * ckP ∧ Mhat i n * ckP < r.mm.getD n 0 + 1
  orthoKc : ∀ n < i, kc i n = 0
  diagKc : legC i i * ((2 * i).factorial * kc i i) = 2 / (4 * (i : ℚ) + 1)
  kmSum : ∑ n ∈ range 320, |r.km.getD n 0| ≤ T.KAN
  mmSum : ∑ n ∈ range 60, |r.mm.getD n 0| ≤ T.MAN
  mmSEq : ∑ n ∈ range 60, r.mm.getD n 0 = r.mmS
  mmSLe : |r.mmS| ≤ T.mMaxN
  sPos : 0 < r.s
  sLe : r.s ≤ T.sMaxN

theorem rowFacts_of {T : CertTables} (hC : ckCols T = true) {i : ℕ} (hi : i < 150) {r : CkRow}
    (h : rowAOK T i r = true) : RowFacts T i r := by
  simp only [rowAOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hleg, hkm, hmm, hy, hats, hlr, hlegc, hLA, hk, hkms, hmms, hmmS, hmmSle, hs0, hsle⟩ := h
  have hlegC := legC_of_row hleg hlegc
  have hent : ∀ n < 320, kEntryOK i r.leg n (r.km.getD n 0) (T.cols.getD n (0, 0)) (r.mm.getD n 0) = true := by
    intro n hn
    have := ckAll3_spec (kEntryOK i r.leg) 0 (0, 0) 0 r.km T.cols r.mm 0 hk n (by rw [hkm]; exact hn)
    rwa [zero_add] at this
  have hkc : ∀ n < 320, kc i n = (kcNZ r.leg n (T.cols.getD n (0, 0)).2 : ℚ)
      / (4 ^ i * (2 * n).factorial * (T.cols.getD n (0, 0)).2) := by
    intro n hn
    obtain ⟨_, hL0, hL⟩ := colOK_spec hC hn
    exact kc_eq i n r.leg _ hlegC (by omega) hL hL0
  have hsplit : ∀ n < 320,
      (n < i → kcNZ r.leg n (T.cols.getD n (0, 0)).2 = 0) ∧
      (n = i → r.leg.getD i 0 * kcNZ r.leg n (T.cols.getD n (0, 0)).2 * (4 * i + 1)
        = 2 * ((16 ^ i : ℕ) : ℤ) * ((T.cols.getD n (0, 0)).2 : ℤ)) ∧
      ((r.km.getD n 0 : ℚ) ≤ Khat i n * ckP ∧ Khat i n * ckP < r.km.getD n 0 + 1) ∧
      (n < 60 → (r.mm.getD n 0 : ℚ) ≤ Mhat i n * ckP ∧ Mhat i n * ckP < r.mm.getD n 0 + 1) := by
    intro n hn
    have e := hent n hn
    obtain ⟨hf, hL0, _⟩ := colOK_spec hC hn
    simp only [kEntryOK, Bool.and_eq_true] at e
    obtain ⟨eo, ed, e1, e2, em⟩ := e
    refine ⟨fun h => beq_iff_eq.mp (ite_true_imp eo h), fun h => beq_iff_eq.mp (ite_true_imp ed h),
      Khat_floor hf hL0 (hkc n hn) (of_decide_eq_true e1) (of_decide_eq_true e2), fun h => ?_⟩
    have em' := ite_true_imp em h
    simp only [Bool.and_eq_true] at em'
    exact Mhat_floor hf hL0 (hkc n hn) (of_decide_eq_true em'.1) (of_decide_eq_true em'.2)
  refine ⟨hkm, hmm, hy, hats, hlr, hlegC, ?_, fun n hn => (hsplit n hn).2.2.1, fun n hn => (hsplit n (by omega)).2.2.2 hn,
    fun n hn => ?_, ?_, ?_, ?_, ?_, hmmSle, hs0, hsle⟩
  · -- the Legendre row sum
    have e1 : ∑ j ∈ range nJ, |legC i j| = ((∑ j ∈ range r.leg.length, |r.leg.getD j 0| : ℤ) : ℚ) / 4 ^ i := by
      simp_rw [hlegC, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 4 ^ i)]
      rw [← Finset.sum_div, sum_getD_extend r.leg (fun x => |(x : ℚ)|) (by simp) (by rw [hleg]; show i + 1 ≤ 150; omega)]
      push_cast
      rfl
    rw [e1, div_le_iff₀ (by positivity)]
    rw [ckSumI_eq _ 0 r.leg 0] at hLA
    exact_mod_cast hLA
  · rw [hkc n (by omega), (hsplit n (by omega)).1 hn]
    simp
  · obtain ⟨_, hL0, hL⟩ := colOK_spec hC (by omega : i < 320)
    exact diag_eq hL0 (hlegC i) (hkc i (by omega)) ((hsplit i (by omega)).2.1 rfl)
  · rw [ckSumI_eq _ 0 r.km 0, hkm] at hkms
    simpa using hkms
  · rw [ckSumI_eq _ 0 r.mm 0, hmm] at hmms
    simpa using hmms
  · rw [ckSumI_eq _ 0 r.mm 0, hmm] at hmmS
    simpa using hmmS

theorem global_spec {T : CertTables} {sup : ℚ} (h : ckGlobal T sup = true) :
    (aLoN + 1) ^ 1276 * ckP ≤ T.RintU * aLoN ^ 1276 ∧ 1 / piLoQ ≤ T.ipm + T.ipr ∧ T.ipm - T.ipr ≤ 1 / piHiQ ∧
    mRBound T ≤ T.mR ∧ 0 ≤ sup ∧ xRBound T sup ≤ T.xR ∧
    ((T.sMaxN : ℚ) / ((2 ^ 64 : ℕ) : ℚ)) ^ 2 * brU T + T.cent ≤ (T.RN : ℚ) / ((2 ^ 600 : ℕ) : ℚ) ∧
    150 * T.RN ≤ T.rhoN ∧ T.D.all (fun x => decide (0 ≤ x)) = true ∧ T.rows.length = 150 := by
  simp only [ckGlobal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem rowFacts_all {T : CertTables} (hC : ckCols T = true) (hA : ckRowsA T = true) (hlen : T.rows.length = 150)
    {i : ℕ} (hi : i < 150) : RowFacts T i (T.rows.getD i default) := by
  have := ckAll_spec (rowAOK T) default T.rows 0 hA i (by rw [hlen]; exact hi)
  rw [zero_add] at this
  exact rowFacts_of hC hi this

/-! ## The enclosures over ℝ -/

theorem aLoQ_eq : aLoQ = aLo := by unfold aLoQ aLo aLoN; norm_num
theorem aHiQ_eq : aHiQ = aHi := by unfold aHiQ aHi aLoN; norm_num

theorem aLoQ_pos : (0 : ℝ) < aLoQ := by
  have : (0 : ℚ) < aLoQ := by unfold aLoQ aLoN; norm_num
  exact_mod_cast this

theorem aHiQ_le_one : (aHiQ : ℝ) ≤ 1 := by
  have : aHiQ ≤ 1 := by unfold aHiQ aLoN; norm_num
  exact_mod_cast this

theorem halfWidth_mem' : (aLoQ : ℝ) ≤ RiemannHypothesis.WindowL2.halfWidth 4 ∧
    RiemannHypothesis.WindowL2.halfWidth 4 ≤ (aHiQ : ℝ) := by
  rw [aLoQ_eq, aHiQ_eq]
  exact halfWidth_mem

theorem ckP_pos : (0 : ℝ) < ckP := by unfold ckP; positivity

theorem round_of_floor {x : ℝ} {z : ℤ} {P : ℝ} (hP : 0 < P) (h1 : (z : ℝ) ≤ x * P) (h2 : x * P < z + 1) :
    |x - z / P| ≤ 1 / P := by
  rw [show x - z / P = (x * P - z) / P by field_simp, abs_div, abs_of_pos hP]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-- `1 ≤ (a/aLo)^{2s} ≤ Rr` for `2s ≤ 1276`. -/
theorem rho_bounds {T : CertTables} (hR : (aLoN + 1) ^ 1276 * ckP ≤ T.RintU * aLoN ^ 1276)
    {a : ℝ} (ha1 : (aLoQ : ℝ) ≤ a) (ha2 : a ≤ aHiQ) {s : ℕ} (hs : 2 * s ≤ 1276) :
    1 ≤ (a / aLoQ) ^ (2 * s) ∧ (a / aLoQ) ^ (2 * s) ≤ ((ckRr T : ℚ) : ℝ) := by
  have h0 := aLoQ_pos
  have h1 : 1 ≤ a / aLoQ := by rw [le_div_iff₀ h0]; linarith
  refine ⟨one_le_pow₀ h1, ?_⟩
  have h2 : a / aLoQ ≤ (aHiQ : ℝ) / aLoQ := by gcongr
  have h3 : (1 : ℝ) ≤ (aHiQ : ℝ) / aLoQ := h1.trans h2
  calc (a / aLoQ) ^ (2 * s) ≤ ((aHiQ : ℝ) / aLoQ) ^ (2 * s) := pow_le_pow_left₀ (by linarith) h2 _
    _ ≤ ((aHiQ : ℝ) / aLoQ) ^ 1276 := pow_le_pow_right₀ h3 hs
    _ ≤ _ := by
      have e : ((aHiQ : ℚ) : ℝ) / (aLoQ : ℝ) = ((aLoN + 1 : ℕ) : ℝ) / (aLoN : ℝ) := by
        unfold aHiQ aLoQ
        push_cast
        have : (aLoN : ℝ) ≠ 0 := by unfold aLoN; norm_num
        field_simp
      have hN : (0 : ℝ) < aLoN := by unfold aLoN; norm_num
      have hP : (0 : ℝ) < ckP := ckP_pos
      rw [e, div_pow, ckRr, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_div_iff₀ (pow_pos hN 1276) hP]
      exact_mod_cast hR

/-- **The moment ball.** `|ρ μ_s/130^{2s} − Hm_s/2^384| ≤ rh` for `1 ≤ ρ ≤ Rr`, and `|Hm_s|/2^384 + rh ≤ Hmax`. -/
theorem H_ball {T : CertTables} {s : ℕ} {hm : ℤ} {q : ℚ} (h : hOK T s hm q = true) {ρ : ℝ} (hρ1 : 1 ≤ ρ)
    (hρ2 : ρ ≤ ((ckRr T : ℚ) : ℝ)) :
    |ρ * ((q : ℝ) / 130 ^ (2 * s)) - (hm : ℝ) / ckP| ≤ T.rh ∧ |(hm : ℝ)| / ckP + T.rh ≤ T.Hmax := by
  simp only [hOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hP := ckP_pos
  have hw : (0 : ℝ) < 130 ^ (2 * s) := by positivity
  set x : ℝ := (q : ℝ) / 130 ^ (2 * s) with hx
  have ex : x * ckP = ((q * (ckP : ℚ) / ((130 ^ (2 * s) : ℕ) : ℚ) : ℚ) : ℝ) := by
    rw [hx]; push_cast; ring
  have c1 : (hm : ℝ) ≤ x * ckP := by
    rw [ex]; exact_mod_cast h1
  have c2 : x * ckP < hm + 1 := by
    rw [ex]; exact_mod_cast h2
  have c3 := round_of_floor hP c1 c2
  have h3' : |(q : ℝ)| / 130 ^ (2 * s) * (((ckRr T : ℚ) : ℝ) - 1) + 1 / ckP ≤ T.rh := by
    have : ((|q| / ((130 ^ (2 * s) : ℕ) : ℚ) * (ckRr T - 1) + 1 / (ckP : ℚ) : ℚ) : ℝ) ≤ ((T.rh : ℚ) : ℝ) := by
      exact_mod_cast h3
    push_cast at this
    exact this
  have hxabs : |x| = |(q : ℝ)| / 130 ^ (2 * s) := by rw [hx, abs_div, abs_of_pos hw]
  refine ⟨?_, ?_⟩
  · have e : ρ * x - (hm : ℝ) / ckP = (ρ - 1) * x + (x - (hm : ℝ) / ckP) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1)]
    have : (ρ - 1) * |x| ≤ |(q : ℝ)| / 130 ^ (2 * s) * (((ckRr T : ℚ) : ℝ) - 1) := by
      rw [hxabs, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [c3, h3', this]
  · have : ((|(hm : ℚ)| / (ckP : ℚ) + T.rh : ℚ) : ℝ) ≤ ((T.Hmax : ℚ) : ℝ) := by exact_mod_cast h4
    push_cast at this
    exact this

theorem epsC_le (i N : ℕ) {LA : ℚ} (h : ∑ j ∈ range nJ, |legC i j| ≤ LA) :
    epsC i N ≤ LA * (2 / (((2 * N).factorial : ℚ) * (2 * N + 1))) := by
  unfold epsC
  calc ∑ j ∈ range nJ, |legC i j| * (2 / (((2 * N).factorial : ℚ) * (2 * (j : ℚ) + 2 * N + 1)))
      ≤ ∑ j ∈ range nJ, |legC i j| * (2 / (((2 * N).factorial : ℚ) * (2 * N + 1))) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        gcongr
        linarith [(Nat.cast_nonneg j : (0 : ℚ) ≤ j)]
    _ = (∑ j ∈ range nJ, |legC i j|) * (2 / (((2 * N).factorial : ℚ) * (2 * N + 1))) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem epsC_nonneg (i N : ℕ) : (0 : ℝ) ≤ ((epsC i N : ℚ) : ℝ) := by
  have : (0 : ℚ) ≤ epsC i N := by unfold epsC; positivity
  exact_mod_cast this

/-- The Taylor remainder constant `ε_i = epsC_i (130a)^{640}` is at most `ε`. -/
theorem eps_le {T : CertTables} {i : ℕ} {r : CkRow} (F : RowFacts T i r) {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ aHiQ) :
    ((epsC i 320 : ℚ) : ℝ) * (130 * a) ^ (2 * 320) ≤ ((ckEpsU T : ℚ) : ℝ) := by
  have h1 := epsC_le i 320 F.laSum
  have e3 : (T.LA : ℚ) * (2 / (((2 * 320).factorial : ℚ) * (2 * ((320 : ℕ) : ℚ) + 1)))
      = T.LA * (2 / (((Nat.factorial 640 : ℕ) : ℚ) * 641)) := by
    rw [show (2 * 320 : ℕ) = 640 from rfl]
    norm_num
  rw [e3] at h1
  have h1' : ((epsC i 320 : ℚ) : ℝ) ≤ ((T.LA * (2 / (((Nat.factorial 640 : ℕ) : ℚ) * 641)) : ℚ) : ℝ) := by
    exact_mod_cast h1
  have h2 : (130 * a) ^ (2 * 320) ≤ (((130 * aHiQ) ^ 640 : ℚ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc _ ≤ ((T.LA * (2 / (((Nat.factorial 640 : ℕ) : ℚ) * 641)) : ℚ) : ℝ) * (((130 * aHiQ) ^ 640 : ℚ) : ℝ) :=
        mul_le_mul h1' h2 (pow_nonneg (by linarith) _) ((epsC_nonneg i 320).trans h1')
    _ = ((ckEpsU T : ℚ) : ℝ) := by rw [← Rat.cast_mul]; rfl

/-- The bound `Π_i = Σ_n |kc_{in}| (130a)^{2n} ≤ Π`. -/
theorem cosPi_le {T : CertTables} {i : ℕ} {r : CkRow} (F : RowFacts T i r) {a : ℝ} (ha1 : (aLoQ : ℝ) ≤ a)
    (hρ : ∀ n < 320, (a / aLoQ) ^ (2 * n) ≤ ((ckRr T : ℚ) : ℝ)) :
    cosPi i 320 (130 * a) ≤ ((ckPiU T : ℚ) : ℝ) := by
  have hP := ckP_pos
  have h0 := aLoQ_pos
  unfold cosPi
  have hterm : ∀ n ∈ range 320, |((kc i n : ℚ) : ℝ)| * (130 * a) ^ (2 * n)
      ≤ ((|(r.km.getD n 0 : ℝ)| + 1) / ckP) * ((ckRr T : ℚ) : ℝ) := by
    intro n hn
    have hn' := Finset.mem_range.mp hn
    obtain ⟨f1, f2⟩ := F.khatFloor n hn'
    have f1' : ((r.km.getD n 0 : ℤ) : ℝ) ≤ ((Khat i n : ℚ) : ℝ) * ckP := by exact_mod_cast f1
    have f2' : ((Khat i n : ℚ) : ℝ) * ckP < (r.km.getD n 0 : ℝ) + 1 := by exact_mod_cast f2
    have hr := round_of_floor hP f1' f2'
    have hK : |((Khat i n : ℚ) : ℝ)| ≤ (|(r.km.getD n 0 : ℝ)| + 1) / ckP := by
      have := abs_sub_abs_le_abs_sub ((Khat i n : ℚ) : ℝ) ((r.km.getD n 0 : ℝ) / ckP)
      rw [abs_div, abs_of_pos hP] at this
      rw [add_div]
      linarith
    have e1 : (130 * a) ^ (2 * n) = (130 * (aLoQ : ℝ)) ^ (2 * n) * (a / aLoQ) ^ (2 * n) := by
      rw [← mul_pow]; congr 1; field_simp
    have e : |((kc i n : ℚ) : ℝ)| * (130 * a) ^ (2 * n) = |((Khat i n : ℚ) : ℝ)| * (a / aLoQ) ^ (2 * n) := by
      rw [e1]
      unfold Khat
      push_cast
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos (mul_pos (by norm_num) h0) _ : (0 : ℝ) < (130 * (aLoQ : ℝ)) ^ (2 * n))]
      ring
    rw [e]
    exact mul_le_mul hK (hρ n hn') (pow_nonneg (div_nonneg (by linarith) h0.le) _) (by positivity)
  calc _ ≤ ∑ n ∈ range 320, ((|(r.km.getD n 0 : ℝ)| + 1) / ckP) * ((ckRr T : ℚ) : ℝ) := Finset.sum_le_sum hterm
    _ = ((∑ n ∈ range 320, |(r.km.getD n 0 : ℝ)|) + 320) / ckP * ((ckRr T : ℚ) : ℝ) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib]
        simp
    _ ≤ _ := by
        unfold ckPiU ckKA2
        have hs : (∑ n ∈ range 320, |(r.km.getD n 0 : ℝ)|) ≤ T.KAN := by
          have := F.kmSum
          exact_mod_cast this
        have hRr : (0 : ℝ) ≤ ((ckRr T : ℚ) : ℝ) := by unfold ckRr; push_cast; positivity
        push_cast
        exact mul_le_mul_of_nonneg_right (by gcongr) hRr

/-- The double sum of the triple-product radii, bounded through the row sums. -/
theorem sum_ball3_le (N : ℕ) (α β : ℕ → ℝ) (h : ℕ → ℕ → ℝ) (e rh Hmax KA : ℝ)
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ m, 0 ≤ β m) (he : 0 ≤ e) (hrh : 0 ≤ rh) (hH : 0 ≤ Hmax)
    (hh : ∀ n < N, ∀ m < N, h n m + rh ≤ Hmax)
    (hA : ∑ n ∈ range N, α n ≤ KA) (hB : ∑ m ∈ range N, β m ≤ KA) :
    ∑ n ∈ range N, ∑ m ∈ range N, ((α n + e) * (β m + e) * (h n m + rh) - α n * β m * h n m)
      ≤ ((KA + N * e) ^ 2 - KA ^ 2) * Hmax + KA ^ 2 * rh := by
  set A := ∑ n ∈ range N, α n with hAdef
  set B := ∑ m ∈ range N, β m with hBdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun n _ => hα n
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => hβ m
  have step : ∀ n ∈ range N, ∀ m ∈ range N, (α n + e) * (β m + e) * (h n m + rh) - α n * β m * h n m
      ≤ (α n + e) * (β m + e) * Hmax + α n * β m * (rh - Hmax) := by
    intro n hn m hm
    have := hh n (Finset.mem_range.mp hn) m (Finset.mem_range.mp hm)
    have hc : 0 ≤ (α n + e) * (β m + e) - α n * β m := by nlinarith [hα n, hβ m]
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have hX : ∑ n ∈ range N, (α n + e) = A + N * e := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hY : ∑ m ∈ range N, (β m + e) = B + N * e := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have heq : ∑ n ∈ range N, ∑ m ∈ range N, ((α n + e) * (β m + e) * Hmax + α n * β m * (rh - Hmax))
      = (A + N * e) * (B + N * e) * Hmax + A * B * (rh - Hmax) := by
    rw [← hX, ← hY, hAdef, hBdef, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ n ∈ range N, ∑ m ∈ range N, ((α n + e) * (β m + e) * Hmax + α n * β m * (rh - Hmax)) :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => step n hn m hm
    _ = (A + N * e) * (B + N * e) * Hmax + A * B * (rh - Hmax) := heq
    _ ≤ _ := by
        have hNe : 0 ≤ (N : ℝ) * e := by positivity
        have h1 : 0 ≤ Hmax * (N * e) * (KA - A) := mul_nonneg (mul_nonneg hH hNe) (by linarith)
        have h2 : 0 ≤ Hmax * (N * e) * (KA - B) := mul_nonneg (mul_nonneg hH hNe) (by linarith)
        have h3 : A * B ≤ KA * KA := mul_le_mul hA hB hB0 (hA0.trans hA)
        have h4 : 0 ≤ rh * (KA * KA - A * B) := mul_nonneg hrh (by linarith)
        nlinarith [h1, h2, h4]

theorem ckH_spec {T : CertTables} {μ : List ℚ} (hH : ckH T μ = true) :
    ∀ s < 639, hOK T s (T.Hm.getD s 0) (μ.getD s 0) = true := by
  simp only [ckH, Bool.and_eq_true, beq_iff_eq] at hH
  intro s hs
  have := ckAll2_spec (hOK T) 0 0 T.Hm μ 0 hH.2 s (by rw [hH.1]; exact hs)
  rwa [zero_add] at this

theorem ckRowsY_spec {T : CertTables} (hY : ckRowsY T = true) (hlen : T.rows.length = 150) {i : ℕ} (hi : i < 150) :
    ckYRow (T.rows.getD i default).km T.Hm (T.rows.getD i default).y = true := by
  have := ckAll_spec (rowYOK T) default T.rows 0 hY i (by rw [hlen]; exact hi)
  rwa [zero_add] at this

/-- `Xc_{ik} = Σ_{n,m} Km_{in} Km_{km} Hm_{n+m}`, scaled. -/
theorem xc_eq {T : CertTables} {i : ℕ} {ri : CkRow} (rk : CkRow) (Fi : RowFacts T i ri)
    (hy : ckYRow ri.km T.Hm ri.y = true) (P : ℝ) :
    ((ckDot ri.y rk.km : ℤ) : ℝ) / P ^ 3 = ∑ n ∈ range 320, ∑ m ∈ range 320,
      ((ri.km.getD n 0 : ℝ) / P) * ((rk.km.getD m 0 : ℝ) / P) * ((T.Hm.getD (n + m) 0 : ℝ) / P) := by
  have hYi : ∀ m < 320, ri.y.getD m 0 = ∑ n ∈ range 320, ri.km.getD n 0 * T.Hm.getD (m + n) 0 := by
    intro m hm
    rw [ckYRow_spec ri.km T.Hm ri.y hy m (by rw [Fi.lenY]; exact hm), ckDot_eq_sum _ _ 320 (by rw [Fi.lenKm])]
    simp_rw [getD_drop]
  rw [ckDot_eq_sum ri.y rk.km 320 (by rw [Fi.lenY]), Finset.sum_comm]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hYi m (Finset.mem_range.mp hm)]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [add_comm m n]
  ring

/-- **The τ-part ball.** `|X_{ik} − Xc_{ik}/2^1152| ≤ xR`. -/
theorem X_ball {T : CertTables} {ℓ : ℝ → ℝ} {sup : ℚ} {μ : List ℚ} {a : ℝ}
    (ha1 : (aLoQ : ℝ) ≤ a) (ha2 : a ≤ aHiQ)
    (hint : IntegrableOn ℓ (Set.Ioc (0 : ℝ) 130)) (hsup : ∀ τ ∈ Set.Ioc (0 : ℝ) 130, |ℓ τ| ≤ (sup : ℝ))
    (hμ : ∀ s < 639, ∫ τ in (0 : ℝ)..130, τ ^ (2 * s) * ℓ τ = ((μ.getD s 0 : ℚ) : ℝ))
    (hG : ckGlobal T sup = true) (hC : ckCols T = true) (hA : ckRowsA T = true) (hY : ckRowsY T = true)
    (hH : ckH T μ = true) {i k : ℕ} (hi : i < 150) (hk : k < 150) :
    |blockX ℓ a i k - ((ckDot (T.rows.getD i default).y (T.rows.getD k default).km : ℤ) : ℝ) / (ckP : ℝ) ^ 3|
      ≤ T.xR := by
  obtain ⟨hRint, -, -, -, hsup0, hxR, -, -, -, hlen⟩ := global_spec hG
  have Fi := rowFacts_all hC hA hlen hi
  have Fk := rowFacts_all hC hA hlen hk
  set ri := T.rows.getD i default
  set rk := T.rows.getD k default
  have h0 := aLoQ_pos
  have ha0 : 0 ≤ a := by linarith
  have hP := ckP_pos
  have hHs := ckH_spec hH
  set μ' : ℕ → ℝ := fun s => ∫ τ in (0 : ℝ)..130, τ ^ (2 * s) * ℓ τ with hμ'
  set Ht : ℕ → ℝ := fun s => (a / aLoQ) ^ (2 * s) * (μ' s / 130 ^ (2 * s)) with hHt'
  have hHt : ∀ s < 639, |Ht s - (T.Hm.getD s 0 : ℝ) / ckP| ≤ T.rh ∧ |(T.Hm.getD s 0 : ℝ)| / (ckP : ℝ) + T.rh ≤ T.Hmax := by
    intro s hs
    obtain ⟨r1, r2⟩ := rho_bounds hRint ha1 ha2 (s := s) (by omega)
    have := H_ball (hHs s hs) r1 r2
    simp only [Ht, μ', hμ s hs]
    exact this
  -- the Taylor part (`XExpand.blockX_expand` at `N = 320`)
  have hexp := blockX_expand ha0 μ' 320 hint hsup (fun s _ => rfl) i k
  have hid : ∀ n m, ((-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ)) * ((-1 : ℝ) ^ m * ((kc k m : ℚ) : ℝ))
      * a ^ (2 * (n + m)) * μ' (n + m) = ((Khat i n : ℚ) : ℝ) * ((Khat k m : ℚ) : ℝ) * Ht (n + m) := by
    intro n m
    have e : (130 * (aLoQ : ℝ)) ^ (2 * n) * (130 * (aLoQ : ℝ)) ^ (2 * m) * ((a / aLoQ) ^ (2 * (n + m))
        / 130 ^ (2 * (n + m))) = a ^ (2 * (n + m)) := by
      have h0' : (aLoQ : ℝ) ≠ 0 := h0.ne'
      rw [← pow_add, show 2 * n + 2 * m = 2 * (n + m) by ring, ← mul_div_assoc, ← mul_pow, ← div_pow,
        show 130 * (aLoQ : ℝ) * (a / aLoQ) / 130 = a by field_simp]
    simp only [Ht, Khat]
    push_cast
    rw [← e]
    ring
  have hsum_id : ∑ n ∈ range 320, ∑ m ∈ range 320, ((-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ))
      * ((-1 : ℝ) ^ m * ((kc k m : ℚ) : ℝ)) * a ^ (2 * (n + m)) * μ' (n + m)
      = ∑ n ∈ range 320, ∑ m ∈ range 320, ((Khat i n : ℚ) : ℝ) * ((Khat k m : ℚ) : ℝ) * Ht (n + m) :=
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => hid n m
  rw [hsum_id] at hexp
  -- the rounding part
  have hKr : ∀ {j : ℕ} {r : CkRow}, RowFacts T j r → ∀ n < 320,
      |((Khat j n : ℚ) : ℝ) - (r.km.getD n 0 : ℝ) / (ckP : ℝ)| ≤ 1 / (ckP : ℝ) := by
    intro j r F n hn
    obtain ⟨f1, f2⟩ := F.khatFloor n hn
    have f1' : ((r.km.getD n 0 : ℤ) : ℝ) ≤ ((Khat j n : ℚ) : ℝ) * (ckP : ℝ) := by exact_mod_cast f1
    have f2' : ((Khat j n : ℚ) : ℝ) * (ckP : ℝ) < (r.km.getD n 0 : ℝ) + 1 := by exact_mod_cast f2
    exact round_of_floor hP f1' f2'
  have hrh0 : (0 : ℝ) ≤ T.rh := (abs_nonneg _).trans (hHt 0 (by norm_num)).1
  have hHmax0 : (0 : ℝ) ≤ T.Hmax := by
    have := (hHt 0 (by norm_num)).2
    have : (0 : ℝ) ≤ |(T.Hm.getD 0 0 : ℝ)| / (ckP : ℝ) := div_nonneg (abs_nonneg _) hP.le
    linarith
  have hKA : ∀ {j : ℕ} {r : CkRow}, RowFacts T j r → ∑ n ∈ range 320, |(r.km.getD n 0 : ℝ) / (ckP : ℝ)| ≤ T.KAN / (ckP : ℝ) := by
    intro j r F
    simp_rw [abs_div, abs_of_pos hP]
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right hP]
    have := F.kmSum
    exact_mod_cast this
  have hround : |∑ n ∈ range 320, ∑ m ∈ range 320, ((Khat i n : ℚ) : ℝ) * ((Khat k m : ℚ) : ℝ) * Ht (n + m)
      - ∑ n ∈ range 320, ∑ m ∈ range 320,
        ((ri.km.getD n 0 : ℝ) / (ckP : ℝ)) * ((rk.km.getD m 0 : ℝ) / (ckP : ℝ)) * ((T.Hm.getD (n + m) 0 : ℝ) / (ckP : ℝ))|
      ≤ ((T.KAN / (ckP : ℝ) + 320 * (1 / (ckP : ℝ))) ^ 2 - (T.KAN / (ckP : ℝ)) ^ 2) * T.Hmax + (T.KAN / (ckP : ℝ)) ^ 2 * T.rh := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (sum_ball3_le 320 (fun n => |(ri.km.getD n 0 : ℝ) / (ckP : ℝ)|) (fun m => |(rk.km.getD m 0 : ℝ) / (ckP : ℝ)|)
      (fun n m => |(T.Hm.getD (n + m) 0 : ℝ) / (ckP : ℝ)|) (1 / (ckP : ℝ)) T.rh T.Hmax (T.KAN / (ckP : ℝ)) (fun _ => abs_nonneg _)
      (fun _ => abs_nonneg _) (one_div_pos.mpr hP).le hrh0 hHmax0 ?_ (hKA Fi) (hKA Fk))
    · refine Finset.sum_le_sum fun n hn => ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      exact ball_mul3 (hKr Fi n (Finset.mem_range.mp hn)) (hKr Fk m (Finset.mem_range.mp hm))
        (hHt (n + m) (by have := Finset.mem_range.mp hn; have := Finset.mem_range.mp hm; omega)).1
    · intro n hn m hm
      have := (hHt (n + m) (by omega)).2
      rw [abs_div, abs_of_pos hP]
      exact this
  -- the Taylor remainder through the uniform bounds
  have hρ160 : ∀ n < 320, (a / aLoQ) ^ (2 * n) ≤ ((ckRr T : ℚ) : ℝ) := fun n hn =>
    (rho_bounds hRint ha1 ha2 (s := n) (by omega)).2
  have hεi := eps_le Fi ha0 ha2
  have hεk := eps_le Fk ha0 ha2
  have hPi_i := cosPi_le Fi ha1 hρ160
  have hPi_k := cosPi_le Fk ha1 hρ160
  have hPi0 : ∀ j, 0 ≤ cosPi j 320 (130 * a) := fun j => by
    unfold cosPi
    exact Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)
  have hε0 : ∀ j, 0 ≤ ((epsC j 320 : ℚ) : ℝ) * (130 * a) ^ (2 * 320) := fun j =>
    mul_nonneg (epsC_nonneg j 320) (pow_nonneg (by linarith) _)
  have hsup0' : (0 : ℝ) ≤ sup := by exact_mod_cast hsup0
  have htay : 130 * (sup : ℝ) * (((epsC i 320 : ℚ) : ℝ) * (130 * a) ^ (2 * 320) * cosPi k 320 (130 * a)
      + cosPi i 320 (130 * a) * (((epsC k 320 : ℚ) : ℝ) * (130 * a) ^ (2 * 320))
      + ((epsC i 320 : ℚ) : ℝ) * (130 * a) ^ (2 * 320) * (((epsC k 320 : ℚ) : ℝ) * (130 * a) ^ (2 * 320)))
      ≤ 130 * (sup : ℝ) * (2 * ((ckEpsU T : ℚ) : ℝ) * ((ckPiU T : ℚ) : ℝ) + ((ckEpsU T : ℚ) : ℝ) ^ 2) := by
    have hE0 : (0 : ℝ) ≤ ((ckEpsU T : ℚ) : ℝ) := (hε0 i).trans hεi
    have hP0 : (0 : ℝ) ≤ ((ckPiU T : ℚ) : ℝ) := (hPi0 i).trans hPi_i
    have t1 := mul_le_mul hεi hPi_k (hPi0 k) hE0
    have t2 := mul_le_mul hPi_i hεk (hε0 k) hP0
    have t3 := mul_le_mul hεi hεk (hε0 k) hE0
    have : (0 : ℝ) ≤ 130 * (sup : ℝ) := mul_nonneg (by norm_num) hsup0'
    calc _ ≤ 130 * (sup : ℝ) * (((ckEpsU T : ℚ) : ℝ) * ((ckPiU T : ℚ) : ℝ) + ((ckPiU T : ℚ) : ℝ) * ((ckEpsU T : ℚ) : ℝ)
          + ((ckEpsU T : ℚ) : ℝ) * ((ckEpsU T : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3) this
      _ = _ := by ring
  -- assemble
  rw [xc_eq rk Fi (ckRowsY_spec hY hlen hi) (ckP : ℝ)]
  have hfin : ((xRBound T sup : ℚ) : ℝ) = ((T.KAN / (ckP : ℝ) + 320 * (1 / (ckP : ℝ))) ^ 2 - (T.KAN / (ckP : ℝ)) ^ 2) * T.Hmax
      + (T.KAN / (ckP : ℝ)) ^ 2 * T.rh + 130 * (sup : ℝ) * (2 * ((ckEpsU T : ℚ) : ℝ) * ((ckPiU T : ℚ) : ℝ)
        + ((ckEpsU T : ℚ) : ℝ) ^ 2) := by
    unfold xRBound ckKA ckKA2
    push_cast
    ring
  have hxR' : ((xRBound T sup : ℚ) : ℝ) ≤ T.xR := by exact_mod_cast hxR
  have tri := abs_sub_le (blockX ℓ a i k)
    (∑ n ∈ range 320, ∑ m ∈ range 320, ((Khat i n : ℚ) : ℝ) * ((Khat k m : ℚ) : ℝ) * Ht (n + m))
    (∑ n ∈ range 320, ∑ m ∈ range 320,
      ((ri.km.getD n 0 : ℝ) / (ckP : ℝ)) * ((rk.km.getD m 0 : ℝ) / (ckP : ℝ)) * ((T.Hm.getD (n + m) 0 : ℝ) / (ckP : ℝ)))
  linarith [hexp, hround, htay, tri]

theorem cosh_le_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.cosh x ≤ 2 := by
  rw [Real.cosh_eq]
  have e1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
  have e2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e3 := Real.exp_one_lt_d9
  norm_num at e3
  linarith

/-- **The cosh-transform ball.** `|coshQ_i(a/2) − mmS_i/2^384| ≤ mR`. -/
theorem m_ball {T : CertTables} {sup : ℚ} {a : ℝ} (ha1 : (aLoQ : ℝ) ≤ a) (ha2 : a ≤ aHiQ)
    (hG : ckGlobal T sup = true) (hC : ckCols T = true) (hA : ckRowsA T = true) {i : ℕ} (hi : i < 150) :
    |coshQ i (a / 2) - ((T.rows.getD i default).mmS : ℝ) / ckP| ≤ T.mR := by
  obtain ⟨hRint, -, -, hmR, -, -, -, -, -, hlen⟩ := global_spec hG
  have F := rowFacts_all hC hA hlen hi
  set r := T.rows.getD i default
  have h0 := aLoQ_pos
  have h0' : (aLoQ : ℝ) ≠ 0 := h0.ne'
  have hP := ckP_pos
  have ha0 : 0 ≤ a := by linarith
  set Rr : ℝ := ((ckRr T : ℚ) : ℝ) with hRr
  have hexp := coshQ_expand i 60 (a / 2)
  have hterm : ∀ n ∈ range 60, |((kc i n : ℚ) : ℝ) * (a / 2) ^ (2 * n) - (r.mm.getD n 0 : ℝ) / ckP|
      ≤ Rr / ckP + |(r.mm.getD n 0 : ℝ)| / ckP * (Rr - 1) := by
    intro n hn
    have hn' := Finset.mem_range.mp hn
    obtain ⟨r1, r2⟩ := rho_bounds hRint ha1 ha2 (s := n) (by omega)
    obtain ⟨f1, f2⟩ := F.mhatFloor n hn'
    have f1' : ((r.mm.getD n 0 : ℤ) : ℝ) ≤ ((Mhat i n : ℚ) : ℝ) * ckP := by exact_mod_cast f1
    have f2' : ((Mhat i n : ℚ) : ℝ) * ckP < (r.mm.getD n 0 : ℝ) + 1 := by exact_mod_cast f2
    have hr := round_of_floor hP f1' f2'
    have e : ((kc i n : ℚ) : ℝ) * (a / 2) ^ (2 * n) = ((Mhat i n : ℚ) : ℝ) * (a / aLoQ) ^ (2 * n) := by
      unfold Mhat
      push_cast
      rw [mul_assoc, ← mul_pow, show (aLoQ : ℝ) / 2 * (a / aLoQ) = a / 2 by field_simp]
    rw [e]
    set ρ := (a / aLoQ) ^ (2 * n)
    set M : ℝ := ((Mhat i n : ℚ) : ℝ)
    set z : ℝ := (r.mm.getD n 0 : ℝ) / ckP with hz
    have hsplit : M * ρ - z = (M - z) * ρ + z * (ρ - 1) := by ring
    rw [hsplit]
    have hz' : |z| = |(r.mm.getD n 0 : ℝ)| / ckP := by rw [hz, abs_div, abs_of_pos hP]
    calc |(M - z) * ρ + z * (ρ - 1)| ≤ |M - z| * ρ + |z| * (ρ - 1) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ρ), abs_of_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1)]
      _ ≤ (1 / ckP) * Rr + |z| * (Rr - 1) := by
          refine add_le_add (mul_le_mul hr r2 (by linarith) (one_div_pos.mpr hP).le) ?_
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := by rw [hz']; ring
  have hfin : |∑ n ∈ range 60, ((kc i n : ℚ) : ℝ) * (a / 2) ^ (2 * n) - (r.mmS : ℝ) / ckP|
      ≤ 60 * Rr / ckP + (Rr - 1) * ((T.MAN : ℝ) / ckP) := by
    have e : (r.mmS : ℝ) / ckP = ∑ n ∈ range 60, (r.mm.getD n 0 : ℝ) / ckP := by
      rw [← Finset.sum_div, ← F.mmSEq]
      push_cast
      rfl
    rw [e, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_div]
    have hs : (∑ n ∈ range 60, |(r.mm.getD n 0 : ℝ)|) ≤ T.MAN := by
      have := F.mmSum
      exact_mod_cast this
    have hR1 : 0 ≤ Rr - 1 := by
      obtain ⟨r1, r2⟩ := rho_bounds hRint ha1 ha2 (s := 0) (by omega)
      linarith
    have : (∑ n ∈ range 60, |(r.mm.getD n 0 : ℝ)|) / ckP * (Rr - 1) ≤ (Rr - 1) * ((T.MAN : ℝ) / ckP) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP).mpr hs) hR1
    have e2 : ((60 : ℕ) : ℝ) * (Rr / ckP) = 60 * Rr / ckP := by push_cast; ring
    linarith
  -- the Taylor remainder
  have hcosh : Real.cosh (a / 2) ≤ 2 := cosh_le_two (by linarith) (by linarith [aHiQ_le_one])
  have h1 := epsC_le i 60 F.laSum
  have e3 : (T.LA : ℚ) * (2 / (((2 * 60).factorial : ℚ) * (2 * ((60 : ℕ) : ℚ) + 1)))
      = T.LA * (2 / (((Nat.factorial 120 : ℕ) : ℚ) * 121)) := by
    rw [show (2 * 60 : ℕ) = 120 from rfl]
    norm_num
  rw [e3] at h1
  have h1' : ((epsC i 60 : ℚ) : ℝ) ≤ ((T.LA * (2 / (((Nat.factorial 120 : ℕ) : ℚ) * 121)) : ℚ) : ℝ) := by
    exact_mod_cast h1
  have h2 : (a / 2) ^ (2 * 60) ≤ (((aHiQ / 2) ^ 120 : ℚ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have htay : ((epsC i 60 : ℚ) : ℝ) * Real.cosh (a / 2) * (a / 2) ^ (2 * 60)
      ≤ ((T.LA * (2 / (((Nat.factorial 120 : ℕ) : ℚ) * 121)) : ℚ) : ℝ) * 2 * (((aHiQ / 2) ^ 120 : ℚ) : ℝ) := by
    have hε := epsC_nonneg i 60
    have hc0 : 0 ≤ Real.cosh (a / 2) := (Real.cosh_pos _).le
    exact mul_le_mul (mul_le_mul h1' hcosh hc0 (hε.trans h1')) h2 (pow_nonneg (by positivity) _)
      (mul_nonneg (hε.trans h1') (by norm_num))
  have hmR' : ((mRBound T : ℚ) : ℝ) ≤ T.mR := by exact_mod_cast hmR
  have hmb : ((mRBound T : ℚ) : ℝ) = 60 * Rr / ckP + (Rr - 1) * ((T.MAN : ℝ) / ckP)
      + ((T.LA * (2 / (((Nat.factorial 120 : ℕ) : ℚ) * 121)) : ℚ) : ℝ) * 2 * (((aHiQ / 2) ^ 120 : ℚ) : ℝ) := by
    unfold mRBound
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_ofNat]
  have tri := abs_sub_le (coshQ i (a / 2)) (∑ n ∈ range 60, ((kc i n : ℚ) : ℝ) * (a / 2) ^ (2 * n)) ((r.mmS : ℝ) / ckP)
  linarith [hexp, hfin, htay]

theorem inv_pi_ball {ipm ipr : ℚ} (h1 : 1 / piLoQ ≤ ipm + ipr) (h2 : ipm - ipr ≤ 1 / piHiQ) :
    |1 / Real.pi - (ipm : ℝ)| ≤ ipr := by
  have hlo : (piLoQ : ℝ) < Real.pi := by
    have := Real.pi_gt_d20
    unfold piLoQ
    push_cast
    norm_num at this ⊢
    linarith
  have hhi : Real.pi < (piHiQ : ℝ) := by
    have := Real.pi_lt_d20
    unfold piHiQ
    push_cast
    norm_num at this ⊢
    linarith
  have hlo0 : (0 : ℝ) < piLoQ := by
    have : (0 : ℚ) < piLoQ := by unfold piLoQ; norm_num
    exact_mod_cast this
  have e1 : 1 / Real.pi < 1 / (piLoQ : ℝ) := one_div_lt_one_div_of_lt hlo0 hlo
  have e2 : 1 / (piHiQ : ℝ) < 1 / Real.pi := one_div_lt_one_div_of_lt Real.pi_pos hhi
  have h1' : 1 / (piLoQ : ℝ) ≤ ipm + ipr := by exact_mod_cast h1
  have h2' : (ipm : ℝ) - ipr ≤ 1 / (piHiQ : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

theorem blockB_comm (ℓ : ℝ → ℝ) (a μlo lam : ℝ) (i k : ℕ) : blockB ℓ a μlo lam i k = blockB ℓ a μlo lam k i := by
  unfold blockB blockX
  rw [gramQ_comm]
  have : (fun τ => cosQ i (a * τ) * cosQ k (a * τ) * ℓ τ) = fun τ => cosQ k (a * τ) * cosQ i (a * τ) * ℓ τ := by
    funext τ; ring
  rw [this]
  ring

/-- **The entry ball.** `|B_{ik} − Bm_{ik}| ≤ BrU`. -/
theorem B_ball {T : CertTables} {ℓ : ℝ → ℝ} {sup : ℚ} {μ : List ℚ} {a : ℝ}
    (ha1 : (aLoQ : ℝ) ≤ a) (ha2 : a ≤ aHiQ)
    (hint : IntegrableOn ℓ (Set.Ioc (0 : ℝ) 130)) (hsup : ∀ τ ∈ Set.Ioc (0 : ℝ) 130, |ℓ τ| ≤ (sup : ℝ))
    (hμ : ∀ s < 639, ∫ τ in (0 : ℝ)..130, τ ^ (2 * s) * ℓ τ = ((μ.getD s 0 : ℚ) : ℝ))
    (hG : ckGlobal T sup = true) (hC : ckCols T = true) (hA : ckRowsA T = true) (hY : ckRowsY T = true)
    (hH : ckH T μ = true) {i k : ℕ} (hi : i < 150) (hk : k < 150)
    (hxc : |ckDot (T.rows.getD i default).y (T.rows.getD k default).km| ≤ T.xMaxN) :
    |blockB ℓ a (8768139331384 / 10 ^ 14) (1 / 10 ^ 40) i k
      - ((bmQ T i k (T.rows.getD i default).mmS (T.rows.getD k default).mmS
          (ckDot (T.rows.getD i default).y (T.rows.getD k default).km) : ℚ) : ℝ)| ≤ ((brU T : ℚ) : ℝ) := by
  obtain ⟨-, hpi1, hpi2, -, -, -, -, -, -, hlen⟩ := global_spec hG
  have Fi := rowFacts_all hC hA hlen hi
  have Fk := rowFacts_all hC hA hlen hk
  have hP := ckP_pos
  have h0 := aLoQ_pos
  have hmi := m_ball ha1 ha2 hG hC hA hi
  have hmk := m_ball ha1 ha2 hG hC hA hk
  have hX := X_ball ha1 ha2 hint hsup hμ hG hC hA hY hH hi hk
  have hpi := inv_pi_ball hpi1 hpi2
  have hgram := gramQ_eq (fun j hj => (rowFacts_all hC hA hlen hj).orthoKc)
    (fun j hj => (rowFacts_all hC hA hlen hj).diagKc) hi hk
  have hsplit : blockB ℓ a (8768139331384 / 10 ^ 14) (1 / 10 ^ 40) i k
      - ((bmQ T i k (T.rows.getD i default).mmS (T.rows.getD k default).mmS
          (ckDot (T.rows.getD i default).y (T.rows.getD k default).km) : ℚ) : ℝ)
      = (2 * a * coshQ i (a / 2) * coshQ k (a / 2)
          - ((aLoQ : ℝ) + aHiQ) * (((T.rows.getD i default).mmS : ℝ) / ckP) * (((T.rows.getD k default).mmS : ℝ) / ckP))
        + (a * (1 / Real.pi) * blockX ℓ a i k - ((aLoQ : ℝ) + aHiQ) / 2 * T.ipm
          * (((ckDot (T.rows.getD i default).y (T.rows.getD k default).km : ℤ) : ℝ) / (ckP : ℝ) ^ 3)) := by
    unfold blockB bmQ
    rw [hgram]
    split_ifs with h
    · unfold cmuQ; push_cast; ring
    · push_cast; ring
  rw [hsplit]
  have hc : (0 : ℝ) < (aLoQ : ℝ) + aHiQ := by linarith
  have hr2 : (0 : ℝ) ≤ (aHiQ : ℝ) - aLoQ := by linarith
  have hmR0 : (0 : ℝ) ≤ T.mR := (abs_nonneg _).trans hmi
  have hmMax : ∀ {j : ℕ} {r : CkRow}, RowFacts T j r → |(r.mmS : ℝ) / ckP| ≤ (T.mMaxN : ℝ) / ckP := by
    intro j r F
    rw [abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP]
    exact_mod_cast F.mmSLe
  -- `2a · m_i · m_k`
  have h2a : |2 * a - ((aLoQ : ℝ) + aHiQ)| ≤ (aHiQ : ℝ) - aLoQ := by rw [abs_le]; constructor <;> linarith
  have b1 := ball_mul h2a hmi
  have hR1 : ((ckR1 T : ℚ) : ℝ) = ((aLoQ : ℝ) + aHiQ) * T.mR + (T.mMaxN : ℝ) / ckP * ((aHiQ : ℝ) - aLoQ)
      + ((aHiQ : ℝ) - aLoQ) * T.mR := by unfold ckR1; push_cast; ring
  have b1' : |2 * a * coshQ i (a / 2) - ((aLoQ : ℝ) + aHiQ) * (((T.rows.getD i default).mmS : ℝ) / ckP)|
      ≤ ((ckR1 T : ℚ) : ℝ) := by
    rw [hR1]
    refine b1.trans ?_
    rw [abs_of_pos hc]
    have := mul_le_mul_of_nonneg_right (hmMax Fi) hr2
    linarith
  have hR1_0 : (0 : ℝ) ≤ ((ckR1 T : ℚ) : ℝ) := (abs_nonneg _).trans b1'
  have b2 := ball_mul b1' hmk
  have hT1 : ((ckT1 T : ℚ) : ℝ) = ((aLoQ : ℝ) + aHiQ) * ((T.mMaxN : ℝ) / ckP) * T.mR
      + (T.mMaxN : ℝ) / ckP * ((ckR1 T : ℚ) : ℝ) + ((ckR1 T : ℚ) : ℝ) * T.mR := by unfold ckT1; push_cast; ring
  have b2' : |2 * a * coshQ i (a / 2) * coshQ k (a / 2)
      - ((aLoQ : ℝ) + aHiQ) * (((T.rows.getD i default).mmS : ℝ) / ckP) * (((T.rows.getD k default).mmS : ℝ) / ckP)|
      ≤ ((ckT1 T : ℚ) : ℝ) := by
    rw [hT1]
    refine b2.trans ?_
    rw [abs_mul, abs_of_pos hc]
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmMax Fi) hc.le) hmR0
    have e2 := mul_le_mul_of_nonneg_right (hmMax Fk) hR1_0
    linarith
  -- `(a/π) · X`
  have ha' : |a - ((aLoQ : ℝ) + aHiQ) / 2| ≤ ((aHiQ : ℝ) - aLoQ) / 2 := by rw [abs_le]; constructor <;> linarith
  have b3 := ball_mul ha' hpi
  have hR3 : ((ckR3 T : ℚ) : ℝ) = ((aLoQ : ℝ) + aHiQ) / 2 * T.ipr + |(T.ipm : ℝ)| * (((aHiQ : ℝ) - aLoQ) / 2)
      + ((aHiQ : ℝ) - aLoQ) / 2 * T.ipr := by unfold ckR3; push_cast; ring
  have b3' : |a * (1 / Real.pi) - ((aLoQ : ℝ) + aHiQ) / 2 * T.ipm| ≤ ((ckR3 T : ℚ) : ℝ) := by
    rw [hR3]
    refine b3.trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith : (0 : ℝ) < ((aLoQ : ℝ) + aHiQ) / 2)]
  have hR3_0 : (0 : ℝ) ≤ ((ckR3 T : ℚ) : ℝ) := (abs_nonneg _).trans b3'
  have b4 := ball_mul b3' hX
  have hT3 : ((ckT3 T : ℚ) : ℝ) = |((aLoQ : ℝ) + aHiQ) / 2 * T.ipm| * T.xR
      + (T.xMaxN : ℝ) / (ckP : ℝ) ^ 3 * ((ckR3 T : ℚ) : ℝ) + ((ckR3 T : ℚ) : ℝ) * T.xR := by
    unfold ckT3; push_cast; ring
  have hxm : |((ckDot (T.rows.getD i default).y (T.rows.getD k default).km : ℤ) : ℝ) / (ckP : ℝ) ^ 3|
      ≤ (T.xMaxN : ℝ) / (ckP : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hP 3), div_le_div_iff_of_pos_right (pow_pos hP 3)]
    exact_mod_cast hxc
  have b4' : |a * (1 / Real.pi) * blockX ℓ a i k - ((aLoQ : ℝ) + aHiQ) / 2 * T.ipm
      * (((ckDot (T.rows.getD i default).y (T.rows.getD k default).km : ℤ) : ℝ) / (ckP : ℝ) ^ 3)|
      ≤ ((ckT3 T : ℚ) : ℝ) := by
    rw [hT3]
    refine b4.trans ?_
    have := mul_le_mul_of_nonneg_right hxm hR3_0
    linarith
  have hbr : ((brU T : ℚ) : ℝ) = ((ckT1 T : ℚ) : ℝ) + ((ckT3 T : ℚ) : ℝ) := by unfold brU; push_cast; ring
  rw [hbr]
  exact (abs_add_le _ _).trans (add_le_add b2' b4')

/-! ## Positivity -/

/-- Row `i` of the tables. -/
def ckRow (T : CertTables) (i : ℕ) : CkRow := T.rows.getD i default

/-- The normaliser `s_i`. -/
noncomputable def ckS (T : CertTables) (i : ℕ) : ℝ := ((ckRow T i).s : ℝ) / 2 ^ 64

/-- The matrices of `Ball.psd_of_cert`: `Ã/2^600`, `L/2^200`, `D/2^200`, and `E/2^600`. -/
noncomputable def ckAm (T : CertTables) (i k : ℕ) : ℝ := (symAt i k (ckRow T i) (ckRow T k) : ℝ) / 2 ^ 600
noncomputable def ckLm (T : CertTables) (i t : ℕ) : ℝ := ((ckRow T i).lrow.getD t 0 : ℝ) / 2 ^ 200
noncomputable def ckDm (T : CertTables) (t : ℕ) : ℝ := (T.D.getD t 0 : ℝ) / 2 ^ 200
noncomputable def ckE (T : CertTables) (i k : ℕ) : ℝ := (eZ T i k (ckRow T i) (ckRow T k) : ℝ) / 2 ^ 600

theorem symAt_swap (i k : ℕ) (ri rk : CkRow) (h : i = k → ri = rk) : symAt k i rk ri = symAt i k ri rk := by
  unfold symAt
  by_cases hik : i = k
  · subst hik
    obtain rfl := h rfl
    rfl
  · split_ifs with h1 h2 h2 <;> first | rfl | omega

theorem ckDot3_swap {l₁ l₃ : List ℤ} (l₂ : List ℤ) (h₁ : l₁.length ≤ 150) (h₃ : l₃.length ≤ 150) :
    ckDot3 l₃ l₂ l₁ = ckDot3 l₁ l₂ l₃ := by
  rw [ckDot3_eq_sum _ _ _ 150 h₁, ckDot3_eq_sum _ _ _ 150 h₃]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem ckE_swap {T : CertTables} (hlr : ∀ j, (ckRow T j).lrow.length ≤ 150) (i k : ℕ) : ckE T k i = ckE T i k := by
  unfold ckE eZ
  rw [symAt_swap i k (ckRow T i) (ckRow T k) (fun h => by rw [h]), ckDot3_swap T.D (hlr i) (hlr k)]
  by_cases h : i = k
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem sum_erase_fin (f : ℕ → ℝ) (i : Fin 150) :
    ∑ k ∈ (Finset.univ : Finset (Fin 150)).erase i, f k = ∑ t ∈ range 150, (if t = (i : ℕ) then 0 else f t) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_eq_sum_range (fun t => f t) 150]
  have : ∀ t, (if t = (i : ℕ) then 0 else f t) = f t - if t = (i : ℕ) then f t else 0 := by
    intro t; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (range 150) (i : ℕ) f, if_pos (Finset.mem_range.mpr i.isLt)]

theorem entry_spec {T : CertTables} (hE : ckEntries T = true) (hlen : T.rows.length = 150) {i k : ℕ} (hik : i ≤ k)
    (hk : k < 150) (hats : (ckRow T i).ats.length = 150 - i) :
    entryOK T i (ckRow T i) k ((ckRow T i).ats.getD (k - i) 0) (ckRow T k) = true := by
  have h1 := ckAll_spec (rowEOK T) default T.rows 0 hE i (by rw [hlen]; omega)
  rw [zero_add] at h1
  unfold rowEOK at h1
  have h2 := ckAll2_spec _ 0 default _ _ i h1 (k - i) (by rw [← ckRow, hats]; omega)
  rw [getD_drop, show i + (k - i) = k by omega] at h2
  exact h2

/-- **The normalised block is within `R` of `Ã`.** -/
theorem hat_ball {T : CertTables} {ℓ : ℝ → ℝ} {sup : ℚ} {μ : List ℚ}
    (hint : IntegrableOn ℓ (Set.Ioc (0 : ℝ) 130)) (hsup : ∀ τ ∈ Set.Ioc (0 : ℝ) 130, |ℓ τ| ≤ (sup : ℝ))
    (hμ : ∀ s < 639, ∫ τ in (0 : ℝ)..130, τ ^ (2 * s) * ℓ τ = ((μ.getD s 0 : ℚ) : ℝ))
    (hG : ckGlobal T sup = true) (hC : ckCols T = true) (hA : ckRowsA T = true) (hY : ckRowsY T = true)
    (hH : ckH T μ = true) (hE : ckEntries T = true) {i k : ℕ} (hi : i < 150) (hk : k < 150) :
    |ckS T i * ckS T k * blockB ℓ (RiemannHypothesis.WindowL2.halfWidth 4) (8768139331384 / 10 ^ 14)
        (1 / 10 ^ 40) i k - ckAm T i k| ≤ (T.RN : ℝ) / 2 ^ 600 := by
  obtain ⟨-, -, -, -, -, -, hRN, -, -, hlen⟩ := global_spec hG
  obtain ⟨ha1, ha2⟩ := halfWidth_mem'
  -- the case `i ≤ k`
  have main : ∀ i k, i ≤ k → k < 150 → |ckS T i * ckS T k * blockB ℓ (RiemannHypothesis.WindowL2.halfWidth 4)
      (8768139331384 / 10 ^ 14) (1 / 10 ^ 40) i k - ckAm T i k| ≤ (T.RN : ℝ) / 2 ^ 600 := by
    intro i k hik hk
    have hi : i < 150 := by omega
    have Fi := rowFacts_all hC hA hlen hi
    have Fk := rowFacts_all hC hA hlen hk
    have he := entry_spec hE hlen hik hk Fi.lenAts
    simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨hxc, hcent⟩ := he
    have hB := B_ball ha1 ha2 hint hsup hμ hG hC hA hY hH hi hk hxc
    have hsym : symAt i k (ckRow T i) (ckRow T k) = (ckRow T i).ats.getD (k - i) 0 := by simp [symAt, hik]
    have hcent' : |ckS T i * ckS T k * ((bmQ T i k (ckRow T i).mmS (ckRow T k).mmS
        (ckDot (ckRow T i).y (ckRow T k).km) : ℚ) : ℝ) - (((ckRow T i).ats.getD (k - i) 0 : ℤ) : ℝ) / 2 ^ 600|
        ≤ ((T.cent : ℚ) : ℝ) := by
      have h' := hcent
      have h'' : ((|((ckRow T i).s : ℚ) / ((2 ^ 64 : ℕ) : ℚ) * (((ckRow T k).s : ℚ) / ((2 ^ 64 : ℕ) : ℚ))
          * bmQ T i k (ckRow T i).mmS (ckRow T k).mmS (ckDot (ckRow T i).y (ckRow T k).km)
          - ((ckRow T i).ats.getD (k - i) 0 : ℚ) / ((2 ^ 600 : ℕ) : ℚ)| : ℚ) : ℝ) ≤ ((T.cent : ℚ) : ℝ) := by
        exact_mod_cast h'
      unfold ckS
      simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast] at h''
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h''
      exact h''
    have hs : ∀ {j : ℕ} {r : CkRow}, RowFacts T j r → (0 : ℝ) ≤ (r.s : ℝ) / 2 ^ 64 ∧
        (r.s : ℝ) / 2 ^ 64 ≤ (T.sMaxN : ℝ) / 2 ^ 64 := by
      intro j r F
      refine ⟨by positivity, (div_le_div_iff_of_pos_right (by positivity)).mpr ?_⟩
      exact_mod_cast F.sLe
    obtain ⟨si0, si1⟩ := hs Fi
    obtain ⟨sk0, sk1⟩ := hs Fk
    have hss : ckS T i * ckS T k ≤ ((T.sMaxN : ℝ) / 2 ^ 64) ^ 2 := by
      unfold ckS; rw [sq]; exact mul_le_mul si1 sk1 sk0 (si0.trans si1)
    have hss0 : 0 ≤ ckS T i * ckS T k := by unfold ckS; exact mul_nonneg si0 sk0
    have hbr0 : (0 : ℝ) ≤ ((brU T : ℚ) : ℝ) := (abs_nonneg _).trans hB
    have hRN' : ((T.sMaxN : ℝ) / 2 ^ 64) ^ 2 * ((brU T : ℚ) : ℝ) + T.cent ≤ (T.RN : ℝ) / 2 ^ 600 := by
      have : ((((T.sMaxN : ℚ) / ((2 ^ 64 : ℕ) : ℚ)) ^ 2 * brU T + T.cent : ℚ) : ℝ)
          ≤ (((T.RN : ℚ) / ((2 ^ 600 : ℕ) : ℚ) : ℚ) : ℝ) := by exact_mod_cast hRN
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] at this
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
      exact this
    unfold ckAm
    rw [hsym]
    set Bv := blockB ℓ (RiemannHypothesis.WindowL2.halfWidth 4) (8768139331384 / 10 ^ 14) (1 / 10 ^ 40) i k
    set bm : ℝ := ((bmQ T i k (ckRow T i).mmS (ckRow T k).mmS (ckDot (ckRow T i).y (ckRow T k).km) : ℚ) : ℝ)
    have hB' : |Bv - bm| ≤ ((brU T : ℚ) : ℝ) := hB
    have e : ckS T i * ckS T k * Bv - (((ckRow T i).ats.getD (k - i) 0 : ℤ) : ℝ) / 2 ^ 600
        = ckS T i * ckS T k * (Bv - bm) + (ckS T i * ckS T k * bm - (((ckRow T i).ats.getD (k - i) 0 : ℤ) : ℝ) / 2 ^ 600) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hss0]
    have t1 : ckS T i * ckS T k * |Bv - bm| ≤ ((T.sMaxN : ℝ) / 2 ^ 64) ^ 2 * ((brU T : ℚ) : ℝ) :=
      mul_le_mul hss hB' (abs_nonneg _) (by positivity)
    linarith
  rcases le_total i k with h | h
  · exact main i k h hk
  · have := main k i h hi
    have hlr : ∀ j, (ckRow T j).lrow.length ≤ 150 := fun j => by
      rcases lt_or_ge j 150 with hj | hj
      · show (T.rows.getD j default).lrow.length ≤ 150
        rw [(rowFacts_all hC hA hlen hj).lenLrow]; omega
      · unfold ckRow; rw [List.getD_eq_default _ _ (by omega)]; simp [default]
    have hsw : ckAm T k i = ckAm T i k := by
      unfold ckAm; rw [symAt_swap i k _ _ (fun h => by unfold ckRow; rw [h])]
    rw [blockB_comm, hsw, mul_comm (ckS T k)] at this
    exact this

theorem eZ_cast {T : CertTables} (hlr : ∀ j, (ckRow T j).lrow.length ≤ 150) (i k : Fin 150) :
    ckAm T i k - (if i = k then (T.rhoN : ℝ) / 2 ^ 600 else 0) - ∑ t : Fin 150, ckLm T i t * ckDm T t * ckLm T k t
      = ckE T i k := by
  unfold ckAm ckLm ckDm ckE eZ
  rw [Fin.sum_univ_eq_sum_range (fun t => ((ckRow T i).lrow.getD t 0 : ℝ) / 2 ^ 200 * ((T.D.getD t 0 : ℝ) / 2 ^ 200)
    * (((ckRow T k).lrow.getD t 0 : ℝ) / 2 ^ 200)) 150, ckDot3_eq_sum _ _ _ 150 (hlr i)]
  have hite : (if i = k then (T.rhoN : ℝ) / 2 ^ 600 else 0)
      = ((if (i : ℕ) = k then (T.rhoN : ℤ) else 0 : ℤ) : ℝ) / 2 ^ 600 := by
    by_cases h : i = k
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]; simp
  rw [hite, Int.cast_sub, Int.cast_sub, sub_div, sub_div, Int.cast_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  push_cast
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add]

/-- **Positivity of the block from the checks**, for any minorant `ℓ` with the three facts. -/
theorem block_psd_of_checks (T : CertTables) {ℓ : ℝ → ℝ} (sup : ℚ) (μ : List ℚ)
    (hint : IntegrableOn ℓ (Set.Ioc (0 : ℝ) 130))
    (hsup : ∀ τ ∈ Set.Ioc (0 : ℝ) 130, |ℓ τ| ≤ (sup : ℝ))
    (hμ : ∀ s < 639, ∫ τ in (0 : ℝ)..130, τ ^ (2 * s) * ℓ τ = ((μ.getD s 0 : ℚ) : ℝ))
    (hcheck : certCheck T sup μ = true) :
    ∀ d : Fin 150 → ℝ, 0 ≤ ∑ i, ∑ k, d i * d k *
      blockB ℓ (RiemannHypothesis.WindowL2.halfWidth 4) (8768139331384 / 10 ^ 14) (1 / 10 ^ 40) i k := by
  simp only [certCheck, Bool.and_eq_true] at hcheck
  obtain ⟨hG, hC, hA, hY, hH, hE, hD⟩ := hcheck
  obtain ⟨-, -, -, -, -, -, -, hrho, hDnn, hlen⟩ := global_spec hG
  have hlr : ∀ j, (ckRow T j).lrow.length ≤ 150 := fun j => by
    rcases lt_or_ge j 150 with hj | hj
    · show (T.rows.getD j default).lrow.length ≤ 150
      rw [(rowFacts_all hC hA hlen hj).lenLrow]; omega
    · unfold ckRow; rw [List.getD_eq_default _ _ (by omega)]; simp [default]
  have key := psd_of_cert (n := 150)
    (fun i k => ckS T i * ckS T k * blockB ℓ (RiemannHypothesis.WindowL2.halfWidth 4) (8768139331384 / 10 ^ 14)
      (1 / 10 ^ 40) i k)
    (fun i k => ckAm T i k) (fun _ _ => (T.RN : ℝ) / 2 ^ 600) (fun i t => ckLm T i t)
    (fun _ => (T.rhoN : ℝ) / 2 ^ 600) (fun t => ckDm T t)
    (fun i k => hat_ball hint hsup hμ hG hC hA hY hH hE i.isLt k.isLt) ?_ ?_ ?_
  · intro d
    have hs : ∀ i : Fin 150, ckS T i ≠ 0 := fun i => by
      unfold ckS
      have h1 := (rowFacts_all hC hA hlen i.isLt).sPos
      have h2 : (0 : ℝ) < ((T.rows.getD i default).s : ℝ) := by exact_mod_cast h1
      exact (div_pos h2 (by positivity)).ne'
    refine (key (fun i => d i / ckS T i)).trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_))
    have := hs i
    have := hs k
    field_simp
  · intro i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (150 * T.RN : ℝ) ≤ T.rhoN := by exact_mod_cast hrho
    have h2 : (150 : ℝ) * ((T.RN : ℝ) / 2 ^ 600) ≤ (T.rhoN : ℝ) / 2 ^ 600 := by
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast h1)
    push_cast at h2 ⊢
    linarith
  · intro t
    exact div_nonneg (by exact_mod_cast all_getD_nonneg T.D hDnn t) (by positivity)
  · intro i
    have hd := eZ_cast hlr i i
    rw [if_pos rfl] at hd
    rw [hd]
    calc ∑ k ∈ Finset.univ.erase i, _ = ∑ k ∈ Finset.univ.erase i, 2 * |ckE T i k| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [eZ_cast hlr i k, eZ_cast hlr k i, ckE_swap hlr i k]
          ring
      _ ≤ 2 * ckE T i i := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hdom := ckAll_spec (rowDOK T) default T.rows 0 hD i (by rw [hlen]; exact i.isLt)
          simp only [rowDOK, decide_eq_true_eq] at hdom
          rw [ckSumI_eq _ default T.rows 0, hlen] at hdom
          simp only [zero_add] at hdom
          have hdom' : ((∑ t ∈ range 150, (if t = (i : ℕ) then 0
              else |eZ T i t (T.rows.getD i default) (T.rows.getD t default)|) : ℤ) : ℝ)
              ≤ (eZ T i i (T.rows.getD i default) (T.rows.getD i default) : ℝ) := by exact_mod_cast hdom
          rw [sum_erase_fin (fun t => |ckE T i t|) i]
          have e : ∀ t, (if t = (i : ℕ) then (0 : ℝ) else |ckE T i t|)
              = ((if t = (i : ℕ) then 0 else |eZ T i t (T.rows.getD i default) (T.rows.getD t default)|) : ℤ)
                / 2 ^ 600 := by
            intro t
            unfold ckE ckRow
            split_ifs <;> simp [abs_div]
          simp_rw [e]
          rw [← Finset.sum_div, ← Int.cast_sum]
          unfold ckE ckRow
          exact (div_le_div_iff_of_pos_right (by positivity)).mpr hdom'

/-- **The level-4 block is positive semidefinite**, from the minorant's three facts and the kernel's checks on the tables. -/
theorem block_psd_of_data (T : CertTables) (glob : List ℚ) (ps : List Piece) (μ : List ℚ) (sup : ℚ)
    (hint : MeasureTheory.IntegrableOn (evalList glob ps) (Set.Ioc (0 : ℝ) 130))
    (hsup : ∀ τ ∈ Set.Ioc (0 : ℝ) 130, |evalList glob ps τ| ≤ (sup : ℝ))
    (hμ : ∀ s < 639, ∫ τ in (0 : ℝ)..130, τ ^ (2 * s) * evalList glob ps τ = ((μ.getD s 0 : ℚ) : ℝ))
    (hcheck : certCheck T sup μ = true) :
    ∀ d : Fin 150 → ℝ, 0 ≤ ∑ i, ∑ k, d i * d k *
      blockB (evalList glob ps) (RiemannHypothesis.WindowL2.halfWidth 4) (8768139331384 / 10 ^ 14)
        (1 / 10 ^ 40) i k :=
  block_psd_of_checks T sup μ hint hsup hμ hcheck

/-- `certCheck` from its seven parts (each evaluated by its own kernel check). -/
theorem certCheck_of {T : CertTables} {sup : ℚ} {μ : List ℚ} (h1 : ckGlobal T sup = true) (h2 : ckCols T = true)
    (h3 : ckRowsA T = true) (h4 : ckRowsY T = true) (h5 : ckH T μ = true) (h6 : ckEntries T = true)
    (h7 : ckDom T = true) : certCheck T sup μ = true := by
  simp [certCheck, h1, h2, h3, h4, h5, h6, h7]

end RH.LevelFour.KernelBlock
