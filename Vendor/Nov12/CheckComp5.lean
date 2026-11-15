-- VENDORED from intake/raw/plans_2026-11-12/qi_level_five/CheckComp5.lean@e643e325 (whole file; commit e643e325, plans 2026-11-12/qi level five: CheckComp5): the module laid out at Gate A as Plans.Nov12.CheckComp5, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov11.CheckComp

-- rh-lean's own. The rational computation of the PFLevelK 5 checker (no proofs here): the transliteration of
-- `checker_proto.py`. Level 4's checker (`CheckComp`, `RH.QiCheck`) supplies the interval arithmetic, cos/sin, `kLow`,
-- `expUp` and the parts `partK`, `partL4`, `partC1`, `encCS4`; level 5 adds the sharper sech part, the term
-- `−W log 2 cos(τ log 4)`, the photon at `log 5` and the 14-term cosine sum.
set_option autoImplicit false

namespace RH.QiCheck5

open RH.QiCheck

def LOG5L : ℚ := 160943791 / 10 ^ 8
def LOG5H : ℚ := 1609437914 / 10 ^ 9
def LOG5M : ℚ := 1609437912 / 10 ^ 9

/-- The photon coefficient `c′` (the certificate's `c = c′ √5/2`). -/
def cCp : ℚ := -135981 / 1000000
def cS5 : List ℚ := [829719 / 500000, 904719 / 500000, 1104719 / 500000, 1354719 / 500000, 1579719 / 500000,
  1779719 / 500000, 2279719 / 500000, 2779719 / 500000, 2979719 / 500000, 3479719 / 500000, 3704719 / 500000,
  4179719 / 500000, 4404719 / 500000, 4804719 / 500000]
def cD5 : List ℚ := [55422023 / 250000, -306609841 / 1000000, 11976457 / 125000, 631219 / 1000000,
  -6066697 / 250000, 15535153 / 1000000, -871749 / 250000, 3616073 / 1000000, -370181 / 125000, 1347817 / 1000000,
  -184497 / 200000, 39847 / 125000, -6639 / 40000, 9627 / 500000]

/-- The terms `(d_j, s_j)`. -/
def cDS5 : List (ℚ × ℚ) := cD5.zip cS5

/-- The cosine-sum part on a piece with centre `t` and radius `r`: second-order centred form. -/
def cosPart5 (t r : ℚ) : ℚ :=
  let S0 := (cDS5.map (s0f t)).sum
  let S1l := (cDS5.map fun ds => (s1f t ds).1).sum
  let S1h := (cDS5.map fun ds => (s1f t ds).2).sum
  let corr := (cDS5.map (corrf t r)).sum
  dn S0 - r * max |S1l| |S1h| - up corr

/-- The `W π sech(πτ)` part (`0` for `b > 2`), with `cosh x ≤ (eˣ + 1/(1 + x + x²/2))/2`. -/
def partSech5 (a b : ℚ) : ℚ :=
  if b ≤ 2 ∧ expGuard (PIH * b) = true then
    Wq a * dn (PIL / ((expUp (PIH * b) + 1 / (1 + PIH * b + (PIH * b) ^ 2 / 2)) / 2))
  else 0

/-- The `−W log 2 cos(τ log 4)` part. -/
def partC4 (a b : ℚ) : ℚ := -(imul (imul (LOG2L, LOG2H) (Wq a, Wq b)) (encCS4 a b).1).2

/-- Enclosures of `cos(τ log 5)`, `sin(τ log 5)` on `[a, b]`. -/
def encCS5 (a b : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let cs := cosSin ((a + b) / 2 * LOG5M)
  let rad := (b - a) / 2 * LOG5H + (a + b) / 2 * (2 / 10 ^ 9)
  (clamp (cs.1.1 - rad, cs.1.2 + rad), clamp (cs.2.1 - rad, cs.2.2 + rad))

/-- An enclosure of `cos(τ log 5) + 3τ sin(τ log 5)` on `[a, b]`. -/
def encP5 (a b : ℚ) : ℚ × ℚ :=
  let C5 := (encCS5 a b).1
  let tS := imul (a, b) (encCS5 a b).2
  (dn (C5.1 + 3 * tS.1), up (C5.2 + 3 * tS.2))

/-- The photon part `c′ (τ² + ¼)(cos(τ log 5) + 3τ sin(τ log 5))`. -/
def partPh5 (a b : ℚ) : ℚ := (imul (imul (cCp, cCp) (Qq a, Qq b)) (encP5 a b)).1

/-- The rational lower bound of the level-5 certificate function on `[a, b]`. -/
def pieceLB5 (a b : ℚ) : ℚ :=
  partK a b + partSech5 a b + partL4 a + partC1 a b + partC4 a b + partPh5 a b + cosPart5 ((a + b) / 2) ((b - a) / 2)

/-- The checks on one piece. -/
def checkPiece5 (p : ℚ × ℚ) : Bool :=
  decide (0 ≤ p.1) && decide (p.1 < p.2) && decide (p.2 ≤ 25) && decide ((p.2 - p.1) / 2 * (4804719 / 500000) ≤ 1)
    && decide (0 < pieceLB5 p.1 p.2)

end RH.QiCheck5
