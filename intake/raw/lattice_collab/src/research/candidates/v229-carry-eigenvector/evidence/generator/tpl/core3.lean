
/-! ### Words in the automorphisms -/

def applyWord (w : List ℕ) (v : V8) : V8 := w.foldl (fun v l => genV l v) v

theorem toVec_genV (l : ℕ) (v : V8) : (genV l v).toVec = genZ l v.toVec := by
  simp only [genZ, ofVec_toVec]

theorem inv_applyWord {P : VecZ → Prop} (hP : AutInv P) :
    ∀ (w : List ℕ) (v : V8), P (applyWord w v).toVec ↔ P v.toVec
  | [], _ => Iff.rfl
  | l :: w, v => by
    show P (applyWord w (genV l v)).toVec ↔ _
    rw [inv_applyWord hP w, toVec_genV]
    exact hP _ (genZ_pair l) _

/-! ### Nat-pair encoding for fast word evaluation (value `p - m` per coordinate) -/

structure W8 where
  p0 : ℕ
  m0 : ℕ
  p1 : ℕ
  m1 : ℕ
  p2 : ℕ
  m2 : ℕ
  p3 : ℕ
  m3 : ℕ
  p4 : ℕ
  m4 : ℕ
  p5 : ℕ
  m5 : ℕ
  p6 : ℕ
  m6 : ℕ
  p7 : ℕ
  m7 : ℕ
  deriving DecidableEq

def decV (x : W8) : V8 :=
  ⟨(x.p0 : ℤ) - x.m0, (x.p1 : ℤ) - x.m1, (x.p2 : ℤ) - x.m2, (x.p3 : ℤ) - x.m3,
    (x.p4 : ℤ) - x.m4, (x.p5 : ℤ) - x.m5, (x.p6 : ℤ) - x.m6, (x.p7 : ℤ) - x.m7⟩

def toW (v : V8) : W8 :=
  ⟨v.a0.toNat, (-v.a0).toNat, v.a1.toNat, (-v.a1).toNat, v.a2.toNat, (-v.a2).toNat,
    v.a3.toNat, (-v.a3).toNat, v.a4.toNat, (-v.a4).toNat, v.a5.toNat, (-v.a5).toNat,
    v.a6.toNat, (-v.a6).toNat, v.a7.toNat, (-v.a7).toNat⟩

theorem decV_toW (v : V8) : decV (toW v) = v := by
  ext <;> simp only [decV, toW] <;> exact Int.toNat_sub_toNat_neg _
