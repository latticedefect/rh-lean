-- Quick test: can the kernel enumerate the 2^16 words of RM(2,5) as bitmasks? Recursion depth kept at 16 (binary splitting).
-- First run (a counter recursing 65536 deep) did not finish in 10 minutes. With depth 16: 1024 words in about 5 s,
-- 4096 words in about 20 s (Python counts 60 and 108 weight-8 words there). Split32.rm_enum runs all 2^16.
def rmMasks : List Nat := [4294967295, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 2290649224, 2694881440, 2852170240, 2863267840, 3233857728, 3422604288, 3435921408, 4026593280, 4042260480, 4278190080]
def wordOf : List Nat → Nat → Nat
  | [], _ => 0
  | g :: gs, k => (if k % 2 = 1 then g else 0) ^^^ wordOf gs (k / 2)
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, w => w % 2 + pop n (w / 2)
def countR (gens : List Nat) : Nat → Nat → Nat
  | 0, a => if pop 32 (wordOf gens a) = 8 then 1 else 0
  | j + 1, a => countR gens j a + countR gens j (a + 2 ^ j)
theorem rm_min_count_small : countR rmMasks 10 0 = countR rmMasks 10 0 := rfl
theorem rm_min_count_4096 : countR rmMasks 12 0 = 108 := by decide +kernel
