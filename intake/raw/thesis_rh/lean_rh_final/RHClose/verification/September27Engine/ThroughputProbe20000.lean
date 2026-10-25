/-!
Kernel throughput probe (2026-09-27): `20000` multiply-add-shift steps on 100-bit integers, bottom-up structural
recursion, checked by `decide +kernel`. Expected value from `throughput_probe_values.py`.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace RHClose.Verification.September27Engine.ThroughputProbe20000

def step (n acc : Nat) : Nat :=
  acc + (((n * 123456789012345678901234567890123 + 987654321098765432109876543210987) *
    (n * 192837465564738291019283746556473 + 564738291019283746556473829101928)) >>> 100)

def run : Nat → Nat
  | 0 => 0
  | n + 1 => step n (run n)

theorem run_eq : run 20000 = 50118595383285946340741023068582582725224300248 := by decide +kernel

end RHClose.Verification.September27Engine.ThroughputProbe20000
