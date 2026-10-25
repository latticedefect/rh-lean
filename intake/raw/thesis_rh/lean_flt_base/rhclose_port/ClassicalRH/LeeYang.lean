import ClassicalRH.LeeYang.Proof
import ClassicalRH.LeeYang.Full
import ClassicalRH.LeeYang.Asano
import ClassicalRH.LeeYang.NSpin
import ClassicalRH.LeeYang.Close
import ClassicalRH.LeeYang.NSpinFull

/-!
# `ClassicalRH.LeeYang` — the Lee–Yang / Asano library, imported wholesale (2026-09-03)

Verbatim port of `thesis_final/lean/Framework/Vendored/LeeYang{Proof,Full,Asano,NSpinFull,NSpin,Close}.lean`
(namespaces rewritten `Framework.Vendored.LeeYangX ↦ ClassicalRH.LeeYang.X`, nothing else touched).
Dependency map: `Proof` (Mathlib only) ← `Full`, `Asano`, `NSpin`, `Close`; `NSpinFull` ← `Proof`, `Full`.
Known: `NSpinFull` carries ONE `sorry` (Ruelle's A2, the partition function = iterated Asano contraction);
everything else is sorry-free per its own body. The umbrella exists so the library is imported whole.
-/
