import Mathlib
open Filter Topology
example : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
example : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
example (x : ℝ) : |Real.arctan x| ≤ |x| := Real.abs_arctan_le_abs
