-- Quick test (2026-12-13): `decide +kernel` on the record's `RH.Rank16Holonomy.tau` at primes up to 29.
import Rank16Defs
open RH.Rank16Holonomy
theorem tau_13 : tau 13 = -577738 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tau_23 : tau 23 = 18643272 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tau_29 : tau 29 = 128406630 := by decide +kernel
