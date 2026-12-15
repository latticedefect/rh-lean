# erh_bridge: the ERH bridge file, closed on the tree

Tom, 14 Dec 2026: "we know how to glue the geometry and extrended RH", with the bridge file pasted in chat.

Module: `Vendor/Whole/Dec14/ERHBridge/ERHBridge.lean`, namespace `RH.ERHBridge`, 12 theorems, standard axioms
(`axioms.out`), no sorry, no native_decide. No receipt: this is a bridge between statements.

## How it went in

Ported raw under `RH.ERHBridge`. The pasted `#print axioms` lines are dropped, and the mis-decoded UTF-8
(`AlpÃ¶ge`, `â„‚`, …) is restored. The file has its own `ERHBridge` namespace, which would repeat the wrapper's name,
so `linter.dupNamespace` is switched off. The bridge's proofs compiled unchanged on the pin.

## Added on the tree

- `fc_of_openai`, `fc_all`: Formal Conjectures' ERH (zeros of every continuation in the strip `0 < re s < 1`) holds
  for every number field `K : Type`. The source is OpenAI's `dedekindZeta_criticalLine` (`Ports/OpenaiErh`, the same
  theorem behind the tree's RH root): an entire `g = (s − 1) ζ_K` with `g 1 ≠ 0` and every strip zero on the line.
  `g / (s − 1)` is a continuation, and the bridge's identity theorem carries its zeros to every continuation.
- `oai_challenge_all`: the OpenAI challenge statement holds for every `K : Type` (it is literally the same Prop).
- `green93`: Green's problem 93, the Breuillard–Varjú variant, holds.
- `statement_iff_port`: the bridge's copy of Alpöge's ERH statement is the tree's port of it.

## Not closed here

Alpöge's statement and the CM form also put every zero with `re s ≥ 1` on the line, i.e. `ζ_K(s) ≠ 0` for
`re s ≥ 1`, `s ≠ 1`. OpenAI's theorem covers the strip only, and neither Mathlib nor the tree has the nonvanishing on
`re s ≥ 1` for Dedekind zeta.

Andrew Sutherland's verification report (https://math.mit.edu/~drew/alpoge-anon-claude/, last updated 14 Dec 2026)
lists Alpöge's ERH statement among the 41 statements proved in the Alpöge–Anonymous–Claude projects (project
`zeros`). Those projects are on Lean v4.34.1 and Mathlib `d13f23b7`; the tree is on v4.33.1 and `0df444a`, and
nothing from them is in the tree.

## Since 14 Dec: the hypothesis is verified outside the tree

Sutherland's report lists the Alpöge statement this module takes as hypothesis among the 41 proved in the
Alpöge–Anonymous–Claude projects (Lean v4.34.1, not in this tree). `RH.AlpogeVerified` bundles the verified statements
as one hypothesis, `Verified`, and states what they close; the record with hashes is
`intake/raw/plans_2026-12-14/alpoge_verified/NOTES.md`.
