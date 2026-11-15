# V313 independent Lean review (Claude, non-author)

Reviewer: fresh Claude rh:reviewer under lead session a3ae392c-6f20-483a-90bf-fe50c31b6c1b. I wrote neither the scope (Antigravity) nor the Lean (Codex).
Date: 2026-11-13.

## Verdict: PASS at the stated scope

Scope: exact block and zone bookkeeping over canonical V282/V298 (with V307/V308/V312 suppliers). It is a structural helper only. It gives no signed estimate and makes no V305 or RH claim. The V305 premise and every RH node stay open.

## Pins verified
- FREEZE.json sha256 844d9537e35ff9b0d0f81a8b718928c3060a6214c77bff1f9c3061dae1674358 (matches)
- Scope V1 f74bbc5fec90bfa0064339d10540e617d70f7742b8f9b1f531c7b7b65c1fb1de. Erratum V2 a69a7d07ea4342ac4eb13d9fafedddfda5d28547ea0af4d5745444c331b5580c. The erratum changes prose only, and no declaration is altered.
- Sources: OctaveWindows 33f87c1b…, Zones 9fef35b3…, DyadicZones d310bc4a…, Audit dcb74ba7…, check.py a9733b89…, INPUTS.json fda7a110…. All match FREEZE.
- Author evidence: BUILD_RESULT ea71a56e…, AXIOM_AUDIT 532a7788…

## Statement fidelity
- 61/61 scoped theorems: I parsed each signature from the scope's lean blocks and compared it, whitespace-normalised, against the `example : ∀ … := @name` in V313Audit.lean. The only normalisation was `(h… :` ≡ `(_h… :`. All 61 are literal matches. That includes the closed witness `activeDivisors_noncontiguous_witness`. No hypothesis was added and no guard was weakened.
- 18/18 scoped definitions (winLo through control, including zetaGtOne := V295.zetaAF - 1) appear verbatim in the owned sources.
- Imports are MomentTransfer, ColumnIdentities and V312SignZones, so the canonical V282.blk, V298.ktilde/Dtilde/progression, V307.halfMass/invMass and V308.column are used.
- A grep found no sorry, admit, axiom, native_decide, set_option, unsafe, implemented_by or extern.

## Checker adaptation
The isolated `supplier-objects` staging copies only the 35 hash-pinned supplier .olean files (sources and objects pinned in INPUTS.json and checked) onto LEAN_PATH. This changes which files can be resolved. It does not change what is proved. The checker also rejects direct dependencies outside the pinned suppliers.

## Fresh rebuild (rerun, not reused)
I ran rh_collab under task v313-review, with 12 GB and 2 threads, into .build/v313-claude-review. The wrapper exited 0 with status PASS and a peak of about 0.97 GB.
- Objects are identical to FREEZE: OctaveWindows 224201d3…, Zones 1864860e…, DyadicZones 2ceffb6d…, Audit 9bf389c5…
- Owned-module logs are empty (e3b0c442…). The V313Audit.log is byte-identical to the author's (0478707c…).
- The axiom union across 258 records is {propext, Classical.choice, Quot.sound}. No sorryAx appears.

## Open suppliers
None is introduced. The parent V305 supplier stays open.
