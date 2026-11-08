# Independent package review — PASS

The V176 publication passes independent package and build-evidence review.
This review checks source selection, portability, compilation evidence and
axiom coverage. It adds no mathematics and does not claim RH is proved.

## Source and scope

All 462 retained Lean sources match their original bytes. The 459 main sources
include 90 legacy components checked through their established merged contexts;
Prime adds three sources. All 1,929 original source/evidence identities were
compared with the source workspace. The portable verifier covers 145 claims,
531 seeds, five recovered sign groups, three RH interfaces, 16 signed-map rows,
18 structural rows, 14 ascent rows and the 16 current lookup sources.

The 76 legacy Generations components independently reconstruct its merged
source exactly. Modern modules, legacy bundles and colliding release audits
use isolated contexts. The actual-height connection, V176 identity, explicit
conditional inputs and three open RH obligations remain distinct. Prime's
example remains V127-era software and finite-program evidence.

Five historical JSON exports have six disclosed readable SHA-256 annotations.
Each flagged value was independently matched to its referenced original file.
Independent forward and inverse reconstruction checked both hashes and exact
original bytes; no proof source changed. See the
[metadata disclosure](../evidence/DERIVED_METADATA_EXPORTS.json).

## Fresh build and audits

All **369 main plus 3 Prime targets pass with zero warnings**. The reviewer
independently checked every fresh object and compiler-log hash, all 261
complete-audit source/log pairs, all 654 retained archive files, and all 634
actual artifacts recorded as omitted before publication.

The full coverage is **8,993 module constants**. The logs contain 9,816 original
named reports and 6,680 individual complete reports. The remaining 2,313 legacy
roots use one aggregate union; its 739 original named reports are retained.
Only `propext`, `Classical.choice` and `Quot.sound` occur.

The aggregate uses the pinned official Lean collector with one shared visited
state over every actual Generations module constant, without filtering private
or generated names. Independent inspection of the official implementation and
generated audit confirms that this computes the union of all root dependencies.
The parser-only continuation and interrupted redundant audit remain disclosed;
source compilation, objects and original logs were preserved and rechecked.

The exact Lean commit and all nine dependency revisions match the lock, and
tracked dependency files are clean. Full compilation used the pinned offline
Linux ARM64 image and CPU verification. Published Lake configuration resolved
in an independent temporary root with locked packages. A fresh dependency
download or second full native-host build was not performed.

## Portable checkout and security

Default `tools/resume.py` and optimized-Python source verification independently
pass from an extracted Git tree containing no source workspace, build objects,
dependency cache or local staging. The default entry point checks archived
build evidence separately from executing a new Lean build. Corrupted sources
and a falsely complete subset build are rejected by negative checks.

The 16 Prime software tests, 21 exact checks and byte-identical re-emission of
the 85-check Lean example have matching logs. This does not establish universal
compiler correctness. Current documentation and handoff links resolve.

The final staged secret scan, including fresh build logs, reports no leaks.
Security hooks, scanner configuration and workflow are unchanged. Hash-pinned
sources/evidence disable Git newline conversion. Final review records will be
restaged and the extracted-tree checks repeated before publication.

The exact checked files, hashes, limitations and review results are recorded in
[publication-review.json](../evidence/publication-review.json).
