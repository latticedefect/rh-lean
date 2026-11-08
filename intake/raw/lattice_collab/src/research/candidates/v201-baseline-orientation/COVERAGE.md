# V201 complete shell enumeration and exact cardinalities

Author candidate is Lean checked; root combined validation and fresh independent
review remain required before promotion. No RH or signed-height assertion follows.

`ShellEnumeration.lean` enumerates the complete original `V171.FrameShell n`
for every natural n. `headList` contains exactly the signed integer coordinates
at the chosen common parity whose square fits the remaining budget. `squareList`
recurses on dimension and subtracts the exact nonnegative integer square.
`mem_squareList` is an iff with the exact squared norm and coordinate parity;
its separate nodup proof retains every coordinate order and sign once.

`frameList` takes both parity classes and filters by the original eight-column
`FrameAdmissible` reconstruction divisibilities. Original admissibility implies
common parity by the existing exact integer-frame reconstruction. Consequently
`mem_frameList` is an iff with precisely `FrameShell n`'s original predicate,
without an assumed table, finite sample or cached coverage premise. `frameFinset`
uses the certified nodup list directly, without executable deduplication.
`frameFinsetEquiv`, followed by the existing complete `shellFrameEquiv`, gives
actual original shell cardinality and arbitrary finite-sum transport.

For efficient exact evaluation, `frameAdmissible_iff_sum_four` proves that under
common parity all reconstruction conditions are equivalent to divisibility of
the coordinate sum by four. The scalar `residueCount` recursion is proved equal
to the corresponding list filter length before any concrete evaluation.
Default-limit `decide +kernel` then gives both exact cardinalities:

- `frameList_two_length`, `shell_card_two`, `shellCard_two`: **2160**.
- `frameList_three_length`, `shell_card_three`, `shellCard_three`: **6720**.

Integration APIs also include `shell_sum_eq_frameFinset_sum`,
`shell_indicator_sum_eq_filter_length` (natural indicators), and
`shell_indicator_real_sum_eq_filter_length` (real indicators).
`filter_admissible_squareList` exposes the proved cheap reconstruction filter
for root's separately owned scalar/transverse counts. All theorem names above
are in `DesertOctavian.V201`.

Final source SHA256:
`631b28e6ef85a657a8ea5a2bc6a9a76206cd7d810d0fe71ec553082279ad49e1`.
Fresh module-name-preserving compile: `.build/v201-coverage-work/083811.log`,
**PASS, 42.936 seconds**, default limits, no warnings. The complete defining-module
audit `.build/v201-coverage-work/083904.log` covers all **93** constants, including
private/generated constants, with exactly the allowed standard axiom union
`propext`, `Classical.choice`, `Quot.sound`. No missing or forbidden records.
The detailed source/object/log identities and audit records are in
`.build/v201-coverage-work/RESULT.json`.

Pinned offline image and unchanged accepted upstream are recorded there. The
root's production checker will reverify all input identities and rebuild the
combined candidate; this standalone author check does not replace that gate.

Diagnostics are retained as timestamped `.lean`/`.log` pairs in
`.build/v201-coverage-work/`. The full direct-list cardinality trial also passed
(`083024.log`) but took roughly four to five minutes. The selected residue-count
proof reduces the final complete module build to about forty seconds. Earlier
proof-development errors and scratch sources remain preserved; none is an
import of the selected candidate. There are no live coverage build jobs.

Exact next action: root consumes the above cardinalities and transport APIs for
its actual preserving lower/upper filter bounds, then runs combined validation
and independent intended-object review. No coverage/count input remains open.
