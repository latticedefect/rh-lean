# Independent V208 review

**PASS at the stated necessary-support scope, with no corrections.**
Reviewer `/root/v208_review` is not any author (`/root`,
`/root/v208_coordinates`, `/root/v208_lattice`).

`actual_mmp_primitive_coprime_obstruction` retains prime p!=2,3,
n=p^e>=5, arbitrary m>=1 coprime n, actual complete ShellIndex i,j,
and the original witness latticeVec c=i.1 with some c_k not divisible by p.
Full `V205.linkedTransport false false`, at literal physical k/12 and exact
scales n,m, forces support in (0,7),(3,6),(1,5), or (2,4). The partner has
no primitivity or prime-power assumption.

I inspected all candidate sources, actual definitions and compiled types.
V205 supplies the exact mmp cuts. The new cm6 norm-sign entry and positivity
exclude both opposite-cut cases; negative cm2 entries give the cross products.
The literal lattice splits recover **2*c on A** and **6*c on B**, explaining
the prime exclusions. Coprimality and original p-local nondivisibility give
n-divisibility of the opposite block. Both square bounds are <=4n; n>=5
forces that block to vanish and exact linear equations yield the four planes.
No external calculation or unproved substantive supplier is a premise.

`actual_nontrivial_primitive_coprime_obstruction` combines this result with
accepted V206 false,true and V207 true,false. Its explicit
`s2=false ∨ s3=false` excludes all-positive true,true. The three Boolean
cases preserve identical original-shell hypotheses. Prior reviews are
unchanged; both imported endpoints were rebuilt and compiled-inspected.

The fresh offline Lean 4.28.0 build passes 14 targets at default limits.
Every source/object/log triple matches the author; 251 baseline identities
and 26 immutable pins match. Inspection covers 37 public types, 134 suppliers,
26 definitions, and all 57 owned constants (0 private, 20 generated).
All 217 axiom records use only `propext`, `Classical.choice`, `Quot.sound`.
The 40-member author freeze remains
`5f8d07c0f9881853a50ff79eb37108f536f77f76426a4218f85e9d9728d6b230`.

[Validation](VALIDATION.json), [semantic details](SEMANTICS.json),
[compiled inspection](Inspect.log), [commands](COMMANDS.json) and
[review freeze](REVIEW_FREEZE.json) retain source-matched evidence.

This proves necessary support only: no sufficiency, identity-profile,
all-positive, exceptional-prime or imprimitive classification, signed bound,
or RH implication. Actual height and V200 transfer remain proved.
No reviewer jobs or successor remain. Root owns acceptance and integration.
