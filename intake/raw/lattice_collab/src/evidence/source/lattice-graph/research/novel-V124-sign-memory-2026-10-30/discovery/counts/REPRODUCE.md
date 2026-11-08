# Exact CPU discovery reproduction

Run from this directory, in a writable copy if preserving this frozen release.
Python requires numpy and sympy; C++ requires Apple clang with C++17 support.
The original multiplication source and shell-cache hashes are recorded in
`preparation.json`. The eight rows of `basis12.txt` are the original `octB`
rows, in order, preceded by the row count 8. They represent physical inputs
`octB j / 12`.

```sh
python3 prepare.py
clang++ -O3 -std=c++17 -pthread coprime_paths.cpp -o coprime_paths
./coprime_paths filter-input.txt basis12.txt coprime6-paths.csv 16
python3 certify_coprime.py
```

The saved run used 16 CPU threads. It visits all 29,030,400 individual paths;
`coprime_paths.log` records 576 passing paths. CSV order can differ between
runs because worker completion order differs. Compare sorted path triples
and exact matrix multiplicities, not regenerated file hashes. The subsequent
Python certificate recomputes all 4,608 survivor basis values with arbitrary
precision field-norm arithmetic and exact rational division.

Earlier selected-profile and complete-ledger discovery can be reproduced by:

```sh
clang++ -O3 -std=c++17 -pthread filter.cpp -o filter
./filter filter-input.txt candidates.csv 16
python3 certify.py
clang++ -O3 -std=c++17 -pthread ledger.cpp -o ledger
./ledger filter-input.txt full-ledger 16
python3 select_survivor.py
```

The 464,486,400-byte `full-ledger.bin` retains every path once. Each 16-byte
record contains a uint64 four-point modular fingerprint, a uint32 path ID,
and reserved uint32 zero, in native little-endian layout. Decode an ID by
`order=id%2`, `i2=(id//2)//6720`, `i3=(id//2)%6720`. Its buckets are screens,
not certified equality classes. `certify.py` and `select_survivor.py` use
full exact degree-eight polynomial equality for their selected classes.

The definitive coprime6 screen does **not** discard zero-net fingerprint
buckets or rely on representatives. It tests each individual path. Exact
unsigned residues modulo 2^52 and signed 128-bit residues modulo 3^26 supply
necessary integrality rejection; surviving paths are grouped by complete
integer matrices. No floating-point output supplies a rejection or equality.

The hardware probe found 16 CPU cores, 128 GiB RAM and usable Metal. A dense
floating matrix benchmark was about 2.4 times faster on the GPU, but the
short exact modular scan benefits from CPU integer arithmetic. GPU timing is
only a throughput observation. These finite external calculations and cache
completeness provenance still need the intended-object Lean theorem specified
in `../../NEXT_PROOF.md`.
