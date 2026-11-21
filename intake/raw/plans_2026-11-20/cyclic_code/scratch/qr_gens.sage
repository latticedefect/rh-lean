# Generator polynomials of the binary QR codes (zeros at alpha^r, r a nonzero square mod p), p = +-1 mod 8, p <= PMAX.
import sys, json
load("qr_lib.sage")
PMAX = int(sys.argv[1]); out = {}
for p in prime_range(3, PMAX + 1):
    if p % 8 not in (1, 7): continue
    C, g = qr_code(p)
    assert C.dimension() == (p + 1)//2
    out[int(p)] = [int(c) for c in g.list()]
json.dump(out, open("qr_gens.json", "w"))
print(sorted(out))
