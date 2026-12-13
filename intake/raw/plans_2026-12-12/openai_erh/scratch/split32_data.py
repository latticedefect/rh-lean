# Data for Split32.lean (Tom: "Rank-32 rung"): RM(2,5) generator masks in rmMono order, and for the QR code, for each
# point w outside {0, 1, 2}, a combination of the 32 formula generators that is a weight-8 word containing 0, 1, 2 and
# not w. Prints Lean literals.
import itertools
MONOS = [()] + [(i,) for i in range(5)] + list(itertools.combinations(range(5), 2))
rm = [sum(1 << x for x in range(32) if all((x >> i) & 1 for i in S)) for S in MONOS]
sq = {(y * y) % 31 for y in range(31)}
qr = [sum(1 << x for x in range(31) if ((x - t) % 31 == 0 or ((x - t) % 31) not in sq)) for t in range(31)] + [(1 << 32) - 1]
# all words of the QR code with a combination (over the 32 rows) for each: reduce via a basis with tracked combos
basis = []  # (word, combo)
for i, g in enumerate(qr):
    w, c = g, 1 << i
    for (bw, bc) in basis:
        if w ^ bw < w: w, c = w ^ bw, c ^ bc
    if w: basis.append((w, c))
basis.sort(key=lambda p: -p[0])
# span with combos
words = {0: 0}
for (bw, bc) in basis:
    for w, c in list(words.items()):
        words.setdefault(w ^ bw, c ^ bc)
assert len(words) == 1 << 16
T = 0b111
thr = [w for w in words if bin(w).count("1") == 8 and w & T == T]
cert = []
for wpt in range(32):
    if wpt < 3:
        cert.append(0); continue
    u = next(x for x in thr if not (x >> wpt & 1))
    cert.append(words[u])
print("rmMasks:", rm)
print("cert rows (combos over 32 generators):")
print("!![" + ";\n    ".join(", ".join(str((c >> j) & 1) for j in range(32)) for c in cert) + "]")
