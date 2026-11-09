"""Test of KernelBlock/Moments.lean (intake). Writes MomentsTest.lean with two parts, both at S = 319:
1. synthetic data of the real sizes (seeded): 10 pieces on the minorant's breakpoints, 32 random dyadic coefficients per piece over
   2^256, 263 random dyadic global coefficients over 2^256;
2. the minorant itself (minorantGlob, minorantPieces), read here from KernelBlock/MinorantData.lean.
For each: GoodPieces by decide, and the length and a hash of every entry (num, den) of `momentsQ` against this script's exact
Fraction moments; for the synthetic data also three entries in full.
The moments here are computed without the Lean algorithm: each piece polynomial P((tau - c)/w) is expanded in tau by binomials
and integrated term by term; the printed entries (and for the minorant the entries at s = 0 and s = S - 1) are also recomputed by
the substitution tau = c + w*eta (binomials in eta, moments of eta on [-1, 1]), a second independent route, and the script stops
if the two disagree.
Usage (from the repository root):
/usr/bin/python3 intake/raw/plans_2026-11-08/level_three/kernel_block/moments_test_gen.py MINORANTDATA.lean OUT.lean
"""
import random, re, sys
from fractions import Fraction as F
from math import comb

DATA, OUT = sys.argv[1], sys.argv[2]
S = 319
NG = 263
NC = 32
GRID = 2 ** 256
BREAKS = [F(0), F(5, 16), F(3, 4), F(95, 64), F(179, 64), F(167, 32), F(621, 64), F(1153, 64), F(2141, 64), F(497, 8), F(70)]
CHECK = [0, 159, 318]
HASH_M = 2 ** 61 - 1

random.seed(20261108)


def rnd():
    bits = random.randint(200, 320)
    v = random.getrandbits(bits) | (1 << (bits - 1))
    return v if random.random() < 0.5 else -v


globNum = [rnd() for _ in range(NG)]
pieceNums = [[rnd() for _ in range(NC)] for _ in range(len(BREAKS) - 1)]
glob = [F(k, GRID) for k in globNum]
pieces = []
for q in range(len(BREAKS) - 1):
    t0, t1 = BREAKS[q], BREAKS[q + 1]
    pieces.append((t0, t1, (t0 + t1) / 2, (t1 - t0) / 2, [F(k, GRID) for k in pieceNums[q]]))


def mono(t0, t1, c, w, cs):
    """coefficients in tau of sum_m cs[m] ((tau - c)/w)^m, by binomials"""
    out = [F(0)] * len(cs)
    for m, p in enumerate(cs):
        f = p / w ** m
        for i in range(m + 1):
            out[i] += f * comb(m, i) * (-c) ** (m - i)
    return out


monos = [mono(*P) for P in pieces]


def moment(s, glob, pieces, monos):
    n = 2 * s
    g = sum(gr * F(70) ** (n + 1) / (n + r + 1) for r, gr in enumerate(glob))
    pp = F(0)
    for (t0, t1, c, w, cs), m in zip(pieces, monos):
        pp += sum(mk * (t1 ** (n + k + 1) - t0 ** (n + k + 1)) / (n + k + 1) for k, mk in enumerate(m))
    return g - pp


def moment_eta(s, glob, pieces):
    """the same moment piece by piece through tau = c + w*eta: int tau^n P(eta) dtau = w sum_j C(n,j) c^(n-j) w^j sum_m p_m E(j+m),
    E(k) = int_{-1}^{1} eta^k = 2/(k+1) for k even, 0 for k odd; the global part piece by piece, sum_r g_r 70^-r int tau^(n+r)"""
    n = 2 * s
    E = lambda k: F(2, k + 1) if k % 2 == 0 else F(0)
    tot = F(0)
    for (t0, t1, c, w, cs) in pieces:
        acc = F(0)
        for j in range(n + 1):
            acc -= comb(n, j) * c ** (n - j) * w ** j * sum(p * E(j + m) for m, p in enumerate(cs))
        tot += w * acc
        tot += sum(gr / F(70) ** r * (t1 ** (n + r + 1) - t0 ** (n + r + 1)) / (n + r + 1) for r, gr in enumerate(glob))
    return tot


def hashQ(mus):
    h = 0
    for q in mus:
        h = (h * 1000003 + q.numerator % HASH_M + 7 * (q.denominator % HASH_M)) % HASH_M
    return h


mus = [moment(s, glob, pieces, monos) for s in range(S)]
for s in CHECK:
    if moment_eta(s, glob, pieces) != mus[s]:
        sys.exit(f"route mismatch at s = {s}")
h = hashQ(mus)

# the minorant, read from MinorantData.lean
src = open(DATA).read()


def ints(name):
    m = re.search(r"def " + name + r" : List [ℤℕ] :=\s*\[([^\]]*)\]", src)
    return [int(x) for x in m.group(1).replace("\n", " ").split(",")]


def chunked(name):
    out, i = [], 0
    while re.search(r"def " + name + f"_{i} :", src):
        out += ints(f"{name}_{i}")
        i += 1
    return out


rGlobNum = chunked("globNum")
rGlob = []
for k in rGlobNum:
    rGlob += [F(k, GRID), F(0)]
rPieces = []
for q, (T0, W) in enumerate(zip(ints("pieceT0"), ints("pieceW"))):
    cs = [F(k, GRID) for k in chunked(f"piece{q}Num")]
    rPieces.append((F(T0, 128), F(T0 + 2 * W, 128), F(T0 + W, 128), F(W, 128), cs))
rMonos = [mono(*P) for P in rPieces]
rMus = [moment(s, rGlob, rPieces, rMonos) for s in range(S)]
for s in (0, S - 1):
    if moment_eta(s, rGlob, rPieces) != rMus[s]:
        sys.exit(f"route mismatch (minorant) at s = {s}")
rh = hashQ(rMus)


def lst(xs):
    return "[" + ",\n   ".join(str(x) for x in xs) + "]"


def qlit(x):
    return f"({x.numerator} : ℚ)" if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℚ)"


defs = []
chunks = [globNum[i:i + 100] for i in range(0, NG, 100)]
for i, ch in enumerate(chunks):
    defs.append(f"def globNum_{i} : List ℤ :=\n  {lst(ch)}")
defs.append("def glob : List ℚ := (" + " ++ ".join(f"globNum_{i}" for i in range(len(chunks))) + ").map toQ")
for q, ns in enumerate(pieceNums):
    defs.append(f"def pieceNum_{q} : List ℤ :=\n  {lst(ns)}")
plist = []
for q, (t0, t1, c, w, _) in enumerate(pieces):
    plist.append(f"⟨{qlit(t0)}, {qlit(t1)}, {qlit(c)}, {qlit(w)}, pieceNum_{q}.map toQ⟩")
defs.append("def pieces : List Piece :=\n  [" + ",\n   ".join(plist) + "]")

entry_thms = []
for s in CHECK:
    entry_thms.append(f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem entry_{s} : (momentsQ glob pieces {S}).getD {s} 0 = {qlit(mus[s])} := by decide +kernel""")

with open(OUT, "w") as f:
    f.write(f"""-- GENERATED by intake/raw/plans_2026-11-08/level_three/kernel_block/moments_test_gen.py (seeded; do not edit).
import KernelBlock.Moments
import KernelBlock.MinorantData

/-! Kernel test of `momentsQ` at S = {S}: (1) synthetic data of the real sizes, 10 pieces on the minorant's breakpoints, 32 dyadic
coefficients each, 263 dyadic global coefficients; (2) the minorant (`minorantGlob`, `minorantPieces`). The expected hashes and
entries are the generator's exact Fraction moments, computed by binomial expansion and checked by a second route. -/

namespace RH.LevelThree.KernelBlock.MomentsTest
open RH.LevelThree.KernelBlock

/-- a dyadic coefficient `k / 2^256` -/
def toQ (k : ℤ) : ℚ := mkRat k (2 ^ 256)

""" + "\n\n".join(defs) + f"""

theorem pieces_good : GoodPieces pieces := goodPieces_of_check (by decide +kernel)

/-- a hash of every entry: a fold of `(num mod M, den mod M)`, `M = 2^61 − 1` -/
def hashQ (l : List ℚ) : ℤ :=
  l.foldl (fun h q => (h * 1000003 + q.num % {HASH_M} + 7 * ((q.den : ℤ) % {HASH_M})) % {HASH_M}) 0

/-- the length and every entry of the moments -/
def checkAll : Bool :=
  let m := momentsQ glob pieces {S}
  m.length == {S} && hashQ m == {h}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkAll_ok : checkAll = true := by decide +kernel

""" + "\n\n".join(entry_thms) + f"""

/-! ### The minorant -/

theorem minorant_good : GoodPieces minorantPieces := goodPieces_of_check (by decide +kernel)

/-- the length and every entry of the minorant's moments -/
def checkMinorant : Bool :=
  let m := momentsQ minorantGlob minorantPieces {S}
  m.length == {S} && hashQ m == {rh}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkMinorant_ok : checkMinorant = true := by decide +kernel

end RH.LevelThree.KernelBlock.MomentsTest
""")
bits = lambda x: (abs(x.numerator).bit_length(), x.denominator.bit_length())
print(f"synthetic: hash {h}; entries {CHECK} agree by both routes; (num, den) bits of mu_0 {bits(mus[0])}, mu_{S - 1} {bits(mus[S - 1])}")
print(f"minorant: glob {len(rGlob)}, pieces {len(rPieces)} x {[len(P[4]) for P in rPieces]}; hash {rh}; s = 0, {S - 1} agree by both routes; "
      f"(num, den) bits of mu_0 {bits(rMus[0])}, mu_{S - 1} {bits(rMus[S - 1])}; mu_0 ~ {float(rMus[0]):.12e}")
