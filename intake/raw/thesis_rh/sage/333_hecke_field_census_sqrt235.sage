"""
333_hecke_field_census_sqrt235.sage -- 2026-09-11

Tom: the framework reduces everything to sqrt2, sqrt3, sqrt5 -- square (FCC/cubic),
hexagonal, pentagonal -- and sqrt5 is where the energy resonance meets pentagonal
frustration.  Receipt 332 found the golden sector's Hecke field is QQ(sqrt5).

Test it as a census, not an assumption: for every level p < 400, list the Hecke fields
of the weight-2 newform orbits and factor their discriminants.

Predictions registered BEFORE the run; falsifiers named.

(A) QUADRATIC HECKE FIELDS.  Which QQ(sqrt d) occur, and how often?  PREDICT registered
    as a QUESTION: sqrt5 is expected to be the most frequent (smallest real quadratic
    discriminant), and the honest question is whether sqrt2 and sqrt3 also appear, and
    whether OTHER d (13, 17, 21, ...) appear freely.  If they do, "everything reduces to
    sqrt2, sqrt3, sqrt5" is not a statement about Hecke fields.

(B) THE FRAMEWORK LEVELS.  At 167, 197, 263, 349: every orbit's field degree and the
    prime factorisation of its field discriminant.  Does 167's degree-12 field involve
    only 2, 3, 5, 167?  Measured.

(C) 251's QUARTIC.  Receipt 332's filter skipped it.  Identify the field: does it
    contain QQ(sqrt5)?  What else?

(D) THE THREE TRACES AT q = 2 (receipt 321): edge^2 = 8 = 2^3, photon^2 = 9 = 3^2,
    golden^2 = 10 = 2*5.  Recorded as the exact place where 2, 3, 5 each appear once.
    Identification-grade only.
"""

import json, os, re
from collections import Counter, defaultdict

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "333_hecke_field_census_sqrt235"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def rowj(tag, **kw):
    d = {"tag": tag}
    for k, v in kw.items():
        if isinstance(v, bool) or v is None:
            d[k] = v
        elif isinstance(v, (list, tuple)):
            d[k] = [str(x) for x in v]
        elif isinstance(v, (int, Integer)):
            d[k] = int(v)
        else:
            d[k] = str(v)
    JSONL.write(json.dumps(d) + "\n")
    JSONL.flush()

gp.eval("default(parisize, 512000000)")

quad = Counter()
quad_levels = defaultdict(list)
alldeg = Counter()
level_rows = {}

say("=" * 78)
say("(A) CENSUS OF HECKE FIELDS, weight 2, level p < 400")
say("=" * 78)
for p in prime_range(11, 400):
    gp.eval("mf = mfinit([%d, 2], 0); E = mfeigenbasis(mf);" % p)
    n = int(gp.eval("#E"))
    fields = []
    for i in range(1, n + 1):
        deg = int(gp.eval("poldegree(mfparams(E[%d])[4])" % i))
        alldeg[deg] += 1
        if deg == 1:
            fields.append((1, 1, "QQ"))
            continue
        disc = Integer(gp.eval("nfdisc(mfparams(E[%d])[4])" % i))
        fields.append((deg, disc, str(disc.factor())))
        if deg == 2:
            # squarefree part of the discriminant
            d = disc.squarefree_part() if disc % 4 == 0 else disc
            dsq = Integer(disc).squarefree_part()
            quad[dsq] += 1
            quad_levels[dsq].append(p)
    level_rows[p] = fields
    rowj("A_level", p=p, n_orbits=n, fields=["deg%d disc %s" % (f[0], f[1]) for f in fields])

say("orbit degrees over the tower: %s" % dict(sorted(alldeg.items())))
say("")
say("quadratic Hecke fields QQ(sqrt d) that occur, by frequency:")
say("%-8s %8s   %s" % ("d", "#orbits", "levels"))
for d, c in quad.most_common():
    say("%-8d %8d   %s" % (d, c, quad_levels[d]))
    rowj("A_quad", d=int(d), count=c, levels=quad_levels[d])
say("")
for d in [2, 3, 5]:
    say("QQ(sqrt%d) occurs at %d orbit(s): %s" % (d, quad.get(d, 0), quad_levels.get(d, [])))
others = [d for d in quad if d not in (2, 3, 5)]
say("other quadratic fields present: %s" % sorted(others))
rowj("A_summary", sqrt2=quad.get(2, 0), sqrt3=quad.get(3, 0), sqrt5=quad.get(5, 0),
     others=sorted(int(d) for d in others), total_quadratic=sum(quad.values()))

say("")
say("=" * 78)
say("(B) THE FRAMEWORK LEVELS: every orbit's field")
say("=" * 78)
for p in [167, 197, 263, 349, 383]:
    say("p = %d:" % p)
    for (deg, disc, fac) in level_rows[p]:
        say("   degree %2d   disc = %s = %s" % (deg, disc, fac))
        rowj("B_field", p=p, degree=deg, disc=disc, factored=fac,
             only_235p=bool(all(int(q) in (2, 3, 5, p) for q in re.findall(r"(\d+)(?:\^\d+)?", str(fac).replace("-", ""))) if deg > 1 else True))

say("")
say("=" * 78)
say("(C) 251's QUARTIC GOLDEN FIELD")
say("=" * 78)
gp.eval("mf = mfinit([251, 2], 0); E = mfeigenbasis(mf);")
n = int(gp.eval("#E"))
for i in range(1, n + 1):
    deg = int(gp.eval("poldegree(mfparams(E[%d])[4])" % i))
    if deg != 4:
        continue
    pol = gp.eval("polredabs(mfparams(E[%d])[4])" % i).strip()
    disc = gp.eval("nfdisc(mfparams(E[%d])[4])" % i).strip()
    sub = gp.eval("nfsubfields(mfparams(E[%d])[4], 2)" % i).strip()
    a2 = gp.eval("lift(mfcoefs(E[%d], 2)[3])" % i).strip()
    mp2 = gp.eval("minpoly(mfcoefs(E[%d], 2)[3], x)" % i).strip()
    say("orbit %d: field (polredabs) %s   disc %s = %s" % (i, pol, disc, Integer(disc).factor()))
    say("   quadratic subfields: %s" % sub)
    say("   a_2 = %s   minpoly(a_2) = %s" % (a2, mp2))
    rowj("C_251", orbit=i, field=pol, disc=disc, subfields=sub, a2=a2, minpoly_a2=mp2)

say("")
say("=" * 78)
say("(D) THE THREE TRACES AT q = 2 (from receipt 321)")
say("=" * 78)
say("  edge^2   = 4q      = 8  = %s" % Integer(8).factor())
say("  photon^2 = (q+1)^2 = 9  = %s" % Integer(9).factor())
say("  golden^2 = 5q      = 10 = %s" % Integer(10).factor())
say("  2, 3, 5 each appear; identification-grade only.")
rowj("D_traces", edge_sq=8, photon_sq=9, golden_sq=10)

say("")
say("done")
JSONL.close()
LOG.close()
