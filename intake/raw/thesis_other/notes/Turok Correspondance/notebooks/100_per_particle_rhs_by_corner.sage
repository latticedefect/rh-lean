# 100_per_particle_rhs_by_corner.sage  (2026-09-04)
# The sixteen per-particle digit systems (fifteen in base 240 and the Higgs in base 12) (notebook 31 / SPECTRUM_DERIVATION.md) share the 8x8 matrix A.
# Sort each rhs by the corner its row lives on (receipt 98): time corner {g(1), g(-1), Re g(i), Im g(i)},
# space corner {mod3_1, mod3_2, implied mod3_0 = g(1) - mod3_1 - mod3_2}, centre {g'(1), g'(-1)}.
# Also: E_8 membership of each digit vector (an integer vector lies in E_8 iff its coordinate sum is even,
# i.e. iff g(1) is even), the norm c.c, and residues of the corner values. Data only.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
A = matrix(ZZ, [[1,1,1,1,1,1,1,1],[-1,1,-1,1,-1,1,-1,1],[1,2,3,4,5,6,7,8],[1,-2,3,-4,5,-6,7,-8],
                [0,-1,0,1,0,-1,0,1],[1,0,-1,0,1,0,-1,0],[1,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,1]])
P = [
 ("alpha", [32,122,243,-625,-145,-147,28,-125], [1,-2,16,-8,-97,113,35,-26]),
 ("pi",    [-4,-26,567,79,225,79,134,47], [32,-51,-116,20,13,-69,82,85]),
 ("p",     [40,42,267,-905,103,313,-46,68], [37,-86,-37,37,119,55,-120,35]),
 ("n",     [176,238,1639,-661,33,-151,103,60], [-76,19,-55,64,-15,68,115,56]),
 ("Lambda",[-32,-84,-644,576,76,186,170,-74], [81,-19,-80,89,25,-48,0,-80]),
 ("K",     [248,334,841,-1807,-45,133,1,183], [24,103,-1,64,21,65,-87,59]),
 ("J/psi", [-62,-124,-157,235,-25,7,159,-176], [116,-70,-81,-50,-97,36,93,-9]),
 ("Xi0",   [261,-23,986,198,-87,-228,198,-125], [28,9,94,79,-71,94,91,-63]),
 ("Omega", [-346,-68,-1569,403,95,-107,-51,-198], [-23,-67,-13,-25,-100,-84,-3,-31]),
 ("Sigma+",[77,-17,1075,1155,50,-65,61,144], [-112,38,-80,37,103,-48,136,3]),
 ("u",     [164,-102,809,-575,23,253,9,37], [94,-101,13,-12,99,105,-73,39]),
 ("d",     [266,302,894,-1654,10,112,67,130], [33,75,7,106,14,62,-72,41]),
 ("s",     [-74,28,-1299,105,-77,95,48,-81], [57,60,-8,56,-35,-33,-65,-106]),
 ("b",     [-147,-147,-802,702,253,106,68,-81], [11,-91,-25,85,42,-109,-28,-32]),
 ("Z",     [143,-13,524,-200,-49,234,49,20], [45,-44,-27,55,111,101,-51,-47]),
 ("H",     [1,7,3,-73,-2,13,1,1], [6,-1,-5,-2,-1,4,-3,3]),          # base 12
]
rows = []
print("%-7s | %-28s | %-22s | %-14s | E8? | c.c   | g(1) mod 4, mod 3" % ("part.", "time corner g(1),g(-1),Re,Im g(i)", "space corner m0,m1,m2", "centre g'(1),g'(-1)"))
for name, rhs, c in P:
    rhs = vector(ZZ, rhs); c = vector(ZZ, c)
    assert A*c == rhs, name
    g1, gm1, gp1, gpm1, re_, im_, m1, m2 = rhs
    m0 = g1 - m1 - m2
    e8 = (g1 % 2 == 0)
    rows.append(dict(p=name, time=[int(g1),int(gm1),int(re_),int(im_)], space=[int(m0),int(m1),int(m2)], centre=[int(gp1),int(gpm1)],
                     E8=bool(e8), norm=int(c*c), g1mod4=int(g1 % 4), g1mod3=int(g1 % 3)))
    print("%-7s | %-28s | %-22s | %-14s | %-3s | %5d | %d, %d" % (name, [g1,gm1,re_,im_], [m0,m1,m2], [gp1,gpm1], "yes" if e8 else "NO", c*c, g1 % 4, g1 % 3))
notE8 = [r["p"] for r in rows if not r["E8"]]
print("\nnot in E_8 (odd coordinate sum):", notE8, "  (%d of %d)" % (len(notE8), len(rows)))
print("time-corner  g(1)+g(-1) = 2*(c2+c4+c6+c8) always; Re g(i) = -c2+c4-c6+c8 ; Im g(i) = c1-c3+c5-c7")
print("space-corner m0+m1+m2 = g(1) by construction")
# gcd data per corner across particles
for lab, key in (("time", "time"), ("space", "space"), ("centre", "centre")):
    vals = [v for r in rows for v in r[key]]
    print("%-6s corner: gcd over all particles and slots = %d ; min |v| = %d ; max |v| = %d" % (lab, gcd(vals), min(abs(v) for v in vals), max(abs(v) for v in vals)))
with open(os.path.join(OUT,"100_per_particle_rhs_by_corner.json"),"w") as fh: json.dump(rows, fh, indent=1)
