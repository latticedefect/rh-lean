# Replaces the block between the GENERATED markers in LogConcave.lean with certgen/numerics.lean.txt.
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
f = os.path.join(here, '..', 'LogConcave.lean')
s = open(f).read()
gen = open(os.path.join(here, 'numerics.lean.txt')).read()
B = "-- BEGIN GENERATED (certgen/emit.py)\n"; E = "-- END GENERATED\n"
if B in s:
    i = s.index(B); j = s.index(E) + len(E)
    s = s[:i] + B + gen + "\n" + E + s[j:]
else:
    k = s.rindex("\nend RH.Jensen.LC")
    s = s[:k] + "\n" + B + gen + "\n" + E + s[k:]
open(f, 'w').write(s)
