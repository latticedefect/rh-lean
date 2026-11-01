# Copies the body of LogConcave.lean (namespace RH.Jensen.LC) into Jensen.lean as `namespace LC` before §8,
# replacing any earlier copy, and closes `phi_logConcave` with `LC.phi_logConcave_of`.
import os
here = os.path.dirname(os.path.abspath(__file__))
lc = open(os.path.join(here, '..', 'LogConcave.lean')).read()
jf = os.path.join(here, '..', 'Jensen.lean')
j = open(jf).read()
start = lc.index("namespace RH.Jensen.LC\n") + len("namespace RH.Jensen.LC\n")
end = lc.rindex("end RH.Jensen.LC")
body = lc[start:end].strip("\n")
B = "/-! ## §7½  `PhiLogConcave`, proved: a verbatim copy of the body of `LogConcave.lean` (namespace `RH.Jensen.LC`),\nkept in sync by `certgen/plug.py` -/\n\nnamespace LC\n\n"
E = "\n\nend LC\n\n"
if "namespace LC\n" in j:
    i = j.index(B); k = j.index("\nend LC\n", i) + len("\nend LC\n")
    while j[k] == "\n": k += 1
    j = j[:i] + B + body + E + j[k:]
else:
    k = j.index("/-! ## §8")
    j = j[:k] + B + body + E + j[k:]
old = """theorem phi_logConcave : PhiLogConcave := by
  sorry"""
new = """theorem phi_logConcave : PhiLogConcave :=
  LC.phi_logConcave_of Phi_pos (fun _ ht => deriv_Phi_neg_of_ge ht)"""
if old in j: j = j.replace(old, new)
open(jf, 'w').write(j)
