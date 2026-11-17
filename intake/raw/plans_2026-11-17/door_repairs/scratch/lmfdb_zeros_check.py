# Quick test (not a receipt): the LMFDB zeros below 40 of zeta (1-1-1.1-r0-0-0, accuracy 100 bits) and of
# L(s, chi_-4) (1-2e2-4.3-r1-0-0, accuracy not stated), fetched 2026-11-17 through the LMFDB MCP
# (lfunc_lfunctions.positive_zeros), against the target zeros the centred_envelope run used
# (compute/receipts/2026-11-12_breathing_ladder_2/data/zeros.json), and against mpmath at 50 digits.
import json, sys
from mpmath import mp, mpf, zetazero, findroot, dirichlet
mp.dps = 50
LMFDB = {
 "zeta": ["14.1347251417346937904572519835625", "21.0220396387715549926284795938969", "25.0108575801456887632137909925628",
          "30.4248761258595132103118975305840", "32.9350615877391896906623689640747", "37.5861781588256712572177634807053"],
 "L_chi4": ["6.02094890469759665490251152161", "10.2437703041665545521377574791", "12.98809801231242250745310978956",
            "16.34260710458722219497686148345", "18.29199319612353483852600427759", "21.45061134398346049720094838629",
            "23.27837652045953153181955888634", "25.728756425088727567265088674277", "28.35963434302532778565160794178",
            "29.65638401459315272180990696821", "32.59218652711715513081519404895", "34.19995750921314691304479547000",
            "36.14288045830313783056581447010", "38.511923141718691293776504688065"],
}
stored = json.load(open(sys.argv[1]))
chi = [0, 1, 0, -1]
for k in ("zeta", "L_chi4"):
    s = sorted(t for t in stored[k] if 0 < t <= 40)
    l = [mpf(z) for z in LMFDB[k]]
    print(k, "count stored", len(s), "LMFDB", len(l))
    d_stored = max(abs(float(a) - b) for a, b in zip(l, s))
    if k == "zeta":
        ref = [zetazero(n).imag for n in range(1, len(l) + 1)]
    else:
        # Hardy's Z for the odd character mod 4: L(1/2 + it) e^{i theta(t)}, theta = arg Gamma((s+1)/2) + (t/2) log(4/pi)
        def Z(t):
            s = mpf(1) / 2 + 1j * t
            return (dirichlet(s, chi) * mp.exp(1j * (mp.arg(mp.gamma((s + 1) / 2)) + t * mp.log(4 / mp.pi) / 2))).real
        ref = [findroot(Z, z) for z in l]
    d_ref = max(abs(a - b) for a, b in zip(l, ref))
    print(f"  max |LMFDB - stored (double)| = {d_stored:.3e}; max |LMFDB - mpmath 50 digits| = {mp.nstr(d_ref, 3)}")
