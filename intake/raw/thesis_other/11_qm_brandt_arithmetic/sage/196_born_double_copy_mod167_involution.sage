"""
196_born_double_copy_mod167_involution.sage — 2026-09-11

Tom: "why not just Born rule double copy mod 167 and involute it".

Made finite and exact.  The Bass pencil
    P(u) = det(I - uB + q u^2 I),   B = B_2(p), q = 2
is self-inversive about |u| = 1/sqrt q (Ch13 ss13.1.1b): c_{2H-k} = q^{H-k} c_k, i.e.
    P(u) = q^H u^{2H} P(1/(qu))                                  [the INVOLUTION]
The involution u -> 1/(qu) on P^1 has FIXED POINTS exactly where
    q u^2 = 1                                                    [the BORN square]
which over C is the critical circle |u| = 1/sqrt q.  Over F_p this is a genuine finite
locus whenever q is a quadratic residue mod p.  At p = 167, q = 2: 167 = 7 mod 8 so
(2/167) = +1 and sqrt 2 exists in F_167.

Tested here, at all four levels and for q = 2,3,5,7:
  A. the coefficient involution c_{2H-k} = q^{H-k} c_k, exactly over Z.
  B. is q a QR mod p?  if so the two fixed points u = +- 1/sqrt q in F_p.
  C. factor P(u) over F_p; how many roots lie AT the fixed points (q u^2 = 1)?
     how many roots lie in F_p at all, and what are the irreducible degrees?
  D. the BORN/double-copy pairing: for each root u of P over F_p-bar, is 1/(qu) also a
     root (the involution permutes the roots)?  and the product of each pair = 1/q.
  E. the Eisenstein pair u = 1, 1/q mod p -- the off-circle spine roots -- located.

Outputs: _out/196_born_double_copy_mod167_involution.jsonl
"""
import json, os
OUT = "_out/196_born_double_copy_mod167_involution.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()
def say(s): print(s, flush=True)

for p in [167, 197, 263, 349]:
    Bm = BrandtModule(p)
    H = Bm.hecke_matrix(2).nrows()
    for q in [2, 3, 5, 7]:
        if q == p: continue
        Bq = Bm.hecke_matrix(q).change_ring(ZZ)
        RZ = PolynomialRing(ZZ, 'u'); uz = RZ.gen()
        P = RZ(det(matrix.identity(ZZ, H) - uz * Bq + q * uz ** 2 * matrix.identity(ZZ, H)))
        c = P.list()
        # (A) the coefficient involution
        inv_ok = all(c[2 * H - k] == q ** (H - k) * c[k] for k in range(0, 2 * H + 1)
                     if 2 * H - k < len(c) and k < len(c))
        # (B) is q a QR mod p
        qr = kronecker_symbol(q, p)
        Fp = GF(p); Rp = PolynomialRing(Fp, 'v'); v = Rp.gen()
        Pp = Rp(P)
        fixed = []
        if qr == 1:
            r = Fp(q).sqrt()
            fixed = [Fp(1) / r, -Fp(1) / r]            # q u^2 = 1
        # (C) roots over F_p and the factor degrees
        rts = Pp.roots()
        degs = sorted([f.degree() for f, m in Pp.factor()])
        on_circle = [int(m) for u0, m in rts if q * u0 ** 2 == 1]
        n_on = sum(on_circle)
        n_fp = sum(int(m) for u0, m in rts)
        # (D) does the involution permute the root multiset over F_p?
        pair_ok = True
        for u0, m in rts:
            if u0 == 0: pair_ok = False; continue
            w0 = Fp(1) / (Fp(q) * u0)
            if Pp(w0) != 0: pair_ok = False
        # (E) the Eisenstein pair
        eis1 = (Pp(Fp(1)) == 0)
        eisq = (Pp(Fp(1) / Fp(q)) == 0)
        say("p=%-4d q=%-2d  inv %-5s (q/p)=%-2d  fixed pts %-14s  roots in F_p %-3d  on-circle %-3d  pair %-5s  u=1 %-5s u=1/q %-5s  degs %s"
            % (p, q, inv_ok, qr, str([int(z) for z in fixed]) if fixed else "none",
               n_fp, n_on, pair_ok, eis1, eisq, degs[:10]))
        row({"p": p, "q": q, "H": int(H), "coeff_involution": bool(inv_ok),
             "kronecker_q_p": int(qr),
             "fixed_points": [int(z) for z in fixed],
             "roots_in_Fp": int(n_fp), "roots_on_circle": int(n_on),
             "involution_permutes_roots": bool(pair_ok),
             "eisenstein_u_eq_1": bool(eis1), "eisenstein_u_eq_inv_q": bool(eisq),
             "factor_degrees": [int(d) for d in degs]})
fh.close()
say("\nwrote " + OUT)
