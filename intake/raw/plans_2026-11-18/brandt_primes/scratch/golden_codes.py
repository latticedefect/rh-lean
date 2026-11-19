"""golden_codes (quick test, 2026-11-18; Tom: "find the codes at the other golden levels in lmfdb", "did you not see in the lean we
have hamming codes and golay"): at each golden level p (a newform of level p with a_2 in Q(sqrt 5): the record's Brandt blocks
x^2 + x - 1, x^2 - x - 1 and LMFDB's list), which binary code the prime carries, built here the way the Lean builds Golay
(new-physics ym_gap YMGap/GolayQR.lean: the span of the shifts of the squares mod p, extended by a parity digit; rh-lean
Vendor/Whole/Nov18/TwoSheets.lean: golay_swap, sheetB_even_iff_rung_negative).  A binary QR code exists iff 2 is a square mod p
(p = +-1 mod 8); its extension is doubly even and self-dual iff p = -1 mod 8.  Checked here: the dimension (p + 1)/2, every basis
word of weight = 0 mod 4 and the basis pairwise orthogonal (so doubly even and self-dual), that x -> -1/x on P^1(F_p) maps the
code to itself (the swap of the cusps 0 and infinity), and the sheet rule of TwoSheets: the odd sheet is even iff n/8 is odd.
Pure Python, a quick test, not a receipt.  Usage (repo root): /usr/bin/python3 -I intake/raw/plans_2026-11-18/brandt_primes/scratch/golden_codes.py"""
GOLDEN = {  # level: (block, Fricke eigenvalue of the form (LMFDB), LMFDB genus-2 curve of conductor p^2 or None)
    23: ('x^2+x-1', -1, '529.a.529.1'), 31: ('x^2-x-1', -1, '961.a.961.1'), 67: ('x^2+x-1', -1, '4489.c.4489.1'),
    107: ('x^2+x-1', 1, '11449.a.11449.1'), 167: ('x^2+x-1', 1, '27889.a.27889.1'), 191: ('x^2+x-1', 1, '36481.a.36481.1'),
    199: ('x^2+x-1', -1, None), 211: ('x^2-x-1', -1, '44521.a.44521.1'), 251: ('x^2+x-1 (in a 4-dim orbit)', 1, None),
    313: ('x^2-x-1', -1, '97969.a.97969.1'), 383: ('x^2+x-1', 1, '146689.a.146689.1'), 461: ('x^2+x-1', 1, '212521.a.212521.1'),
    499: ('x^2+x-1', 1, '249001.a.249001.1'), 677: ('x^2+x-1', 1, '458329.a.458329.1')}


def qr_code(p):
    """Extended binary QR code: rows = parity-extended cyclic shifts of the indicator of the nonzero squares (or of the squares
    with 0 added), whichever spans dimension (p+1)/2; coordinates 0..p-1 and infinity = p."""
    Q = {(x * x) % p for x in range(1, p)}
    for S in (Q, Q | {0}, set(range(1, p)) - Q, (set(range(1, p)) - Q) | {0}):
        rows = []
        for k in range(p):
            v = 0
            for s in S:
                v |= 1 << ((s + k) % p)
            v |= (bin(v).count('1') & 1) << p
            rows.append(v)
        basis = reduce_basis(rows)
        if len(basis) == (p + 1) // 2:
            return basis
    return None


def reduce_basis(rows):
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in piv:
                r ^= piv[h]
            else:
                piv[h] = r
                break
    return list(piv.values())


def member(piv, v):
    while v:
        h = v.bit_length() - 1
        if h not in piv:
            return False
        v ^= piv[h]
    return True


def swap_ok(basis, p):
    piv = {}
    for r in basis:
        x = r
        while x:
            h = x.bit_length() - 1
            if h in piv:
                x ^= piv[h]
            else:
                piv[h] = x
                break
    img = lambda x: 0 if x == p else p if x == 0 else (-pow(x, -1, p)) % p
    for r in basis:
        w = 0
        for x in range(p + 1):
            if (r >> x) & 1:
                w |= 1 << img(x)
        if not member(piv, w):
            return False
    return True


if __name__ == '__main__':
    print('| level p | golden block | Fricke (LMFDB) | genus-2 curve, conductor p^2 (LMFDB) | p mod 8 | binary QR code | doubly even, self-dual | swap x -> -1/x | odd sheet (TwoSheets: even iff n/8 odd) |')
    for p, (blk, w, curve) in GOLDEN.items():
        r8 = p % 8
        if r8 not in (1, 7):
            print(f'| {p} | {blk} | {w:+d} | {curve or "none in LMFDB"} | {r8} | none (2 is not a square mod {p}) | | | |')
            continue
        B = qr_code(p)
        n = p + 1
        de = r8 == 7 and all(bin(b).count('1') % 4 == 0 for b in B) and all(bin(a & b).count('1') % 2 == 0 for a in B for b in B)
        sw = swap_ok(B, p)
        sheet = ('even' if (n // 8) % 2 else 'odd') if n % 8 == 0 else 'not defined (n not 0 mod 8)'
        print(f'| {p} | {blk} | {w:+d} | {curve or "none in LMFDB"} | {r8} | [{n}, {len(B)}] | {"yes" if de else "no"} | {"yes" if sw else "no"} | {sheet if de else "-"} |')
