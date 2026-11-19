"""gen_golden_codes (2026-11-18; Tom: "Yes, prove them"): writes section 4 of ../GoldenCodes.lean (between the
BEGIN/END GENERATED lines) for the golden levels p = 167, 191, 199 (p = -1 mod 8). For each p: the generators are the
first (p + 1)/2 cyclic shifts of the indicator of the nonzero squares mod p, with the parity bit at index p set (as in
new-physics ym_gap YMGap/GolayQR.lean and rh-lean TwoSheets.golayGens); the certificates say, for every other shift and
for the image of every generator under the swap x -> -1/x of P^1(F_p), which generators it is the sum (XOR) of. Found
here by Gaussian elimination; checked in Lean by the kernel (decide +kernel), so a wrong certificate fails the Lean,
not the claim. Then the checks and the theorem codeP : QRFacts p gensP.
Usage (repo root): /usr/bin/python3 -I intake/raw/plans_2026-11-18/brandt_primes/scratch/gen_golden_codes.py
  [--test P OUT]   writes OUT: GoldenCodes.lean with only prime P's block and no section 5 (a fast test of the glue)"""
import os
import sys


def shift(p, k):
    v = 0
    for y in range(1, p):
        v |= 1 << ((y * y + k) % p)
    return v | (1 << p)          # (p - 1)/2 squares, an odd number for p = -1 mod 8, so the parity bit is 1


def swap_img(p, w):
    out = 0
    for x in range(p + 1):
        if (w >> x) & 1:
            y = 0 if x == p else p if x == 0 else (p - pow(x, p - 2, p)) % p
            out |= 1 << y
    return out


def solver(gens):
    """Gaussian elimination keeping, for every pivot row, the set of generators it is the sum of."""
    piv = {}
    for i, g in enumerate(gens):
        v, c = g, 1 << i
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h][0]
                c ^= piv[h][1]
            else:
                piv[h] = (v, c)
                break
        else:
            raise SystemExit(f'generator {i} is dependent')

    def express(w):
        v, c = w, 0
        while v:
            h = v.bit_length() - 1
            if h not in piv:
                return None
            v ^= piv[h][0]
            c ^= piv[h][1]
        return [i for i in range(len(gens)) if (c >> i) & 1]
    return express


def rref_on(gens, n, cols):
    """Reduced rows with pivots only in `cols`: {col: (row, combo)} with row & colmask = 1 << col."""
    rows = []
    for i, g in enumerate(gens):
        rows.append([g, 1 << i])
    piv = {}
    r = 0
    for c in cols:
        sel = next((j for j in range(r, len(rows)) if (rows[j][0] >> c) & 1), None)
        if sel is None:
            continue
        rows[r], rows[sel] = rows[sel], rows[r]
        for j in range(len(rows)):
            if j != r and (rows[j][0] >> c) & 1:
                rows[j][0] ^= rows[r][0]
                rows[j][1] ^= rows[r][1]
        piv[c] = r
        r += 1
    assert r == len(gens), f'{len(cols)} columns give rank {r} < {len(gens)}'
    out = {c: (rows[j][0], rows[j][1]) for c, j in piv.items()}
    pivmask = sum(1 << c for c in out)
    for c, (row, _) in out.items():
        assert row & pivmask == 1 << c
    return out


def dual_cert(gens, n):
    """Two complementary information sets T (pivots of the first elimination) and S = the rest, and for every
    coordinate i a sum of generators u_i with u_i & (S if i in S else T) = 1 << i."""
    k = len(gens)
    tcols = list(rref_on(gens, n, list(range(n))).keys())
    scols = [c for c in range(n) if c not in tcols]
    assert len(tcols) == k and len(scols) == n - k
    rt, rs = rref_on(gens, n, tcols), rref_on(gens, n, scols)
    mS, mT = sum(1 << c for c in scols), sum(1 << c for c in tcols)
    cert = []
    for i in range(n):
        row, combo = (rs if i in rs else rt)[i]
        idx = [j for j in range(k) if (combo >> j) & 1]
        acc = 0
        for j in idx:
            acc ^= gens[j]
        assert acc == row and acc & (mS if (mS >> i) & 1 else mT) == 1 << i
        cert.append(idx)
    return mS, mT, cert


def block(p):
    k = (p + 1) // 2
    gens = [shift(p, j) for j in range(k)]
    ex = solver(gens)
    shiftCert = [ex(shift(p, j)) for j in range(k, p)]
    swapCert = [ex(swap_img(p, g)) for g in gens]
    mS, mT, dcert = dual_cert(gens, p + 1)
    assert all(c is not None for c in shiftCert + swapCert)
    for j, c in zip(range(k, p), shiftCert):      # re-check the certificates
        acc = 0
        for i in c:
            acc ^= gens[i]
        assert acc == shift(p, j)
    lst = lambda xs: '[' + ', '.join(map(str, xs)) + ']'
    q = p + 1
    out = (f'/-- The generators at `p = {p}`: the first {k} shifts (indices `0 … {k - 1}`). -/\n'
           f'def gens{p} : List ℕ :=\n  [' + ',\n   '.join(map(str, gens)) + ']\n\n'
           f'/-- For `j = {k} … {p - 1}`: the generators whose sum is shift `j`. -/\n'
           f'def shiftCert{p} : List (List ℕ) :=\n  [' + ',\n   '.join(lst(c) for c in shiftCert) + ']\n\n'
           f'/-- For each generator: the generators whose sum is its image under `swapP {p}`. -/\n'
           f'def swapCert{p} : List (List ℕ) :=\n  [' + ',\n   '.join(lst(c) for c in swapCert) + ']\n\n'
           f'/-- Two information sets: `infoS{p}` and its complement `infoT{p}`. -/\n'
           f'def infoS{p} : ℕ := {mS}\n\n'
           f'def infoT{p} : ℕ := {mT}\n\n'
           f'set_option maxRecDepth 100000 in\n'
           f'/-- For each coordinate `i`: the generators whose sum meets the information set of `i` in `i` alone. -/\n'
           f'def dualCert{p} : List (List ℕ) :=\n  [' + ',\n   '.join(lst(c) for c in dcert) + ']\n\n')
    out += f'''theorem gens{p}_eq : gens{p} = (List.range {k}).map (qrShift {p}) := by decide +kernel

set_option maxRecDepth 100000 in
theorem w{p} : ∀ g ∈ gens{p}, wt ({p} + 1) g % 4 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem o{p} : pairsEven ({p} + 1) gens{p} = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc{p} : ∀ j ∈ List.range ({p} - {k}), (∀ i ∈ shiftCert{p}.getD j [], i < {k}) ∧
    qrShift {p} ({k} + j) = xorOf gens{p} (shiftCert{p}.getD j []) := by decide +kernel

set_option maxRecDepth 100000 in
theorem sw{p} : ∀ i ∈ List.range {k}, (∀ t ∈ swapCert{p}.getD i [], t < {k}) ∧
    permMask (swapP {p}) ({p} + 1) (gens{p}.getD i 0) = xorOf gens{p} (swapCert{p}.getD i []) := by decide +kernel

set_option maxRecDepth 100000 in
theorem inv{p} : ∀ x ∈ List.range ({p} + 1), swapP {p} x < {p} + 1 ∧ swapP {p} (swapP {p} x) = x := by decide +kernel

/-- `swapP {p}` is `x ↦ −1/x` on `𝔽_{p}ˣ`: `x · swapP {p} x ≡ −1 (mod {p})` for `0 < x < {p}`. On the sheet route: names the
swap. -/
theorem swap{p}_neg_inv : ∀ x ∈ List.range {p}, 0 < x → x * swapP {p} x % {p} = {p - 1} := by decide +kernel

/-- At `p = {p}`: the extended quadratic-residue code (the span of the {p} shifts, `{k}` generators) is doubly even,
any two words meet evenly, and the swap `x ↦ −1/x` maps it into itself. On the sheet route: the code `TwoSheets` needs
at `D = {q}`. -/
theorem code{p} : QRFacts {p} gens{p} := qr_facts gens{p}_eq (by norm_num) w{p} o{p} sc{p} sw{p} inv{p}

set_option maxRecDepth 100000 in
theorem cov{p} : ∀ i ∈ List.range ({p} + 1), infoS{p}.testBit i = true ∨ infoT{p}.testBit i = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dual{p} : ∀ i ∈ List.range ({p} + 1), (∀ t ∈ dualCert{p}.getD i [], t < {k}) ∧
    xorOf gens{p} (dualCert{p}.getD i []) &&& (if infoS{p}.testBit i then infoS{p} else infoT{p}) = 1 <<< i := by
  decide +kernel

/-- At `p = {p}`: the extended quadratic-residue code is self-dual: a word lies in it exactly when it meets every word of
the code evenly. On the sheet route: the code `TwoSheets` needs at `D = {q}` is doubly even and self-dual. -/
theorem selfDual{p} : SelfDual (spanCode ({p} + 1) gens{p}) :=
  selfDual_of_masks (by rw [gens{p}_eq, List.length_map, List.length_range]) code{p}.2.2.1 cov{p} dual{p}
'''
    return out


if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    target = os.path.join(here, '..', 'GoldenCodes.lean')
    lean = open(target).read()
    a = lean.index('-- BEGIN GENERATED')
    a = lean.index('\n', a) + 1
    b = lean.index('-- END GENERATED')
    if len(sys.argv) == 4 and sys.argv[1] == '--test':
        p = int(sys.argv[2])
        body = lean[:a] + block(p) + lean[b:lean.index('The sheets -/') - len('/-! ## 6. ')] + 'end RH.GoldenCodes\n'
        with open(sys.argv[3], 'w') as f:
            f.write(body)
        print(f'wrote {sys.argv[3]} (test, p = {p})')
    else:
        out = lean[:a] + '\n'.join(block(p) for p in (167, 191, 199)) + lean[b:]
        with open(target, 'w') as f:
            f.write(out)
        print(f'wrote GoldenCodes.lean ({len(out)} characters)')
