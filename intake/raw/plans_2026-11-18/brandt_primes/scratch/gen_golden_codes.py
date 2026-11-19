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


def block(p):
    k = (p + 1) // 2
    gens = [shift(p, j) for j in range(k)]
    ex = solver(gens)
    shiftCert = [ex(shift(p, j)) for j in range(k, p)]
    swapCert = [ex(swap_img(p, g)) for g in gens]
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
           f'def swapCert{p} : List (List ℕ) :=\n  [' + ',\n   '.join(lst(c) for c in swapCert) + ']\n\n')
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
        body = lean[:a] + block(p) + lean[b:lean.index('/-! ## 5. The sheets -/')] + 'end RH.GoldenCodes\n'
        with open(sys.argv[3], 'w') as f:
            f.write(body)
        print(f'wrote {sys.argv[3]} (test, p = {p})')
    else:
        out = lean[:a] + '\n'.join(block(p) for p in (167, 191, 199)) + lean[b:]
        with open(target, 'w') as f:
            f.write(out)
        print(f'wrote GoldenCodes.lean ({len(out)} characters)')
