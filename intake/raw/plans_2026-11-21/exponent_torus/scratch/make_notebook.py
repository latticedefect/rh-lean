"""Builds and runs intake/raw/plans_2026-11-21/exponent_torus/level167_exponents.ipynb (Tom 2026-11-21: "update the notebook
and vissulizations", "make sure that its mathemtically correct", "keep going"). The matrices T_2, T_3, T_5 are Sage's
BrandtModule(167).hecke_matrix(l), pasted literally (the same B_2 as one_object.ipynb's, which is left as it is).
Run (repository root): sage -python intake/raw/plans_2026-11-21/exponent_torus/scratch/make_notebook.py <file with the matrices>"""
import ast, os, sys
import nbformat as nbf
from nbconvert.preprocessors import ExecutePreprocessor

mats = {}
for line in open(sys.argv[1]):
    l, rest = line.split(' ', 1)
    mats[int(l)] = ast.literal_eval(rest.strip())
OUT = os.path.join('intake', 'raw', 'plans_2026-11-21', 'exponent_torus', 'level167_exponents.ipynb')
md, code = nbf.v4.new_markdown_cell, nbf.v4.new_code_cell
fmt = lambda M: '[\n' + ',\n'.join('    ' + str(r) for r in M) + ']'
cells = [
md("""# Level 167 in exponents (2026-11-21)

The fifteen supersingular curves of characteristic 167 and their Hecke operators, read in exponents, with the work of
21 November in rh-lean beside each computation. A companion to `intake/raw/thesis_other/notes/turok_send/one_object.ipynb`
(the same matrix `B₂`), which is left as it is.

**How to read it.** Each section says which statements are proved in Lean (with the axiom line their build printed; **std** is
`[propext, Classical.choice, Quot.sound]`), which numbers are only computed here, and which are quick tests. Every number below
is recomputed when the notebook runs; the `assert` lines are the checks."""),
code("""import os, re, json, math
import numpy as np
# the repository root: the first parent folder holding lakefile.lean
ROOT = os.path.abspath('.')
while not os.path.exists(os.path.join(ROOT, 'lakefile.lean')):
    ROOT = os.path.dirname(ROOT)
print('repository root:', ROOT)"""),
md("""## 1. The matrices, and the Lean certificate

`T₂, T₃, T₅` are Sage's `BrandtModule(167).hecke_matrix(ℓ)` in one basis. The Lean certificate `c167 : BrandtCert 15` of
`Definitions/Def_RH_Tower_FillM8.lean` holds `B₂` in its own basis; the check is that the two have the same characteristic
polynomial."""),
code(f"""T = {{2: np.array({fmt(mats[2])}), 3: np.array({fmt(mats[3])}), 5: np.array({fmt(mats[5])})}}
n = 15
txt = open(os.path.join(ROOT, 'Definitions', 'Def_RH_Tower_FillM8.lean'), encoding='utf-8').read()
mm = re.search(r'def c167 : BrandtCert 15 := ⟨mkMat \\d+ (\\[\\[.*?\\]\\])', txt, re.S)
rows = json.loads(mm.group(1))
C = np.array([[rows[i][j] if i < len(rows) and j < len(rows[i]) else 0 for j in range(n)] for i in range(n)])
cp_sage, cp_lean = np.round(np.poly(T[2].astype(float))), np.round(np.poly(C.astype(float)))
print('characteristic polynomial of T_2 (Sage)       :', cp_sage.astype(int).tolist())
print('characteristic polynomial of c167.B (Lean)    :', cp_lean.astype(int).tolist())
assert (cp_sage == cp_lean).all()
for l in (2, 3, 5):
    assert (T[l].sum(axis=1) == l + 1).all()        # every row sums to l + 1: the photon
assert all((T[a] @ T[b] == T[b] @ T[a]).all() for a in (2, 3, 5) for b in (2, 3, 5))
print('row sums l + 1 and the three operators commute: checked')"""),
md("""## 2. Exponents: the rung multiplies the exponent

An eigenvalue of `T₂` is `λ = a + b` with `ab = 2`. The rung `k` in exponents is the power sum `aᵏ + bᵏ`; the Hecke operator
`T_{2ᵏ}` carries `Σ aⁱ b^{k−i}` instead. Summed over the fifteen curves, `2(2ᵏ + 1)` minus the power sum is the number of points
of `X₀(167)` over `𝔽_{2ᵏ}`.

Lean (`intake/raw/plans_2026-11-21/closed_polynomial/`): `RH.ExponentLadder.pw_double_norm`, the doubling `t ↦ t² − 2` of the
normalised power sum at every rung for every pair, std; `traces_167`, `hecke_traces_167`, `power_sums_167`, `point_counts_167`
on the certificate by the kernel, std (`ExponentLadder.out`). Rungs 4 to 8 below are computed only."""),
code("""lam = np.linalg.eigvals(T[2].astype(float)).astype(complex)
ab = 2.0
rows = []
for k in range(1, 9):
    a = (lam + np.sqrt(lam**2 - 4*ab)) / 2; b = (lam - np.sqrt(lam**2 - 4*ab)) / 2
    pw = float(np.sum(a**k + b**k).real)
    hk = float(np.sum(sum(a**i * b**(k - i) for i in range(k + 1))).real)
    pts = 2 * (2**k + 1) - pw
    rows.append((k, round(hk), round(pw), round(pts)))
print(' k   Hecke trace   power sum   points of X0(167) over F_{2^k}')
for k, hk, pw, pts in rows:
    print(f'{k:2d} {hk:12d} {pw:11d} {pts:12d}')
assert [r[3] for r in rows[:3]] == [2, 20, 8]          # the kernel-checked point_counts_167
assert [r[1] for r in rows[:3]] == [4, 20, 18] and [r[2] for r in rows[:3]] == [4, -10, 10]
# the ladder's doubling, eigenvalue by eigenvalue: t_k = (a^k + b^k) / sqrt(2)^k, t_{2k} = t_k^2 - 2
a = (lam + np.sqrt(lam**2 - 8)) / 2; b = (lam - np.sqrt(lam**2 - 8)) / 2
t = lambda k: (a**k + b**k) / np.sqrt(2)**k
print('max |t_2k - (t_k^2 - 2)| over k = 1..4 and the 15 eigenvalues:',
      max(float(np.max(np.abs(t(2*k) - (t(k)**2 - 2)))) for k in range(1, 5)))"""),
md("""## 3. The deficit is a point count against Weil's bound

The Hecke deficit `4ℓ − λ²` of one eigenvalue is the rung 2 in exponents, `2ℓ − (a² + b²)`. Summed over the fourteen cusp curves
it is the number of points of `X₀(167)` over `𝔽₄` minus Weil's lower bound `4 + 1 − 2·14·2` for genus 14.

Lean: `RH.ExponentDeficit.deficit_eq` (`[propext]`), `sum_deficit_eq_points`, `deficitTrace_eq_points`, `deficit_167`
(`71 = 20 − (−51)`, by the kernel), std (`ExponentDeficit.out`). The same 71 is the record's coin count
`pencilRHSZ 167 / 12` (`RH.LevelJoin.HeckeTwo.pencilTrace_167`)."""),
code("""trB2 = int(np.trace(T[2] @ T[2]))
deficit = 8 * (n - 1) - (trB2 - 9)
pointsF4 = 2 * (4 + 1) - (trB2 - 4 * n)
weil_lower = 4 + 1 - 2 * (n - 1) * 2
chi = lambda r, pos, zero: 0 if r in zero else (1 if r in pos else -1)
q = 167
c4, c3 = chi(q % 4, {1}, {0, 2}), chi(q % 3, {1}, {0})
c15 = 0 if q % 3 == 0 or q % 5 == 0 else (1 if q % 15 in {1, 2, 4, 8} else -1)
c7 = 0 if q % 7 == 0 else (1 if q % 7 in {1, 2, 4} else -1)
pencilRHSZ = 5 * (q - 1) + 12 + 9 * (1 - c4) + 8 * (1 - c3) - 24 * (1 - c15) - 12 * (1 - c7)
print('tr B^2 =', trB2, '| deficit (cusp trace of 8 - B^2) =', deficit, '| points over F4 =', pointsF4, '| Weil lower bound =', weil_lower)
print('coins at 167: chi_-4, chi_-3, chi_-15, chi_-7 =', c4, c3, c15, c7, '| pencilRHSZ(167) / 12 =', pencilRHSZ / 12)
assert deficit == 71 and pointsF4 == 20 and weil_lower == -51 and deficit == pointsF4 - weil_lower and pencilRHSZ == 12 * deficit"""),
md("""## 4. The angles

On the cusp space every eigenvalue is real and `|λ_ℓ| < 2√ℓ` (Deligne; in the record at every level from the FLT tree,
`RH.FLTRamanujan.Levels.ramanujan_every_level`, given its twenty FLT statements). So `λ_ℓ = 2√ℓ cos θ_ℓ` with `θ_ℓ` real,
and the rung `x` is `2ℓ^{x/2} cos(xθ_ℓ)` (`RH.ExponentEveryLevel.rung_every_level`, std). The photon is `ℓ + 1 = 2√ℓ cosh(½ log ℓ)`:
its angle is imaginary, `θ = i·½ log ℓ`. The three operators are diagonalised together; the golden pair is the pair with
`λ₂² + λ₂ − 1 = 0`."""),
code("""S = sum(c * T[l].astype(float) for l, c in ((2, 1.0), (3, 0.3711), (5, 0.1173)))
w, V = np.linalg.eig(S)
forms = []
for k in range(n):
    v = V[:, k].real if np.max(np.abs(V[:, k].imag)) < 1e-9 else V[:, k]
    lamk = {l: complex((T[l] @ v)[np.argmax(np.abs(v))] / v[np.argmax(np.abs(v))]).real for l in (2, 3, 5)}
    forms.append(lamk)
photon = [f for f in forms if abs(f[2] - 3) < 1e-9 and abs(f[3] - 4) < 1e-9 and abs(f[5] - 6) < 1e-9]
cusp = [f for f in forms if f not in photon]
assert len(photon) == 1 and len(cusp) == 14
print('photon: eigenvalues 3, 4, 6 = l + 1; angle at 2: i *', round(math.acosh(3 / (2 * math.sqrt(2))), 6), '= i * (1/2) log 2 =', round(0.5 * math.log(2), 6))
assert abs(math.acosh(3 / (2 * math.sqrt(2))) - 0.5 * math.log(2)) < 1e-12
theta = np.array([[math.acos(f[l] / (2 * math.sqrt(l))) for l in (2, 3, 5)] for f in cusp])
ratio = max(abs(f[l]) / (2 * math.sqrt(l)) for f in cusp for l in (2, 3, 5))
print('largest |lambda_l| / 2 sqrt l over the 14 cusp curves, l = 2, 3, 5:', round(ratio, 6))
assert ratio < 1
gold = [i for i, f in enumerate(cusp) if abs(f[2]**2 + f[2] - 1) < 1e-9]
print('golden pair: lambda_2 =', [round(cusp[i][2], 6) for i in gold], ' angles at 2:', [round(theta[i, 0], 6) for i in gold])
print('   lambda_3, lambda_5 on the golden pair:', [(round(cusp[i][3], 6), round(cusp[i][5], 6)) for i in gold])"""),
md("""## 5. On the torus

A cusp curve's angles `(θ₂, θ₃)` are a point of the torus; a zero `½ + iγ` of `ζ` has the angles `(γ log 2, γ log 3)`
(`RH.KerrModeMap.hecke_eq_cos`: `ℓ^ρ + ℓ^{1−ρ} = 2√ℓ cos(ω(ρ) log ℓ)`, `ω(ρ) = −i(ρ − ½)`, std), so all of `ζ`'s zeros on the
critical line lie on one line through the origin. Angles are folded into `[0, π]` (`θ` and `−θ` give one eigenvalue), so the line
becomes a billiard path. The rung `x` multiplies the curves' angles and moves the zeros along their line. The zeros are
`mpmath.zetazero`, found on the critical line: the picture draws the line, it does not test it. A zero off the line has a complex
angle and is not a point of the torus. The same drawing for all 58 certified levels is the first section of `dag/viewer/new.html`."""),
code("""import mpmath
import matplotlib.pyplot as plt
%matplotlib inline
gam = [float(mpmath.zetazero(k).imag) for k in range(1, 16)]
fold = lambda x: np.arccos(np.cos(x))
fig, axes = plt.subplots(1, 3, figsize=(15, 5))
for ax, x in zip(axes, (1, 2, 3)):
    tt = np.linspace(0, x * gam[-1], 20000)
    ax.plot(fold(tt * math.log(2)), fold(tt * math.log(3)), color='#7c3aed', lw=0.5, alpha=0.5)
    ax.scatter(fold(x * np.array(gam) * math.log(2)), fold(x * np.array(gam) * math.log(3)), color='#7c3aed', s=18, label="zeros of zeta")
    ax.scatter(fold(x * theta[:, 0]), fold(x * theta[:, 1]), color='#2f7d4f', s=40, label='the 14 cusp curves of level 167')
    ax.scatter(fold(x * theta[gold, 0]), fold(x * theta[gold, 1]), facecolors='none', edgecolors='#b7791f', s=160, lw=1.8, label='the golden pair')
    ax.set_xlim(0, math.pi); ax.set_ylim(0, math.pi); ax.set_aspect('equal')
    ax.set_xlabel('angle at 2'); ax.set_ylabel('angle at 3'); ax.set_title(f'rung x = {x}')
axes[0].legend(loc='upper right', fontsize=8)
plt.tight_layout(); plt.show()
print('first zeros of zeta used:', [round(g, 6) for g in gam[:5]], '...')
assert abs(gam[0] - 14.134725141734693) < 1e-9"""),
md("""## 6. What these give, and what is still open

- **Proved in Lean at 167, by the kernel:** the traces, the power sums, the point counts over `𝔽₂, 𝔽₄, 𝔽₈`, and the deficit
  `71 = 20 − (−51)`.
- **Proved in Lean for every pair, level and rung:** the doubling law of the exponents and the deficit as a point count (no
  hypotheses); `λ = 2√ℓ cos θ` with every rung `2ℓ^{x/2} cos(xθ)` at every prime level (given the twenty FLT statements).
- **Computed here only:** rungs 4 to 8, the angles at 3 and 5, the pictures.
- **Open:** the levels are nonnegative at every level, but `ζ`'s deficit is reached from them only through a convergence that
  is RH itself (`RH.HconvCore.hconv_iff_rh`, std); summed over the levels as traces they bound `ζ`'s prime sum only by about
  `x²` (`RH.LevelPencil.gz_le_of_pencils`, std, and its quick test). The root `RH.riemann_hypothesis` prints `sorryAx`.

The write-up of the day is `paper/path_2026-11-21.md`."""),
]
nb = nbf.v4.new_notebook(cells=cells, metadata={'kernelspec': {'display_name': 'Python 3', 'language': 'python', 'name': 'python3'}})
ep = ExecutePreprocessor(timeout=600, kernel_name='python3')
ep.preprocess(nb, {'metadata': {'path': os.path.dirname(OUT)}})
nbf.write(nb, OUT)
errs = [c for c in nb.cells if c.cell_type == 'code' for o in c.get('outputs', []) if o.get('output_type') == 'error']
print('wrote', OUT, '| code cells', sum(c.cell_type == 'code' for c in nb.cells), '| errors', len(errs))
for c in nb.cells:
    if c.cell_type == 'code':
        for o in c.outputs:
            if o.get('output_type') == 'stream':
                print(o['text'][:1500])
