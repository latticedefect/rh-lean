#!/usr/bin/python3
# gen_m8_lean.py -- formats m8_levels.json (output of gen_m8.sage) as the Lean data section of FillM8.lean.  Pure formatting.
import json, sys
d = json.load(open('m8_levels.json'))
def rat(p):
    n, m = p
    if m == 1: return str(n) if n >= 0 else f'({n})'
    return f'({n}/{m})'
out = []
for r in d:
    q, n = r['q'], r['n']
    rows = ', '.join('[' + ', '.join(map(str, row)) + ']' for row in r['B'])
    mass = ', '.join(map(str, r['mass']))
    fr = ', '.join(map(str, r['fr']))
    L = r['L']
    low = ', '.join('[' + ', '.join(rat(L[i][j]) for j in range(i)) + ']' for i in range(n))
    D = ', '.join(rat(p) for p in r['D'])
    out.append(f'''
/-! ### q = {q}  (`H = {n}` supersingular classes) -/
def c{q} : BrandtCert {n} := ⟨mkMat {n} [{rows}],
  ![{mass}], ![{fr}]⟩
theorem good{q} : c{q}.Good {q} := by decide +kernel
def r{q} : RamCert {n} := ⟨mkLow {n} [{low}],
  ![{D}]⟩
theorem ram{q} : r{q}.Good c{q} := by decide +kernel
noncomputable def LD{q} : LevelData (Fin {n}) := c{q}.toLevelData (by norm_num) (by norm_num) good{q}
theorem b{q} : LevelBundle {q} := c{q}.bundle (by norm_num) (by norm_num) good{q} r{q} ram{q}
''')
qs = [r['q'] for r in d]
out.append('''
/-! ## The tower of proved levels -/

/-- The primes `q` with a proved level in this file (all primes `11 ≤ q ≤ 293`). -/
def levelPrimes : List ℕ := %s

theorem levelPrimes_length : levelPrimes.length = %d := by decide

/-- **Proved levels at %d primes.** For every `q` in `levelPrimes`: kernel-checked Brandt data (`BrandtFacts` at `ℓ = 2`,
Fricke, Eichler's mass formula, dimension `= ssCount q`), a kernel-checked rational `LDLᵀ` certificate of Ramanujan at
`ℓ = 2`, and a `CascadeLevel` at `q` of that dimension with `hodge` proved. -/
theorem tower_levels : ∀ q ∈ levelPrimes, LevelBundle q := by
  intro q hq
  simp only [levelPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with %s
  %s

end RH.Plans.FillM8
''' % (str(qs), len(qs), len(qs), ' | '.join(['rfl']*len(qs)), '\n  '.join(f'· exact b{q}' for q in qs)))
open('_data.lean.txt', 'w').write(''.join(out))
