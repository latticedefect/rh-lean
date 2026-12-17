import os, shutil, sys
REPO = '/Users/tomblackburn/Developer/rh-lean'
S1 = '/private/tmp/claude-501/s/824713970963/scratchpad'
S2 = '/private/tmp/claude-501/s/849481793763/scratchpad'
S3 = '/private/tmp/claude-501/s/882523829114/scratchpad'
S4 = '/private/tmp/claude-501/s/118674322886/scratchpad'
S5 = '/private/tmp/claude-501/s/793593296101/scratchpad'
I = 'intake/raw'
PRE = S3 + '/fetch/openai/repo/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026'
M = []
def add(src, dst):
    M.append((src, dst))
for f in ['addimp.py', 'addshim.py', 'portfix.py']:
    add(f'{S4}/{f}', f'{I}/plans_2026-12-14/grh_full_port/tools/{f}')
add(f'{S4}/gen_older.py', f'{I}/plans_2026-12-15/cd_data/gen_older.py')
add(f'{S5}/tools/portfix.py', f'{I}/plans_2026-12-13/rho_delta/grh_port/portfix.py')
add(f'{S1}/e8a/E8Anisotropy.v9.lean', f'{I}/plans_2026-12-14/e8_anisotropy/drafts/E8Anisotropy.v9.lean')
add(f'{S1}/e8a/build9.log', f'{I}/plans_2026-12-14/e8_anisotropy/drafts/build9.log')
add(f'{S1}/abceff_scratch/CutoffOne.lean', f'{I}/plans_2026-12-14/abc_effective/CutoffOne.lean')
add(f'{S1}/abceff_scratch/CutoffOne.out', f'{I}/plans_2026-12-14/abc_effective/CutoffOne.out')
add(f'{S1}/abceff_scratch/digits.py', f'{I}/plans_2026-12-14/abc_effective/scratch/digits.py')
add(f'{S1}/abceff_tools/classify.py', f'{I}/plans_2026-12-14/abc_effective_port/classify.py')
add(f'{S1}/abceff_tools/lake_cone_eff.py', f'{I}/plans_2026-12-14/abc_effective_port/lake_cone_eff.py')
add(f'{S1}/leech/port.py', f'{I}/plans_2026-12-14/leech_lattice/tools/port.py')
add(f'{S1}/leech/gen/fill.py', f'{I}/plans_2026-12-14/leech_lattice/tools/fill.py')
add(f'{S1}/leech/gen/LeechLattice.tmpl.lean', f'{I}/plans_2026-12-14/leech_lattice/tools/LeechLattice.tmpl.lean')
add(f'{S1}/st3/scripts/gen_lean.py', f'{I}/plans_2026-12-14/shtuka_three/gen_lean.py')
add(f'{S1}/st3/web_neighb/neighblist', f'{I}/plans_2026-12-14/shtuka_three/neighblist')
for f in ['certs2.py', 'certs3.py']:
    add(f'{S1}/turyn/{f}', f'{I}/plans_2026-12-14/turyn/{f}')
for f in ['gen_lean.sage', 'd16.sage']:
    add(f'{S1}/code_ladder/{f}', f'{I}/plans_2026-12-14/code_ladder/{f}')
for f in ['a.gp', 'cert.sage', 'perm.sage']:
    add(f'{S1}/ex167/{f}', f'{I}/plans_2026-12-14/exchange_167/{f}')
for f in ['anisotropy_ladder.sage', 'extra.sage', 'gaps24.sage', 'gaps32.sage', 'niemeier_mass.sage']:
    add(f'{S1}/dig2/ladder/{f}', f'{I}/plans_2026-12-14/thesis_dig/scratch/ladder/{f}')
add(f'{S1}/dig2/ladder/dl/cl2003.txt', f'{I}/plans_2026-12-14/thesis_dig/scratch/ladder/dl/cl2003.txt')
add(f'{S1}/dig2/ladder/dl/cl2003.pdf', 'literature/papers/2003.08703v1.pdf')
for f in ['grammar_test.py', 'grammar_test_out.json', 'multiplicity.py', 'side_checks.py']:
    add(f'{S1}/dig2/constants/{f}', f'{I}/plans_2026-12-14/thesis_dig/scratch/constants/{f}')
for f in ['checks.py', 'checks2.py']:
    add(f'{S1}/dig2/blackholes/{f}', f'{I}/plans_2026-12-14/thesis_dig/scratch/blackholes/{f}')
for f in ['checks.py', 'checks.out']:
    add(f'{S1}/dig2/gauge/{f}', f'{I}/plans_2026-12-14/thesis_dig/scratch/gauge/{f}')
add(f'{S1}/dig2/RULES.md', f'{I}/plans_2026-12-14/thesis_dig/scratch/RULES.md')
for sub, files in [('A', ['check1.py', 'check2.py', 'check3.py']), ('B', ['chk1.py', 'chk2.py', 'chk3.py']),
                   ('C', ['check1.py', 'check2.py']), ('D1', [f'check{i}.sage' for i in range(1, 7)]),
                   ('D2', ['walks.py', 'bern.py', 'checks2.py'])]:
    for f in files:
        add(f'{S1}/fs/{sub}/{f}', f'{I}/plans_2026-12-14/fresh_start_dig/scratch/{sub}/{f}')
add(f'{S1}/frey3d/index.html', 'dag/viewer/frey3d.html')
for f in sorted(os.listdir(f'{S1}/intake/work')):
    if f.endswith(('.py', '.sh')):
        add(f'{S1}/intake/work/{f}', f'{I}/plans_move_2026-12-14/scripts/{f}')
for f in sorted(os.listdir(f'{S1}/intake/scr')):
    if f.endswith(('.py', '.sh')):
        add(f'{S1}/intake/scr/{f}', f'{I}/scratch_rescue_2026-12-14/scripts/{f}')
add(f'{S1}/flt18.py', f'{I}/plans_2026-11-16/brandt_ramanujan/scratch/flt18.py')
add(f'{S2}/zeros_map.md', f'{I}/plans_2026-12-16/dedekind_line/zeros_map.md')
add(f'{S2}/zagent_core/notes.md', f'{I}/plans_2026-12-16/dedekind_line/zeros_map_helper_notes.md')
for f in sorted(os.listdir(f'{S2}/ztools')):
    add(f'{S2}/ztools/{f}', f'{I}/plans_2026-12-16/dedekind_line/ztools/{f}')
add(f'{S2}/wh/explore.py', f'{I}/plans_2026-12-16/wilson_bessel/scratch/explore.py')
for f in ['gen_unit64.py', 'closure.py', 'closure_order.txt']:
    add(f'{S3}/{f}', f'scripts/pipeline/{f}')
add(f'{PRE}/build/main.tex', f'{I}/plans_2026-12-12/glued_genus/upstream/openai-erh/preprint/main.tex')
add(f'{PRE}/paper.pdf', f'{I}/plans_2026-12-12/glued_genus/upstream/openai-erh/preprint/paper.pdf')
add(f'{PRE}/README.md', f'{I}/plans_2026-12-12/glued_genus/upstream/openai-erh/preprint/README.md')
add(f'{S3}/fetch/openai/repo/LICENSE', f'{I}/plans_2026-12-12/glued_genus/upstream/openai-erh/preprint/LICENSE')
missing = [s for s, _ in M if not os.path.exists(s)]
clash = [d for s, d in M if os.path.exists(os.path.join(REPO, d))]
print(len(M), 'files; missing sources:', missing, '; targets that exist:', clash)
if '--go' in sys.argv and not missing:
    for s, d in M:
        t = os.path.join(REPO, d)
        if os.path.exists(t):
            continue
        os.makedirs(os.path.dirname(t), exist_ok=True)
        shutil.copy2(s, t)
    print('placed', sum(1 for _, d in M), 'files')
    open(os.path.join(REPO, 'intake/raw/plans_2026-12-17/scratch_audit/PLACED.tsv'), 'w').write(
        'source\ttarget\n' + ''.join(f'{s}\t{d}\n' for s, d in M))
