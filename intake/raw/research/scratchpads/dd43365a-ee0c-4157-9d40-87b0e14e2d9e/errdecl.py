import re, sys
seen = set()
for l in open(sys.argv[1]):
    m = re.match(r'error: (\S+\.lean):(\d+):\d+: (.*)', l)
    if not m: continue
    f, n, msg = m.group(1), int(m.group(2)), m.group(3)
    lines = open(f).read().split('\n')
    i = n - 1
    while i >= 0 and not re.match(r'(private |protected )?(theorem|lemma|def|noncomputable def|abbrev|instance)\s', lines[i]):
        i -= 1
    name = lines[i].split()[1] if not lines[i].startswith(('private','protected')) else lines[i].split()[2]
    if (f, name) in seen: continue
    seen.add((f, name))
    # statement: up to ':= by' / ':='
    j = i; st = []
    while j < len(lines):
        st.append(lines[j])
        if re.search(r':=\s*(by)?\s*$', lines[j]): break
        j += 1
    print(f'## {f}:{i+1} {name}  [{msg[:60]}]')
    print('\n'.join(st[:14]))
