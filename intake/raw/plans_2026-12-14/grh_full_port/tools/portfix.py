"""Call-site repairs for the grh-compact port, the earlier port's conventions. Usage: portfix.py <rule> <file>..."""
import re, sys
TAG = {
 'ddx': "-- PORT: PowerSeries.derivative (notation d⁄dX) takes R explicitly at our pin (variable (R) in), implicitly at theirs",
 'pderiv': "-- PORT: MvPowerSeries.pderiv takes R explicitly at our pin and field notation through its coercion needs their Lean",
}
def tag_lines(old, new, tag):
    ol, nl = old.split('\n'), new.split('\n')
    assert len(ol) == len(nl)
    return '\n'.join(n + ('' if o == n or '-- PORT' in n else '  ' + tag) for o, n in zip(ol, nl))
rule = sys.argv[1]
for p in sys.argv[2:]:
    s = open(p).read()
    if rule == 'ddx':
        new = re.sub(r'd⁄dX(?=[ \n])(?! _[ \n])', 'd⁄dX _', s)
    elif rule == 'pderiv':
        new = re.sub(r'(\b[\w.₀-₉]+|\))\.pderiv ([\w₀-₉]+)', lambda m: f'MvPowerSeries.pderiv _ {m.group(2)} {m.group(1)}', s)
    if new != s:
        open(p, 'w').write(tag_lines(s, new, TAG[rule]))
        print(p, sum(1 for a, b in zip(s.split('\n'), new.split('\n')) if a != b), 'lines')
