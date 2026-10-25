import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'deps.py')).read().split("target = sys.argv[1]")[0])
src, top = sys.argv[1], sys.argv[2]
cl = closure(top)
down = [m for m in cl if src in closure(m) and m != src]
print(len(down), 'modules between', src.split('.')[-1], 'and', top.split('.')[-1])
