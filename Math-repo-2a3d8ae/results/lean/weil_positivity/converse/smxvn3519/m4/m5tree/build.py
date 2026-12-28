import os, re, subprocess, sys, concurrent.futures

files = [f[:-5] for f in os.listdir('.') if f.endswith('.lean')]
local = set(files)
deps = {}
for f in files:
    with open(f + '.lean') as fh:
        src = fh.read()
    imps = re.findall(r'^import\s+(\S+)', src, re.M)
    deps[f] = [i for i in imps if i in local]

built = set()
order = []
while len(built) < len(files):
    ready = [f for f in files if f not in built and all(d in built for d in deps[f])]
    if not ready:
        print("cycle", [f for f in files if f not in built])
        sys.exit(1)
    for f in sorted(ready):
        order.append(f); built.add(f)

print("TOTAL", len(order))
env = os.environ.copy()
env['LEAN_PATH'] = os.getcwd() + ':' + env.get('LEAN_PATH','')

def build(f):
    if os.path.exists(f + '.olean') and os.path.getmtime(f + '.olean') >= os.path.getmtime(f + '.lean'):
        return (f, 0, 'cached')
    p = subprocess.run(['lean', '-o', f + '.olean', f + '.lean'], env=env, capture_output=True, text=True)
    return (f, p.returncode, (p.stdout + p.stderr)[-2000:])

# build sequentially in topo order for safety
for f in order:
    name, rc, out = build(f)
    print(name, rc, flush=True)
    if rc != 0:
        print(out)
        sys.exit(1)
