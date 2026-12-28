#!/usr/bin/env python3
"""Nested full sweep: compile every .lean file under results/lean/** (below the top
level) in dependency order within its directory, in a scratch copy of the tree.
Writes results/lean_sweep_nested.txt (same columns as results/lean_sweep.txt).
"""
import os, re, sys, shutil, subprocess, hashlib, datetime

ROOT = os.getcwd()
SRC = os.path.join(ROOT, 'results/lean')
WORK = os.path.join(ROOT, '.scratch/sweep_tree/lean')
CACHE = os.path.join(ROOT, '.scratch/sweep_cache')
OUT = os.path.join(ROOT, 'results/lean_sweep_nested.txt')
LOGS = os.path.join(ROOT, '.scratch/sweeplogs_nested')

STD = re.compile(r'^(Mathlib|Init|Lean|Std|Aesop|Qq|LeanSearchClient|Plausible|Batteries|ImportGraph|ProofWidgets|Cslib|Lake|Cli)(\..*)?$')

def sha_file(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()[:20]

def main():
    os.makedirs(LOGS, exist_ok=True); os.makedirs(CACHE, exist_ok=True)
    if os.path.isdir(WORK):
        shutil.rmtree(WORK)
    shutil.copytree(SRC, WORK)
    dirs = []
    for root, ds, fs in os.walk(WORK):
        ds[:] = [d for d in ds if d not in ('.scratch', '.git')]
        if any(f.endswith('.lean') for f in fs) and os.path.abspath(root) != os.path.abspath(WORK):
            dirs.append(root)
    dirs.sort(key=lambda p: (-p.count('/'), p))  # deepest first: subdir oleans available to parents
    ntot = nfail = nsorry = ncycle = ncached = 0
    with open(OUT, 'w') as out:
        out.write('# Lean sweep (nested, full), %s\n' % datetime.datetime.utcnow().strftime('%Y-%m-%dT%H:%M:%SZ'))
        out.write('# columns: file<TAB>lines<TAB>exit<TAB>sorryAx<TAB>axioms\n')
        out.flush()
        for d in dirs:
            rel = os.path.relpath(d, WORK)  # e.g. weil_positivity/contour/m4
            srcdir = os.path.join(SRC, rel)
            names = sorted(f[:-5] for f in os.listdir(d) if f.endswith('.lean'))
            # special staging
            extra = ''
            if rel == 'kk_fibre_complete':
                extra = ':' + os.path.join(d, 'kk_fibre')
            if rel == 'kk_fibre_m4':
                parent = os.path.dirname(srcdir)
                for f in os.listdir(os.path.join(parent, 'kk_fibre')):
                    if f.endswith('.lean'):
                        shutil.copy2(os.path.join(parent, 'kk_fibre', f), os.path.join(d, f))
                shutil.copy2(os.path.join(parent, 'AmplitudePhi.lean'), os.path.join(d, 'AmplitudePhi.lean'))
                names = sorted(f[:-5] for f in os.listdir(d) if f.endswith('.lean'))
            # converse round (smxvn3519/m4): work/ imports Reduction and ArchUnconditional from ../m5tree
            if rel == 'weil_positivity/converse/smxvn3519/m4/work':
                extra = ':' + os.path.join(os.path.dirname(d), 'm5tree')
            # prime zeta round (smxvnxt55/m1): package layout PrimeZeta/*.lean, modules named PrimeZeta.<X>
            if rel == 'prime_zeta/smxvnxt55/m1/PrimeZeta':
                extra = ':' + os.path.dirname(d)
            deps = {}
            for n in names:
                s = open(os.path.join(d, n + '.lean'), encoding='utf-8', errors='replace').read()
                deps[n] = [i for i in re.findall(r'^import\s+(\S+)', s, re.M) if i in names]
            built = set(); order = []
            while True:
                ready = sorted(n for n in names if n not in built and all(x in built for x in deps[n]))
                if not ready: break
                for n in ready: order.append(n); built.add(n)
            cyc = sorted(set(names) - built)
            env = os.environ.copy()
            env['LEAN_PATH'] = d + extra + ':' + env.get('LEAN_PATH', '')
            print('== %s (%d files)' % (rel, len(names)), flush=True)
            for n in cyc:
                ntot += 1; ncycle += 1; nfail += 1
                ln = sum(1 for _ in open(os.path.join(d, n + '.lean'), encoding='utf-8', errors='replace'))
                out.write('%s\t%d\tCYCLE\t?\t(cycle)\n' % ('lean/' + rel + '/' + n + '.lean', ln)); out.flush()
            for n in order:
                ntot += 1
                src = os.path.join(d, n + '.lean')
                ln = sum(1 for _ in open(src, encoding='utf-8', errors='replace'))
                # cache key: module name + content + imported local contents (by name/hash)
                h = sha_file(src)
                imph = tuple((i, sha_file(os.path.join(d, i + '.lean'))) for i in sorted(deps[n]))
                key = hashlib.sha256((n + '|' + h + '|' + str(imph)).encode()).hexdigest()[:24]
                cpath = os.path.join(CACHE, key + '.olean')
                if os.path.exists(cpath):
                    shutil.copy2(cpath, os.path.join(d, n + '.olean'))
                    ncached += 1
                    # cached result: keep exit/sorry/axioms, but write this file's path and line count
                    parts = open(cpath + '.meta').read().rstrip('\n').split('\t')
                    out.write('%s\t%d\t%s\t%s\t%s\n' % ('lean/' + rel + '/' + n + '.lean', ln, parts[2], parts[3], parts[4]))
                    out.flush()
                    continue
                p = subprocess.run(['lean', '-o', n + '.olean', n + '.lean'], cwd=d, env=env,
                                   capture_output=True, text=True, timeout=1200)
                txt = (p.stdout or '') + (p.stderr or '')
                open(os.path.join(LOGS, re.sub(r'[^A-Za-z0-9]+', '_', rel) + '_' + n + '.log'), 'w').write(txt)
                rc = p.returncode
                sor = 'YES' if ('sorryAx' in txt or "declaration uses 'sorry'" in txt) else 'no'
                ax = ';'.join(sorted(set(m.strip() for m in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', txt)))).replace('\n', ' ')
                if not ax: ax = '(none reported)'
                row = '%s\t%d\t%s\t%s\t%s\n' % ('lean/' + rel + '/' + n + '.lean', ln, rc, sor, ax)
                out.write(row); out.flush()
                if rc == 0:
                    shutil.copy2(os.path.join(d, n + '.olean'), cpath)
                    open(cpath + '.meta', 'w').write(row)
                else:
                    nfail += 1
                    print('   FAIL %s rc=%s' % (n, rc), flush=True)
                if sor == 'YES': nsorry += 1
        out.write('# summary: files=%d failures=%d cycle=%d sorryAx=%d cached=%d\n' % (ntot, nfail, ncycle, nsorry, ncached))
    print('NESTED SWEEP DONE files=%d failures=%d cycle=%d sorryAx=%d cached=%d' % (ntot, nfail, ncycle, nsorry, ncached))

if __name__ == '__main__':
    main()
