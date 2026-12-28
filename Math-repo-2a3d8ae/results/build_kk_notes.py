#!/usr/bin/env python3
"""Rebuild the standalone `results/kk-*.pdf` notes from their `results/kk-*.md` sources.

Each note's first `# ` heading becomes the document title (pandoc title metadata),
the rest is converted with `markdown+tex_math_single_backslash` (some notes use
\\(...\\)/\n\\[...\\] math), compiled with xelatex and DejaVu fonts (the same
pipeline as `build_kk_deep_dive.py`).  A few constructs xdvipdfmx cannot ship out are
patched in the generated .tex only.

Usage: python3 results/build_kk_notes.py [note ...]     (default: all ten notes)
"""
import os, subprocess, sys, shutil, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

HEADER = r"""\usepackage{amsmath,amssymb}
\newcommand{\C}{\mathbb{C}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\Q}{\mathbb{Q}}
\newcommand{\R}{\mathbb{R}}
"""

NOTES = ['kk-6d-2time', 'kk-ctc', 'kk-modular', 'kk-phi-lean', 'kk-primes', 'kk-rh',
         'kk-simul', 'kk-sum', 'kk-lit-review', 'kk-lorentz']

# .tex-only patches: constructs xdvipdfmx/DejaVu cannot handle
FIXES = [(r'\tilde\Box', r'\tilde{\mathbin{\Box}}'), (r'\hat\Box', r'\hat{\mathbin{\Box}}'),
         ('\u220e', r'\ensuremath{\blacksquare}'),
         ('\U0001D4B5', 'Z'), ('\U0001D4D5', 'F'), ('\U0001D4DD', 'N'),
         ('\u2192', r'\ensuremath{\rightarrow}'), ('\u2080', r'\ensuremath{_0}')]


def build(name, builddir):
    src = os.path.join(HERE, name + '.md')
    text = open(src, encoding='utf-8').read()
    lines = text.split('\n')
    title, rest = name.replace('kk-', ''), text
    if lines and lines[0].startswith('# '):
        title, rest = lines[0][2:].strip(), '\n'.join(lines[1:])
    md = os.path.join(builddir, name + '.md')
    tex = os.path.join(builddir, name + '.tex')
    hdr = os.path.join(builddir, 'h.tex')
    open(hdr, 'w', encoding='utf-8').write(HEADER)
    open(md, 'w', encoding='utf-8').write('---\ntitle: "%s"\n---\n\n%s' % (title.replace('"', '\\"'), rest))

    cmd = ['pandoc', '-f', 'markdown+tex_math_single_backslash', md, '-s', '-o', tex,
           '-H', hdr, '-V', 'mainfont=DejaVu Serif', '-V', 'monofont=DejaVu Sans Mono',
           '-V', 'fontsize=10pt', '-V', 'geometry:margin=2.4cm', '--toc', '--toc-depth=2']
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write(r.stderr[-2000:]); return False

    t = open(tex, encoding='utf-8').read()
    for a, b in FIXES:
        t = t.replace(a, b)
    open(tex, 'w', encoding='utf-8').write(t)

    for k in range(3):
        rr = subprocess.run(['xelatex', '-interaction=nonstopmode', '-halt-on-error', name + '.tex'],
                            cwd=builddir, capture_output=True, text=True)
        if rr.returncode != 0:
            sys.stdout.write(rr.stdout[-2500:]); print(name, 'xelatex pass', k + 1, 'FAILED'); return False
    pdf = os.path.join(builddir, name + '.pdf')
    shutil.copyfile(pdf, os.path.join(HERE, name + '.pdf'))
    log = os.path.join(builddir, name + '.log')
    miss = sum(1 for ln in open(log, encoding='utf-8', errors='ignore') if 'Missing character' in ln) if os.path.exists(log) else -1
    print('built %s.pdf (%d bytes, missing-glyph warnings: %d)' % (name, os.path.getsize(pdf), miss))
    return True


def main():
    names = sys.argv[1:] or NOTES
    builddir = tempfile.mkdtemp(prefix='kk-notes-', dir=HERE)
    ok = True
    try:
        for n in names:
            ok = build(n, builddir) and ok
    finally:
        shutil.rmtree(builddir, ignore_errors=True)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
