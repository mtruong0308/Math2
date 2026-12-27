#!/usr/bin/env python3
"""Build results/kk-deep-dive.pdf from the ten Kaluza–Klein deep-dive notes.

The volume is the concatenation of the ten `kk-*.md` reports (19 December 2026)
with a short preface and \\newpage between notes.  pandoc converts it to a
standalone .tex with `tex_math_single_backslash` (three notes write their
display maths as \\[...\\]); two constructs xdvipdfmx cannot ship out are
patched in the .tex only (\\tilde\\Box / \\hat\\Box, and the U+220E end-of-proof
glyph, which DejaVu Serif lacks); xelatex is run three times for the TOC.

Usage: python3 results/build_kk_deep_dive.py
"""
import os, subprocess, sys, shutil, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))          # results/
OUT_PDF = os.path.join(HERE, 'kk-deep-dive.pdf')

HEADER = r"""\usepackage{amsmath,amssymb}
\newcommand{\C}{\mathbb{C}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\Q}{\mathbb{Q}}
\newcommand{\R}{\mathbb{R}}
"""

notes = [
    ('kk-classical-reduction.md', 'Classical Kaluza–Klein reduction: exact action, spectrum, duality, and one-loop sums'),
    ('kk-prime-heat-trace.md', 'The prime-restricted KK circle: heat trace, spectral zeta, and the $1/\\log(1/t)$ transseries'),
    ('kk-prime-zeta-value-distribution.md', 'Value distribution of the prime zeta function on vertical lines'),
    ('kk-sieve-ramanujan.md', 'Finite sieve stages, Ramanujan duality, and modularity of prime-restricted KK towers'),
    ('kk-primon-gas.md', 'Euler products and second quantisation of prime-restricted towers'),
    ('kk-weil-explicit-formula.md', "Weil's explicit formula, zeta zeros as dual spectrum, and the prime-restricted KK zeta"),
    ('kk-rphi-cone-sums.md', 'Cone-restricted indefinite KK sums at quadratic irrationals'),
    ('kk-rphi-normalisation.md', 'The $r=\\varphi$ cone-sum normalisation, with the Krein-paper coefficient'),
    ('kk-lean-audit.md', 'Independent audit report — Task A4 / B4'),
    ('kk-audit-synthesis.md', 'Kaluza–Klein theory and summation over primes: independent audit, corrections and synthesis'),
]

def main():
    build = tempfile.mkdtemp(prefix='kk-deep-dive-', dir=HERE)
    try:
        md = os.path.join(build, 'kk-deep-dive.md')
        tex = os.path.join(build, 'kk-deep-dive.tex')
        hdr = os.path.join(build, 'h.tex')
        open(hdr, 'w', encoding='utf-8').write(HEADER)

        out = []
        out.append('---\n')
        out.append('title: "Kaluza–Klein theory and summation over primes: deep-dive notes"\n')
        out.append('date: "19 December 2026"\n')
        out.append('---\n\n')
        out.append('This volume collects the ten Kaluza–Klein deep-dive notes written on 19 December 2026 '
                   '(swarm `smxut12bf`, its two audit notes, and the Lean statement audit). The notes are reproduced '
                   'from the `results/kk-*.md` files; each is self-contained with its own notation and equation numbering. '
                   'Scripts and certificates named in the text live alongside the markdown in `results/`.\n\n')
        out.append('1. ' + notes[0][1] + ' (`' + notes[0][0] + '`)\n')
        for i, (fn, ti) in enumerate(notes[1:], start=2):
            out.append('%d. %s (`%s`)\n' % (i, ti, fn))
        out.append('\n')
        for i, (fn, ti) in enumerate(notes):
            src = open(os.path.join(HERE, fn), encoding='utf-8').read()
            if i > 0:
                out.append('\n\\newpage\n\n')
            out.append(src.rstrip() + '\n')
        open(md, 'w', encoding='utf-8').write(''.join(out))

        cmd = ['pandoc', '-f', 'markdown+tex_math_single_backslash', md, '-s', '-o', tex,
               '-H', hdr, '-V', 'mainfont=DejaVu Serif', '-V', 'monofont=DejaVu Sans Mono',
               '-V', 'fontsize=10pt', '-V', 'geometry:margin=1in', '--toc', '--toc-depth=1']
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stderr[-4000:]); return r.returncode

        t = open(tex, encoding='utf-8').read()
        fixes = [(r'\tilde\Box', r'\tilde{\mathbin{\Box}}'), (r'\hat\Box', r'\hat{\mathbin{\Box}}'),
                 ('\u220e', r'\ensuremath{\blacksquare}'),
                 ('\U0001D4B5', 'Z'), ('\U0001D4D5', 'F'), ('\U0001D4DD', 'N')]
        for a, b in fixes:
            n = t.count(a)
            if n:
                print('patching %d x %r' % (n, a))
            t = t.replace(a, b)
        open(tex, 'w', encoding='utf-8').write(t)

        for k in range(3):
            rr = subprocess.run(['xelatex', '-interaction=nonstopmode', '-halt-on-error', 'kk-deep-dive.tex'],
                                cwd=build, capture_output=True, text=True)
            print('xelatex pass', k + 1, 'rc =', rr.returncode)
            if rr.returncode != 0:
                sys.stdout.write(rr.stdout[-3000:]); return rr.returncode
        shutil.copyfile(os.path.join(build, 'kk-deep-dive.pdf'), OUT_PDF)
        print('wrote', OUT_PDF, os.path.getsize(OUT_PDF), 'bytes')
        return 0
    finally:
        shutil.rmtree(build, ignore_errors=True)

if __name__ == '__main__':
    sys.exit(main())
