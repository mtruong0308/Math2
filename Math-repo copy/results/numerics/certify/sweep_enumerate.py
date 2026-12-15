"""Enumerate-route enclosures for the thirty entries of Appendix C, and the cross-check
against the collapse-route enclosures in .scratch/phi/cert30.json.

    python3 sweep_enumerate.py [X]

Writes cert30_enumerate.json (D -> [lo, hi, width, tail]) and prints, per entry, the width,
whether the two independent routes overlap, and whether the printed 11-decimal value of
Appendix C lies in the intersection rounded to eleven decimals.
"""
import json, os, re, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'enum'))
from enumerate import certify

DS = [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30,
      31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 47]
PRINTED = {2:'1.30708232948',3:'1.55407846382',5:'0.73402109142',6:'0.92274340143',
 7:'0.82935383302',10:'0.56725398061',11:'0.69138420866',13:'0.31558949242',
 14:'0.67439376005',15:'0.98736043189',17:'0.48857037595',19:'0.35913004129',
 21:'0.44807392423',22:'0.36725278445',23:'0.59198870429',26:'0.44128107419',
 29:'0.21724159006',30:'0.66200338097',31:'0.29087751771',33:'0.55153163068',
 34:'0.53918472635',35:'0.82153643667',37:'0.40899166621',38:'0.47381361411',
 39:'0.52154633962',41:'0.24974672524',42:'0.62676740327',43:'0.23331572700',
 46:'0.22846799892',47:'0.50175316701'}

def main():
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
    old = {}
    p = os.path.join(HERE, 'cert30.json')
    if os.path.exists(p):
        old = {int(k): v for k, v in json.load(open(p)).items()}
    out = {}
    print(' D    width      tail<=     two routes overlap   printed ok')
    for D in DS:
        r = certify(D, X)
        lo, hi = float(r['lo']), float(r['hi'])
        out[D] = [str(r['lo']), str(r['hi']), float(r['width']), float(r['tail'])]
        ov = ''
        if D in old:
            olo, ohi = old[D]
            ov = 'yes' if (lo <= ohi and olo <= hi) else 'NO'
        pk = ''
        if D in PRINTED:
            v = float(PRINTED[D])
            pk = 'yes' if abs(v - (lo + hi) / 2) <= (hi - lo) / 2 + 0.5e-11 + 1e-14 else 'NO'
        print('%3d  %.3e  %.3e   %-4s               %s' % (D, float(r['width']), float(r['tail']), ov, pk))
        sys.stdout.flush()
    json.dump(out, open(os.path.join(HERE, 'cert30_enumerate.json'), 'w'), indent=1)
    ws = sorted(v[2] for v in out.values())
    print('widths: min %.2e median %.2e max %.2e' % (ws[0], ws[len(ws)//2], ws[-1]))

if __name__ == '__main__':
    main()
