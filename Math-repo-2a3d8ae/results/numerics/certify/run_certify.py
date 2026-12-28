"""Reproduce a certified enclosure for a_eta(sqrt D) by either route.

    python3 run_certify.py collapse 34 15000     # Euler-Maclaurin, closed-form p-sum
    python3 run_certify.py enumerate 21 1000000   # reduced-pair enumeration

Both print [lo, hi] and the width.  `collapse` truncates only in q, whose tail is
v^6 Q^-5/5 + v^4 Q^-4/(16 sqrt D); `enumerate` truncates in N = p^2-Dq^2, whose tail is
bounded in appendices of the paper.  The two share no code path beyond integer arithmetic.
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

def main():
    if len(sys.argv) < 4:
        print(__doc__); return 1
    mode, D, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if mode == 'enumerate':
        sys.path.insert(0, os.path.join(HERE, 'enum'))
        from enumerate import certify, show
        show(certify(D, N))
    else:
        from collapse import primary, fund, a_eta
        from ivlib import sqrt_int, Iv
        u, v = fund(D)
        Piv, info = primary(D, N, sqrt_int(D))[:2]
        val, L, z6 = a_eta(D, Piv)
        print("D=%d  eps=%d+%d sqrt(%d)  Q=%d" % (D, u, v, D, N))
        print("  P in [%s, %s]" % (Piv.lo_str(30) if hasattr(Piv,'lo_str') else Piv.lo,
                                   Piv.hi_str(30) if hasattr(Piv,'hi_str') else Piv.hi))
        print("  a_eta in [%s, %s]" % (val.lo, val.hi))
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
