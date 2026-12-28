"""Closed formula for the carry defect tau and exact checks.

Builds on qflib.py (copied from the accepted report .ultramath/smxpx42rt/m6/scripts/qflib.py;
exact integer/Fraction arithmetic only).

Conventions (accepted):
  A != 0 finite metric group, ell = ell(A) = max_p ell_p(A), c = c(A) in Z/8,
  eps = eps^+_ell(A) in {0,1} the positive-definite Nikulin boundary bit,
  chat(c) = c for c in {1,...,7}, chat(0) = 8,
  tau(A) = (s_min(A) - chat(c(A)))/8  (tau(0)=0).
"""
from fractions import Fraction
import qflib


def chat(c):
    c %= 8
    return 8 if c == 0 else c


def cbar(c):
    return c % 8


def tau_from_smin(s, c):
    """(s - chat(c))/8, exact integer division."""
    num = s - chat(c)
    assert num % 8 == 0, (s, c, num)
    return num // 8


def boundary_bit(blocks):
    """Positive-definite boundary bit eps^+_ell at rank ell (evaluated always)."""
    N = qflib.blocks_order(blocks)
    lens = qflib.blocks_lengths(blocks)
    ell = max(lens.values()) if lens else 0
    ok, details = qflib.boundary_conditions(blocks, sign=1)
    return (1 if ok else 0), details


def tau_formula(blocks):
    """The closed formula tau = floor(ell/8) + [b>cbar] - [c=0] + [b=cbar and eps=0]."""
    N = qflib.blocks_order(blocks)
    if N == 1:
        return 0
    c = qflib.blocks_c(blocks) % 8
    lens = qflib.blocks_lengths(blocks)
    ell = max(lens.values())
    a, b = divmod(ell, 8)
    cb = c % 8
    eps, _ = boundary_bit(blocks)
    val = (a
           + (1 if b > cb else 0)
           - (1 if c == 0 else 0)
           + (1 if (b == cb and eps == 0) else 0))
    return val


def tau_qs_relation(blocks):
    """Return tuple (tau, q_s, delta_m6, ell, c, eps) and verify the exact relations.

    q_s = (s_min - cbar)/8 (m3), delta_m6 = s_min - ell (m6),
    tau = q_s - [c=0] + [A=0]  (A=0 only for the empty/trivial blocks),
    s_min = chat(c) + 8*tau,  s_min = ell + delta_m6.
    """
    N = qflib.blocks_order(blocks)
    if N == 1:
        return dict(N=1, tau=0, q_s=0, delta_m6=0, ell=0, c=0, eps=1,
                    s_min=0, s_min2=0)
    c = qflib.blocks_c(blocks) % 8
    lens = qflib.blocks_lengths(blocks)
    ell = max(lens.values())
    eps, _ = boundary_bit(blocks)
    s = qflib.s_min_from_blocks(blocks)
    tau = tau_from_smin(s, c)
    tau2 = tau_formula(blocks)
    assert tau == tau2, (blocks, tau, tau2)
    cb = c % 8
    q_s = (s - cb) // 8
    assert (s - cb) % 8 == 0
    delta_m6 = s - ell
    assert s == chat(c) + 8 * tau
    assert s == ell + delta_m6
    assert q_s == tau + (1 if c == 0 else 0)
    # delta_m6 = (cbar - ell mod 8) + 8*[ell = cbar mod 8 and eps = 0]
    delta_pred = ((cb - ell) % 8) + (8 if (ell % 8 == cb and eps == 0) else 0)
    assert delta_m6 == delta_pred, (blocks, delta_m6, delta_pred)
    return dict(N=N, tau=tau, q_s=q_s, delta_m6=delta_m6, ell=ell, c=c,
                eps=eps, s_min=s, s_min2=ell + delta_m6)


def parse_classes_csv(path):
    """Parse the accepted classes.csv (Python-literal columns, commas inside brackets)."""
    rows = []
    with open(path) as f:
        header = f.readline().strip().split(',')
        for line in f:
            line = line.rstrip('\n')
            if not line:
                continue
            fields = []
            depth = 0
            cur = []
            for ch in line:
                if ch in '([':
                    depth += 1
                    cur.append(ch)
                elif ch in ')]':
                    depth -= 1
                    cur.append(ch)
                elif ch == ',' and depth == 0:
                    fields.append(''.join(cur))
                    cur = []
                else:
                    cur.append(ch)
            fields.append(''.join(cur))
            assert len(fields) == len(header), (len(fields), len(header), line)
            d = dict(zip(header, fields))
            d['N'] = int(d['N'])
            d['blocks'] = eval(d['blocks'], {'__builtins__': {}}, {})
            d['c'] = int(d['c'])
            d['ell'] = int(d['ell'])
            d['s_min'] = int(d['s_min'])
            d['s_indef'] = int(d['s_indef'])
            d['gap'] = int(d['gap'])
            rows.append(d)
    return rows
