"""Independent check of the four Jacobowitz block families of d1/d6 in the trace reading."""
from fractions import Fraction
from collections import Counter
import cmath, math
from trace_form import trace_gram, disc_form_even_Z2, brown_of_dict, s_of_herm
from fqm import C, E, F
from z2i import gzero

def H_diag(entries):
    n=len(entries)
    return [[(Fraction(entries[i]),Fraction(0)) if i==j else (Fraction(0),Fraction(0)) for j in range(n)] for i in range(n)]

def H_scalar_times(c, H):
    return [[(c*x[0], c*x[1]) for x in row] for row in H]

pi=(1,1); pibar=(1,-1); zero=(0,0)
H_hyp=[[ (Fraction(0),Fraction(0)), (Fraction(1),Fraction(0))],[(Fraction(1),Fraction(0)),(Fraction(0),Fraction(0))]]
H_odd0=[[ (Fraction(0),Fraction(0)), (Fraction(1),Fraction(1))],[(Fraction(1),Fraction(-1)),(Fraction(0),Fraction(0))]]
H_odd1=[[ (Fraction(2),Fraction(0)), (Fraction(1),Fraction(1))],[(Fraction(1),Fraction(-1)),(Fraction(2),Fraction(0))]]

def dist(Q):
    return tuple(sorted(Counter(Q.q(t) for t in Q.elements()).items(), key=lambda kv: str(kv[0])))

for n in (1,2):
    blocks=[
      ("<2^{n-1}u>, u=1", H_diag([2**(n-1)]), C(n,1).direct_sum(C(n,1))),
      ("<2^{n-1}u>, u=3", H_diag([3*2**(n-1)]), C(n,3).direct_sum(C(n,3))),
      ("2^{n-1}H_hyp", H_scalar_times(2**(n-1), H_hyp), E(n).direct_sum(E(n))),
      ("2^{n-1}H_odd^(0)", H_scalar_times(2**(n-1), H_odd0), E(n).direct_sum(E(n+1))),
      ("2^{n-1}H_odd^(1)", H_scalar_times(2**(n-1), H_odd1), F(n).direct_sum(F(n+1))),
    ]
    for name,H,Qexp in blocks:
        T=trace_gram(H); q,k=disc_form_even_Z2(T)
        c,tau,order=brown_of_dict(q)
        # distribution compare
        dexp=dist(Qexp)
        # q dict distribution
        dgot=tuple(sorted(Counter(q.values()).items(), key=lambda kv: str(kv[0])))
        s=s_of_herm(H)[0]
        match = (dgot==dexp)
        print(f"n={n} {name}: |A_T|={order} (exp {Qexp.order()}), c={c}, 2s={(2*s)%8}, s={s}, dist match={match}")
        if not match:
            print("   got:", [(str(a),b) for a,b in dgot])
            print("   exp:", [(str(a),b) for a,b in dexp])
