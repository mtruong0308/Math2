"""The certified catalogue: machines + the rule pattern each one certifies.
Exact arithmetic in Q(i) throughout; every axiom of the paper's Definition 2.4 is checked by
krein.Machine.audit()."""

from fractions import Fraction as Fr
from krein import *

def P2(sign):
    return mat([[1,0],[0,0]] if sign=='+' else [[0,0],[0,1]])
ETA2 = mat([[1,0],[0,-1]])
SECTOR = [P2('+'), P2('-')]
BOOST  = mat([[Fr(5,3), Fr(4,3)], [Fr(4,3), Fr(5,3)]])       # eta-unitary, eigenvalues 3, 1/3
IMAG   = mat([[GQ(1,1), GQ(1)], [GQ(1), GQ(1,-1)]])          # eta-unitary, entries in Z[i]
PHASE  = mat([[GQ(Fr(3,5),Fr(4,5)), 0], [0, GQ(Fr(3,5),-Fr(4,5))]])   # eta-unitary diagonal
I2 = mident(2)

def kron(A,B):
    ra, ca = len(A), len(A[0]); rb, cb = len(B), len(B[0])
    return tuple(tuple(A[i//rb][j//cb]*B[i%rb][j%cb] for j in range(ca*cb)) for i in range(ra*rb))

ETA4 = kron(ETA2, ETA2)                                      # diag(1,-1,-1,1), signature (2,2)
P4 = [kron(SECTOR[i], SECTOR[j]) for i in range(2) for j in range(2)]   # 4-outcome projective family
BOOST4 = kron(I2, BOOST)                                     # mixes the sectors of one factor

ETA4b = mat([[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]])         # signature (2,2), sectors explicit
P4b = [mat([[1 if (i==j==k) else 0 for j in range(4)] for i in range(4)]) for k in range(4)]
U4 = mat([[Fr(12,13),Fr(-5,13),0,0],[Fr(5,13),Fr(12,13),0,0],[0,0,1,0],[0,0,0,1]])  # block diagonal

UDIAG = mat([[1,0,0,0],[0,GQ(Fr(3,5),Fr(4,5)),0,0],[0,0,1,0],[0,0,0,1]])   # block diagonal
M1fam = [mat([[1,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]]),                  # rank-2 outcome
         mat([[0,0,0,0],[0,0,0,0],[0,0,1,0],[0,0,0,1]])]
q = (GQ(Fr(12,13)), GQ(Fr(5,13)))
Q1 = mat([[q[0]*q[0], q[0]*q[1], 0, 0],[q[1]*q[0], q[1]*q[1], 0, 0],[0,0,0,0],[0,0,0,0]])
Q2 = msub(mat([[1,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]]), Q1)
R3 = P4b[2]; R4 = P4b[3]
F1 = [Q1, Q2, R3, R4]                       # rotated pair inside V_+, then the two V_- projections

RULENAMES = ("ratio_only","threshold","linear","equality","lambda=2","one_sided","zero")

def rules_of(Wa, Wp, lam=Fr(2)):
    return dict(
        ratio_only = (Wp != 0 and Wa/Wp >= Fr(2,3)),
        threshold  = (Wp > 0 and Wa/Wp >= Fr(2,3)),
        linear     = (3*Wa - 2*Wp >= 0),
        equality   = (Wa == Wp),
        **{"lambda=2": (Wa == lam*Wp)},
        one_sided  = (Wa > Wp),
        zero       = (Wa == 0))

def mk(name, eta, programme, a0, acc, claim):
    return dict(name=name, machine=Machine(eta, programme, a0, acc, name=name), claim=claim)

ENTRIES = [
 mk("E1  dim 2: threshold YES, equality NO", ETA2,
    [("measure",SECTOR,"post"), ("gate",BOOST), ("measure",SECTOR,"acc")], 0, [0],
    "W_post = 1 > 0 and W_acc = 25/9, ratio 25/9 >= 2/3, but W_acc != W_post"),
 mk("E2  dim 2: equality YES, threshold NO (negative weights)", ETA2,
    [("gate",BOOST), ("measure",SECTOR,"post"), ("measure",SECTOR,"acc")], 1, [1],
    "W_post = W_acc = -16/9: equality holds while W_post < 0 makes the threshold rule reject"),
 mk("E3  dim 2: ratio-only YES, linear test NO (sign-flip trap, rational data)", ETA2,
    [("gate",BOOST), ("measure",SECTOR,"post"), ("measure",SECTOR,"acc")], 1, [1],
    "W_acc/W_post = 1 >= 2/3 while 3 W_acc - 2 W_post = -16/9 < 0"),
 mk("E4  dim 2: lambda=2 equality YES, equality NO, threshold YES", ETA2,
    [("measure",SECTOR,"post"), ("gate",IMAG), ("measure",SECTOR,"acc")], 0, [0],
    "W_post = 1, W_acc = 2: the lambda=2 rule fires, equality does not"),
 mk("E5  dim 2: zero test YES, equality NO, threshold NO", ETA2,
    [("measure",SECTOR,"post"), ("measure",SECTOR,"acc")], 0, [1],
    "W_post = 1, W_acc = 0: zero test fires, equality fails, ratio 0 < 2/3"),
 mk("E6  dim 2: one-sided YES, equality NO, threshold NO", ETA2,
    [("gate",BOOST), ("measure",SECTOR,"post"), ("measure",SECTOR,"acc")], 1, [0],
    "W_post = -16/9 < W_acc = 0 so the one-sided rule fires while the threshold rule rejects"),
 mk("E7  dim 4: nontrivial equality, positive weights, strongly graded", ETA4b,
    [("measure",M1fam,"post"), ("gate",UDIAG), ("measure",P4b,"acc")], 0, [0],
    "W_post = W_acc = 1 with L_acc != L_post: the equality is not an operator identity"),
 mk("E9  dim 4: threshold YES, equality NO, strongly graded (metric inert)", ETA4b,
    [("measure",P4b,"post"), ("gate",U4), ("measure",P4b,"acc")], 0, [0],
    "W_post = 1, W_acc = 144/169, ratio 144/169 >= 2/3: divergence with all weights >= 0"),
 mk("E8  dim 4: threshold YES, equality NO, weight amplified above 1", ETA4,
    [("measure",P4,"post"), ("gate",kron(BOOST,BOOST)), ("measure",P4,"acc")], 0, [0],
    "signature (2,2): W_post = 1, W_acc = (25/9)^2 = 625/81 > 1, ratio >= 2/3, W_acc != W_post"),
]

def report(entries=ENTRIES, verbose=True):
    out = []
    for e in entries:
        M = e["machine"]; rep = M.audit(); Wa, Wp = M.weights(); r = rules_of(Wa,Wp); num = M.numerators()
        nt = not meq(M.L_post(), M.L_acc())
        rec = dict(name=e["name"], claim=e["claim"], audit=rep, W_post=Wp, W_acc=Wa,
                   rules=r, num=num, nontrivial=nt)
        out.append(rec)
        if verbose:
            print("="*88); print(e["name"]); print("  claim:", e["claim"])
            print(f"  dim {rep['dimension']}  instructions {rep['n_instructions']}  signature {rep['signature']}"
                  f"  <psi0,psi0>_eta = {rep['state_eta_norm']}")
            print(f"  eta Hermitian={rep['eta_hermitian']} involution={rep['eta_square_one']}"
                  f" indefinite={rep['eta_indefinite']} | gates eta-unitary={rep['gates_eta_unitary']}"
                  f" denoms={rep['gate_denominators']}")
            print(f"  families: complete={rep['families_complete']} projective={rep['families_projective']}"
                  f" eta-selfadjoint={rep['families_eta_selfadjoint']}"
                  f" eta-orthogonal={rep['families_eta_orthogonal']}"
                  f" sum=1={rep['families_sum_identity']}"
                  f" strong grading (block diagonal)={rep['block_diagonal']}")
            print(f"  W_post = {Wp}   W_acc = {Wa}" + (f"   ratio = {Wa/Wp}" if Wp else ""))
            print("  " + "  ".join(f"{k}={r[k]}" for k in RULENAMES))
            print(f"  L_acc != L_post : {nt}")
            print(f"  GapP numerators: m={num['m']} D={num['D']} D^(2m)={num['D2m']}"
                  f" F_acc={num['F_acc']} F_post={num['F_post']} integral={num['integral']}")
    return out

if __name__ == "__main__":
    report()
