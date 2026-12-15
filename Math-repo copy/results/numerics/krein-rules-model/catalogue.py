"""Certified catalogue of small Krein machines: every axiom checked, every rule answered
exactly in Q(i).  Run:  python3 catalogue.py"""

from fractions import Fraction as Fr
from krein import *

def P(sign):
    return mat([[1, 0], [0, 0]] if sign == '+' else [[0, 0], [0, 1]])

ETA2 = mat([[1, 0], [0, -1]])
SECTOR = [P('+'), P('-')]
BOOST   = mat([[Fr(5,3), Fr(4,3)], [Fr(4,3), Fr(5,3)]])      # eta-unitary, eigenvalues 3,1/3
BOOST2  = mat([[Fr(13,5), Fr(12,5)], [Fr(12,5), Fr(13,5)]])  # eta-unitary, eigenvalues 5,1/5
PHASE   = mat([[GQ(Fr(3,5),Fr(4,5)), 0], [0, GQ(Fr(3,5),-Fr(4,5))]])  # eta-unitary diagonal
NEG     = ETA2                                                # eta itself is eta-unitary

RULES = ("ratio_only", "threshold", "linear", "equality", "lam2", "one_sided", "zero")

def rules_of(Wa, Wp, lam=Fr(2)):
    return dict(
        ratio_only = (Wp != 0 and Wa / Wp >= Fr(2,3)),
        threshold  = (Wp > 0 and Wa / Wp >= Fr(2,3)),
        linear     = (3*Wa - 2*Wp >= 0),
        equality   = (Wa == Wp),
        lam2       = (Wa == lam*Wp),
        one_sided  = (Wa > Wp),
        zero       = (Wa == 0))

def entry(name, eta, programme, post_outcome, acc_set, claim):
    M = Machine(eta, programme, post_outcome, acc_set, name=name)
    rep = M.audit(); Wa, Wp = M.weights(); r = rules_of(Wa, Wp); num = M.numerators()
    print("="*78); print(name); print("  claim:", claim)
    print("  dim", rep["dimension"], "instructions", rep["n_instructions"], "signature", rep["signature"],
          "|<psi0,psi0>_eta|", rep["state_eta_norm"])
    print("  eta Herm/involution/indefinite:", rep["eta_hermitian"], rep["eta_square_one"], rep["eta_indefinite"],
          "| gates eta-unitary:", rep["gates_eta_unitary"], "denoms", rep["gate_denominators"])
    print("  families complete/projective/eta-selfadj/sum=1:", rep["families_complete"],
          rep["families_projective"], rep["families_eta_selfadjoint"], rep["families_sum_identity"])
    print(f"  W_post = {Wp}    W_acc = {Wa}" + (f"    ratio = {Wa/Wp}" if Wp else ""))
    print("  " + "  ".join(f"{k}={r[k]}" for k in RULES))
    print(f"  numerators: m={num['m']} D={num['D']} F_acc={num['F_acc']} F_post={num['F_post']} integral={num['integral']}")
    return dict(name=name, Wa=Wa, Wp=Wp, rules=r, audit=rep, num=num)

ENTRIES = []
ENTRIES.append(entry("E1  threshold YES / equality NO",
    ETA2, [("measure", SECTOR, "post"), ("gate", BOOST), ("measure", SECTOR, "acc")], 0, [0],
    "W_post=1>0, W_acc=25/9: ratio 25/9 >= 2/3, but W_acc != W_post"))

ENTRIES.append(entry("E2  equality YES / threshold NO  (negative weight; paper Prop 6.2)",
    ETA2, [("gate", BOOST), ("measure", SECTOR, "post"), ("measure", SECTOR, "acc")], 1, [1],
    "W_post=W_acc=-16/9: equality holds; W_post<0 kills the threshold rule"))

ENTRIES.append(entry("E3  ratio-only YES / linear NO  (the paper's sign-flip trap, rational data)",
    ETA2, [("gate", BOOST), ("measure", SECTOR, "post"), ("measure", SECTOR, "acc")], 1, [1],
    "W_acc/W_post = 1 >= 2/3 while 3W_acc-2W_post = -16/9 < 0"))

ENTRIES.append(entry("E4  zero-test YES / equality NO / threshold YES",
    ETA2, [("measure", SECTOR, "post"), ("gate", NEG), ("measure", SECTOR, "acc")], 0, [0],
    "W_post = 1, W_acc = 0: the zero test fires, equality fails, ratio 0 < 2/3 so threshold fails"))
