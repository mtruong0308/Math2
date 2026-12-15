"""Verification layer of the reference model.  Three checks, all exact in Q(i):
 (I)  additivity of weights over a complete family (needs completeness only);
 (II) the compression sum_a M_a used by the answer law (needs eta-orthogonality);
 (III) the signed identity  W_acc - W_post = - sum_{a notin Acc} w_a(L_post psi0),
      valid whenever the accepting measurement is the last instruction and its family is
      projective (hence eta-orthogonal); checked on every catalogue entry.
Run: python3 verify.py"""

from fractions import Fraction as Fr
from krein import *
from entries import ENTRIES, ETA2, ETA4, ETA4b, SECTOR

def randvec(seed, n=2):
    import random
    rnd = random.Random(seed)
    return tuple(GQ(Fr(rnd.randint(-4,4), rnd.randint(1,3)), Fr(rnd.randint(-4,4), rnd.randint(1,3)))
                 for _ in range(n))

print("(I) additivity over a complete family:  sum_a <M_a v|eta|M_a v> = <v|eta|v>")
from entries import P4, P4b, M1fam
for nm, f, n in [("SECTOR dim2", SECTOR, 2), ("P4 dim4", P4, 4), ("P4b dim4", P4b, 4),
                 ("rank-2/2-outcome dim4", M1fam, 4)]:
    eta = ETA2 if n == 2 else ETA4b
    comp = meq(msum([mmul(mmul(adj(M), eta), M) for M in f]), eta)
    ok = all(sum((ennorm(mapply(M, v), eta) for M in f), GQ(0)) == ennorm(v, eta)
             for v in (randvec(s, n) for s in range(30)))
    print(f"    {nm:24s} complete={comp}   identity on 30 exact vectors: {ok}")

print()
print("(II) the compression  sum_a M_a :")
M1 = mat([[1, 1], [0, 0]]); M2 = mat([[1, Fr(1, 2)], [1, Fr(3, 2)]]); famNO = [M1, M2]
comp = meq(msum([mmul(mmul(adj(M), ETA2), M) for M in famNO]), ETA2)
cross = mmul(mmul(adj(M1), ETA2), M2)
v = (GQ(1), GQ(Fr(1, 2)))
lhs = ennorm(mapply(msum(famNO), v), ETA2)
rhs = sum((ennorm(mapply(M, v), ETA2) for M in famNO), GQ(0))
print("    a complete family that is NOT eta-orthogonal:  M1 = [[1,1],[0,0]], M2 = [[1,1/2],[1,3/2]]")
print(f"    complete = {comp}    cross term M1^*eta M2 = {cross}")
print(f"    <(M1+M2)v|eta|(M1+M2)v> = {lhs}   sum_a <M_a v|eta|M_a v> = {rhs}   equal = {lhs == rhs}")
print("    => the replacement of an unrecorded measurement by sum_a M_a needs eta-orthogonality,")
print("       which projectivity supplies; completeness alone does not.")

print()
print("(III) signed identity  W_acc - W_post = - sum_{a not in Acc} w_a(L_post psi0)")
for e in ENTRIES:
    M = e["machine"]
    last = M.programme[-1]
    assert last[0] == "measure" and last[2] == "acc", e["name"]
    fam = last[1]
    v = mapply(M.L_post(), M.psi0)
    tail = sum((ennorm(mapply(fam[a], v), ETA2 if M.N == 2 else (ETA4b if M.N == 4 and e["name"].startswith(("E7","E9")) else ETA4)) for a in range(len(fam)) if a not in M.acc_set), GQ(0))
    Wa, Wp = M.weights()
    lhs = Wa - Wp
    print(f"    {e['name'][:44]:46s} W_acc-W_post = {str(lhs):>14}   -sum_(a notin Acc) w_a = {str(-tail):>14}"
          f"   equal = {lhs == -tail}")
