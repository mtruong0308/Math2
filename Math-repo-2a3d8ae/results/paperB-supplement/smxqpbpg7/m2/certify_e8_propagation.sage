# E_8 stabilization propagation certificate.
# If L is a non-surjective full-root-rank lattice with R(L) containing no E8 factor,
# then M_a = L + E8^a (orthogonal sum) satisfies
#   R(M_a) = R(L) + E8^a,  O(M_a) = O(L) x O(E8^a),
#   O(E8^a) = W(E8)^a : S_a,  A_{M_a} = A_L,
# and pi(O(M_a)) = pi(O(L)) = 1.  In particular M_a is non-surjective.
# Run: sage certify_e8_propagation.sage
from sage.all import *
from collections import Counter
exec(open('lattice_lib.sage').read())

def spinor_short(n):
    v = [QQ(0)] * n
    for i in range(1, n-2, 2):
        v[i-1] = QQ(1)/2
    v[n-1] = QQ(1)/2
    return v

E8 = cartan_type('E8')

def direct_sum_gram(G, a):
    if a == 0:
        return G
    return block_diag([G] + [E8] * a)

def check_propagation(name, G, target, a_values=(0, 1, 2)):
    print('=== %s : base rank %d, det %d ===' % (name, G.nrows(), G.det()))
    # structural data of base lattice
    info = analyze_full_rank(G)
    assert info['qdist'] == (TARGET_D1 if target == 1 else TARGET_D2)
    assert info['stab_order'] == 1 or not info['action_nonTrivial']
    print('  base: roots=%d types=%s |Out(R)|=%d |Stab|=%d action_nonTrivial=%s |W(R)|=%s' %
          (info['nroots'], [t[0] for t in info['types']], info['out_order'],
           info['stab_order'], info['action_nonTrivial'], info['W']))
    # For the rank-15 seed, check the non-surjective class (trivial stabilizer).
    for a in a_values:
        M = direct_sum_gram(G, a)
        n = M.nrows()
        assert M.is_symmetric() and all(M[i, i] % 2 == 0 for i in range(n))
        assert M.is_positive_definite() and M.det() == 8
        # discriminant form is unchanged by adding unimodular E8 blocks
        D = IntegralLattice(M).discriminant_group()
        assert D.cardinality() == 8 and D.invariants() == (2, 2, 2)
        dist = Counter(x.q() for x in D)
        if target == 1:
            assert dist == Counter({QQ(0): 3, QQ(1)/2: 3, QQ(1): 1, QQ(3)/2: 1})
        else:
            assert dist == Counter({QQ(0): 3, QQ(1)/2: 1, QQ(1): 1, QQ(3)/2: 3})
        # root system types: base types plus a copies of E8
        typesM = [t[0] for t in info['types']] + ['E8'] * a
        assert roots_in_R(typesM) == info['nroots'] + 240*a
        # |O(M_a)| = |O(L)| * |W(E8)|^a * a!  (because R(L) has no E8 component)
        W_E8 = W_order(['E8'])
        aut_formula = info['aut'] * (W_E8**a) * factorial(a)
        # For a=0,1 verify the full structural analysis directly; for a=2
        # verify the root system by direct short-vector enumeration as well.
        direct = None
        if n <= 25:
            infM = analyze_full_rank(M)
            direct = infM['aut']
            assert infM['nroots'] == info['nroots'] + 240*a
            assert infM['out_order'] == info['out_order'] * (factorial(a) if a >= 2 else 1)
            # all stabilizer elements act trivially on A_M (because base pi is trivial)
            assert not infM['action_nonTrivial']
            assert infM['aut'] == aut_formula, (name, a, infM['aut'], aut_formula)
        else:
            # rank 33: short-vector enumeration is still exact and quick here
            nr = len(QuadraticForm(ZZ, M).short_vector_list_up_to_length(2)[1])
            assert nr == info['nroots'] + 240*a
        print('  a=%d: rank=%d det=%d A_M unchanged, roots=%d, |O(M)| formula %s%s' %
              (a, n, M.det(), info['nroots'] + 240*a, aut_formula,
               (' (direct check %s)' % direct) if direct is not None else ' (root count direct)'))
    print()

# Rank-15 non-surjective seed L_0: R = D8 + A1 + D6, H = <(s_short(D8),0,s_short(D6))>, A_L = Delta_3^2
C15 = block_diag([cartan_type('D8'), cartan_type('A1'), cartan_type('D6')])
h15 = vector(QQ, spinor_short(8) + [QQ(1)/2] + spinor_short(6))
# check isotropy and quotient Delta_3^2
A15 = discr_elements(C15)
H15 = subgroup([vec_mod1(h15)], C15)
Hp15, reps15 = quotient_reps(A15, C15, H15)
assert q_distribution(C15, reps15) == TARGET_D2
G15 = make_L_gram(C15, [h15])
assert G15.det() == 8
check_propagation('L0 = D8+A1+D6 glue (rank 15, Delta_3^2)', G15, target=2, a_values=(0, 1, 2))

# Rank-17 non-surjective examples from Families I and II, A_L = Delta_3^1
C17I = block_diag([cartan_type('D10'), cartan_type('A1'), cartan_type('D6')])
h17I = vector(QQ, spinor_short(10) + [QQ(0)] + spinor_short(6))
G17I = make_L_gram(C17I, [h17I])
check_propagation('L17,I = D10+A1+D6 glue (rank 17, Delta_3^1)', G17I, target=1, a_values=(0, 1, 2))

C17II = block_diag([cartan_type('E7'), cartan_type('A1'), cartan_type('A1'), cartan_type('D8')])
gE7 = list(discr_elements(cartan_type('E7'))[1])
h17II = vector(QQ, gE7 + [QQ(1)/2, QQ(0)] + spinor_short(8))
G17II = make_L_gram(C17II, [h17II])
check_propagation('L17,II = E7+A1+A1+D8 glue (rank 17, Delta_3^1)', G17II, target=1, a_values=(0, 1, 2))

print('ALL E8-PROPAGATION CHECKS PASSED')
print('Consequence: from L0 one gets non-surjective positive Delta_3^2 in every rank 15+8a;')
print('from L17,I or L17,II non-surjective positive Delta_3^1 in every rank 17+8a.')
print('Negating gives non-surjective negative definite classes in ranks 15+8a (Delta_3^1)')
print('and 17+8a (Delta_3^2).')
