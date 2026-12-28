from sage.all import *
import time, json, sys
from collections import deque

def cartan_D(n):
    M = matrix(ZZ, n, n, 0)
    for i in range(n): M[i,i] = 2
    for i in range(n-3): M[i,i+1] = M[i+1,i] = -1
    M[n-3,n-2] = M[n-2,n-3] = -1
    M[n-3,n-1] = M[n-1,n-3] = -1
    return M

C = [[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]
E8 = matrix(ZZ,C); A1 = matrix(ZZ,[[2]])

def invs(Q):
    # theta coefficients q(1),q(2),q(3),q(4) and root count
    sv = Q.short_vector_list_up_to_length(2)
    roots = len(sv[1])
    s = Q.theta_series(5)
    # theta_series returns power series in q? inspect later
    return (roots, tuple(int(c) for c in s.list()))

def main():
    seeds = [cartan_D(18), block_diagonal_matrix([E8,cartan_D(10)]), block_diagonal_matrix([E8,E8,A1,A1])]
    Qs = [QuadraticForm(ZZ,G) for G in seeds]
    mass = Qs[0].conway_mass()
    print('mass', mass, flush=True)
    set_random_seed(20261217)
    classes = []   # list of dict Q, inv, aut
    mass_count = QQ(0)
    queue = deque()
    # Add seeds as classes first (with aut)
    def add_class(Q, source='seed'):
        nonlocal mass_count
        Q = Q.lll()
        iv = invs(Q)
        for C in classes:
            if C['inv'] == iv:
                if Q.is_globally_equivalent_to(C['Q']):
                    return False
        a = Q.number_of_automorphisms()
        mass_count += QQ(1)/QQ(a)
        classes.append({'Q':Q, 'inv':iv, 'aut':a})
        queue.append(len(classes)-1)
        print(f'NEW #{len(classes)} source={source} roots={iv[0]} theta={iv[1]} aut={a} mass_frac={float(mass_count/mass):.6f} time={time.time()-t0:.1f}', flush=True)
        return True
    t0=time.time()
    for Q in Qs:
        add_class(Q,'seed')
    n_samples = int(sys.argv[1]) if len(sys.argv)>1 else 30
    max_seconds = float(sys.argv[2]) if len(sys.argv)>2 else 120
    processed = 0
    while queue and mass_count < mass and time.time()-t0 < max_seconds:
        idx = queue.popleft()
        Q = classes[idx]['Q']
        for k in range(n_samples):
            v = Q.find_primitive_p_divisible_vector__random(3)
            Q2 = Q.find_p_neighbor_from_vec(3, v)
            Q2 = Q2.lll()
            # quick invariants
            iv2 = invs(Q2)
            dup = False
            for C in classes:
                if C['inv'] == iv2:
                    if Q2.is_globally_equivalent_to(C['Q']):
                        dup = True; break
            if not dup:
                a = Q2.number_of_automorphisms()
                mass_count += QQ(1)/QQ(a)
                classes.append({'Q':Q2, 'inv':iv2, 'aut':a})
                queue.append(len(classes)-1)
                print(f'NEW #{len(classes)} from {idx} roots={iv2[0]} theta={iv2[1]} aut={a} mass_frac={float(mass_count/mass):.6f} time={time.time()-t0:.1f}', flush=True)
                if mass_count == mass: break
        processed += 1
        if processed % 5 == 0:
            print(f'... processed {processed}, classes {len(classes)}, queued {len(queue)}, mass_frac={float(mass_count/mass):.6f}, elapsed {time.time()-t0:.1f}', flush=True)
    print('DONE classes', len(classes), 'mass_eq', mass_count==mass, 'elapsed', time.time()-t0, flush=True)
    # save grams
    with open('explore18_grams.json','w') as f:
        json.dump([C['Q'].matrix().list() for C in classes], f)
    print('saved', flush=True)

main()
