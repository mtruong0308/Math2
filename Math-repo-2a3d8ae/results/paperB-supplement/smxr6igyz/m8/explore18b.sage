from sage.all import *
import time, json, sys, os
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

NSAMP = int(sys.argv[1]) if len(sys.argv)>1 else 30
MAXSEC = float(sys.argv[2]) if len(sys.argv)>2 else 300
THLEN = int(sys.argv[3]) if len(sys.argv)>3 else 7
LOAD = sys.argv[4] if len(sys.argv)>4 else None

def invs(Q):
    sv = Q.short_vector_list_up_to_length(2)
    roots = len(sv[1])
    s = Q.theta_series(THLEN)
    return (roots, tuple(int(c) for c in s.list()))

def save(classes, path):
    data = [{'gram': [[int(x) for x in row] for row in C['Q'].matrix().rows()],
             'inv': [C['inv'][0], [int(x) for x in C['inv'][1]]],
             'aut': int(C['aut'])} for C in classes]
    with open(path,'w') as f: json.dump(data,f)

def main():
    mass = QQ(692319119)/QQ(15105094674429247488000)
    print('mass', mass, flush=True)
    classes = []
    queue = deque()
    mass_count = QQ(0)
    t0=time.time()
    if LOAD and os.path.exists(LOAD):
        data = json.load(open(LOAD))
        for d in data:
            G = matrix(ZZ, d['gram'])
            Q = QuadraticForm(ZZ,G)
            classes.append({'Q':Q, 'inv':(d['inv'][0], tuple(d['inv'][1])), 'aut':ZZ(d['aut'])})
            mass_count += QQ(1)/QQ(d['aut'])
        queue = deque(range(len(classes)))
        print('loaded', len(classes), 'mass_frac', float(mass_count/mass), flush=True)

    def add_new(Q, source):
        nonlocal mass_count
        Q = Q.lll()
        iv = invs(Q)
        for Cc in classes:
            if Cc['inv'] == iv:
                if Q.is_globally_equivalent_to(Cc['Q']):
                    return False
        a = Q.number_of_automorphisms()
        mass_count += QQ(1)/QQ(a)
        classes.append({'Q':Q, 'inv':iv, 'aut':a})
        queue.append(len(classes)-1)
        print(f'NEW #{len(classes)} src={source} roots={iv[0]} theta={iv[1]} aut={a} mass_frac={float(mass_count/mass):.8f} t={time.time()-t0:.1f}', flush=True)
        save(classes,'explore18_state.json')
        return True

    if not classes:
        seeds = [cartan_D(18), block_diagonal_matrix([E8,cartan_D(10)]), block_diagonal_matrix([E8,E8,A1,A1])]
        for G in seeds:
            add_new(QuadraticForm(ZZ,G), 'seed')
    set_random_seed(20261217)
    processed = 0
    while queue and mass_count < mass and time.time()-t0 < MAXSEC:
        idx = queue.popleft()
        Q = classes[idx]['Q']
        for k in range(NSAMP):
            v = Q.find_primitive_p_divisible_vector__random(3)
            Q2 = Q.find_p_neighbor_from_vec(3, v).lll()
            iv2 = invs(Q2)
            dup = False
            for Cc in classes:
                if Cc['inv'] == iv2:
                    if Q2.is_globally_equivalent_to(Cc['Q']):
                        dup = True; break
            if not dup:
                add_new(Q2, f'{idx}')
                if mass_count == mass: break
        processed += 1
        if processed % 5 == 0:
            print(f'... proc={processed} cls={len(classes)} q={len(queue)} frac={float(mass_count/mass):.8f} t={time.time()-t0:.1f}', flush=True)
        save(classes,'explore18_state.json')
    print('STOP classes', len(classes), 'mass_eq', mass_count==mass, 'processed', processed, 'elapsed', time.time()-t0, flush=True)
    save(classes,'explore18_state.json')

main()
