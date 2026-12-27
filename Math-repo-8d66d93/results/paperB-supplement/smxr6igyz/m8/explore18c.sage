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

NSAMP = int(sys.argv[1]) if len(sys.argv)>1 else 20
MAXSEC = float(sys.argv[2]) if len(sys.argv)>2 else 300
LOAD = sys.argv[3] if len(sys.argv)>3 else None
STATE = 'explore18c_state.json'

def inv3(Q):
    s = Q.theta_series(3)
    l = [int(c) for c in s.list()]
    return (l[1], l[2])

def save(classes, path):
    data = [{'gram': [[int(x) for x in row] for row in C['Q'].matrix().rows()],
             'inv': [int(C['inv'][0]), int(C['inv'][1])],
             'aut': int(C['aut'])} for C in classes]
    tmp = path+'.tmp'
    with open(tmp,'w') as f: json.dump(data,f)
    os.replace(tmp,path)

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
            classes.append({'Q':Q, 'inv':(d['inv'][0], d['inv'][1]), 'aut':ZZ(d['aut'])})
            mass_count += QQ(1)/QQ(d['aut'])
        queue = deque(range(len(classes)))
        print('loaded', len(classes), 'mass_frac', float(mass_count/mass), flush=True)

    def add_new(Q, source):
        nonlocal mass_count
        Q = Q.lll()
        iv = inv3(Q)
        for Cc in classes:
            if Cc['inv'] == iv:
                if Q.is_globally_equivalent_to(Cc['Q']):
                    return False
        a = Q.number_of_automorphisms()
        mass_count += QQ(1)/QQ(a)
        classes.append({'Q':Q, 'inv':iv, 'aut':a})
        queue.append(len(classes)-1)
        print(f'NEW #{len(classes)} src={source} inv={iv} aut={a} mass_frac={float(mass_count/mass):.9f} t={time.time()-t0:.1f}', flush=True)
        save(classes, STATE)
        return True

    if not classes:
        seeds = [cartan_D(18), block_diagonal_matrix([E8,cartan_D(10)]), block_diagonal_matrix([E8,E8,A1,A1])]
        for G in seeds:
            add_new(QuadraticForm(ZZ,G), 'seed')
    set_random_seed(20261217 if not LOAD else 20261218)
    processed = 0
    while queue and mass_count < mass and time.time()-t0 < MAXSEC:
        idx = queue.popleft()
        Q = classes[idx]['Q']
        for k in range(NSAMP):
            v = Q.find_primitive_p_divisible_vector__random(3)
            Q2 = Q.find_p_neighbor_from_vec(3, v).lll()
            iv2 = inv3(Q2)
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
            print(f'... proc={processed} cls={len(classes)} q={len(queue)} frac={float(mass_count/mass):.9f} t={time.time()-t0:.1f}', flush=True)
        save(classes, STATE)
    print('STOP classes', len(classes), 'mass_eq', mass_count==mass, 'processed', processed, 'elapsed', time.time()-t0, flush=True)
    save(classes, STATE)

main()
