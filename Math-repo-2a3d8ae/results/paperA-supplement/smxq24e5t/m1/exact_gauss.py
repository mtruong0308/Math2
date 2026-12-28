"""Exact cyclotomic verification of c(A,q) for every class in the 523 census.

Reconstructs each finite metric group from census.pkl and computes
tau(q)=|A|^{-1/2} sum_a exp(2 pi i q(a)) exactly in Q(zeta_N) using cyc.py
(copy from accepted report smxpx42rt/m3), and asserts it equals zeta_8^c.
"""
import sys, os, pickle, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qflib import MG
from cyc import gauss_sum_c

def main():
    rows = pickle.load(open('census.pkl','rb'))
    t0=time.time()
    out=[]
    for idx,r in enumerate(rows):
        if r['N']==1:
            c_exact=0
        else:
            cdict={(i,j):v for (i,j),v in r['c_ab']}
            g=MG(tuple(r['mods']), tuple(r['a']), cdict)
            c_exact, sig, Ncyc = gauss_sum_c(g.mods, g.q)
        assert c_exact == r['c'], (idx, r['N'], r['blocks'], c_exact, r['c'])
        out.append({'idx':idx,'N':r['N'],'c':r['c'],'c_exact':c_exact})
        if (idx+1)%50==0:
            print('checked',idx+1,'time %.1f'%(time.time()-t0), flush=True)
    print('ALL',len(rows),'exact Gauss sums match block c; time %.1fs'%(time.time()-t0))
    json.dump(out, open('exact_gauss.json','w'))
if __name__=='__main__':
    main()
