import sys
sys.path.insert(0,'.')
from lattice import lattice_mg, signature, det
from metric import MG

def enumerate_pd4(diag_vals, off_vals, targets, limit=None):
    """Enumerate symmetric 4x4 matrices with diagonal in diag_vals (even),
    off-diagonal in off_vals, positive definite, det in targets.
    Returns list of (G,det,sig,mg)."""
    res=[]
    dvals=list(diag_vals); ovals=list(off_vals)
    for d1 in dvals:
        for d2 in dvals:
            for b12 in ovals:
                D2=d1*d2-b12*b12
                if D2<=0: continue
                for d3 in dvals:
                    for b13 in ovals:
                        # D3 = d1 d2 d3 + 2 b12 b13 b23 - d1 b23^2 - d2 b13^2 - d3 b12^2
                        for b23 in ovals:
                            D3 = d1*d2*d3 + 2*b12*b13*b23 - d1*b23*b23 - d2*b13*b13 - d3*b12*b12
                            if D3<=0: continue
                            for d4 in dvals:
                                for b14 in ovals:
                                    for b24 in ovals:
                                        for b34 in ovals:
                                            G=[[d1,b12,b13,b14],[b12,d2,b23,b24],[b13,b23,d3,b34],[b14,b24,b34,d4]]
                                            # det
                                            dd=det(G)
                                            if dd in targets:
                                                sig,(p,q)=signature(G)
                                                if p==4 or q==4:
                                                    mg=lattice_mg(G)
                                                    res.append((G,dd,sig,mg))
    return res

if __name__=="__main__":
    targets={17,29,41,53,61,13,5,125,25,49,81}
    res=enumerate_pd4([2,4,6,8],[-4,-3,-2,-1,0,1,2,3,4],targets)
    seen=set()
    for G,dd,sig,mg in res:
        key=(dd,mg.mods,tuple(sorted(mg.value_dist().items())))
        if key in seen: continue
        seen.add(key)
        print("det=%d sig=%d mods=%s c=%d G=%s"%(dd,sig,mg.mods,mg.gauss_c()[0],G))
