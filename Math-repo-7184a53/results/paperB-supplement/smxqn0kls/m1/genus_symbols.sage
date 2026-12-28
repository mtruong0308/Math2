from sage.all import *
src=open('certify_all.sage').read().split('# ---------- helpers ----------')[0]
exec(src)
for name in ['A1^2','D6','D10','E8+A1^2','D14','E8+D6','E7+E7','L12']:
    Q=QuadraticForm(ZZ,mats[name])
    print(name, Q.CS_genus_symbol_list())
