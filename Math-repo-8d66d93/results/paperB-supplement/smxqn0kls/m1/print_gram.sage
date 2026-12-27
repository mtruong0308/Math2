from sage.all import *
# load definitions without running checks: exec part before helpers
src=open('certify_all.sage').read().split('# ---------- helpers ----------')[0]
exec(src)
for name in ['A1^2','D6','D10','E8+A1^2','D14','E8+D6','E7+E7','L12']:
    print('===',name)
    print(mats[name])
    print('involution:')
    print(mat_inv[name])
