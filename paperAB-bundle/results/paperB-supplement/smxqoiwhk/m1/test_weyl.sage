from sage.all import *
for t in [['A',1],['D',6],['D',8]]:
    W=WeylGroup(t)
    print(t,W.order())
print('prod',WeylGroup(['A',1]).order()*WeylGroup(['D',6]).order()*WeylGroup(['D',8]).order())
