from sage.all import *
for typ in [['A',8],['E',6],['E',7],['A',2]]:
    W = WeylGroup(typ, prefix='s')
    print(typ, W.order(), W.cardinality())
    try:
        ct = W.character_table()
        print('char table dims', len(ct), 'degrees', sorted([int(ct[i,0]) for i in range(len(ct))]))
    except Exception as e:
        print('ct err', type(e), e)
    try:
        print('conj classes', len(W.conjugacy_classes()))
    except Exception as e:
        print('cc err', type(e), e)
