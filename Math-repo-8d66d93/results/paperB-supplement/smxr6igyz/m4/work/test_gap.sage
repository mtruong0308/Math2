from sage.all import *
libgap.eval('Print("hello gap\\n");')
for name in ['W(E6)','W(E7)','W(A8)','W(A2)']:
    try:
        res = libgap.eval(f'ct := CharacterTable("{name}");;')
        print(name, libgap.eval(f'Size(ct)'), libgap.eval(f'NrConjugacyClasses(ct)'))
    except Exception as e:
        print(name, 'gap err', type(e), e)
# try WeylGroup character table via sage
W = WeylGroup(['E',6], prefix='s')
print('W', W)
try:
    ct = W.character_table()
    print('ct type', type(ct), ct)
except Exception as e:
    print('err', type(e), e)
