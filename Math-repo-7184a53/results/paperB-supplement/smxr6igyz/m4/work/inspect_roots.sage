from sage.all import *
R = RootSystem(['E',6]).root_lattice()
rs = list(R.roots())
print(type(rs[0]), rs[0])
print([m for m in dir(rs[0]) if not m.startswith('_')])
try: print('to_vector', rs[0].to_vector())
except Exception as e: print(e)
try: print('dict', rs[0].__dict__)
except Exception as e: print(e)
# use root_system ambient mapping
print('root_lattice basis', R.basis())
for r in rs[:3]: print(r, r.parent(), r.to_vector() if hasattr(r,'to_vector') else None)
