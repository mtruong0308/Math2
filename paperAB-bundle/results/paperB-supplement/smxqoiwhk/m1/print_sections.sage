from sage.all import *
exec(open('lib_lattice.sage').read())
M7=embed_block(7,1,diag_inv_D(6)); print('M7:'); print(M7)
M9a=block_swap(9,0,1,1); print('M9a:'); print(M9a)
M9b=embed_block(9,1,diag_inv_D(8)); print('M9b:'); print(M9b)
# rank15 A1+D6+E8
M15=embed_block(15,1,diag_inv_D(6)); print('M15 A1+D6+E8:'); print(M15)
# A1+D14
M15b=embed_block(15,1,diag_inv_D(14)); print('M15 A1+D14:'); print(M15b)
# A1+E7+E7
M15c=block_swap(15,1,8,7); print('M15 A1+E7+E7:'); print(M15c)
# D8+E7
M15d=embed_block(15,0,diag_inv_D(8)); print('M15 D8+E7:'); print(M15d)
