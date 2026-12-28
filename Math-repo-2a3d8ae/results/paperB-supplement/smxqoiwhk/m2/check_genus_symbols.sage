from sage.all import *
import json
exec(open('rank15_common.sage').read())
seed=QuadraticForm(ZZ,G15_SEED).CS_genus_symbol_list()
print('seed genus',seed)
for d in json.load(open('rank15_grams.json')):
    G=matrix(ZZ,d['G']); gs=QuadraticForm(ZZ,G).CS_genus_symbol_list()
    print('rank15 class',d['idx'],gs, gs==seed)
for d in json.load(open('rank9_grams.json')):
    G=matrix(ZZ,d['G']); gs=QuadraticForm(ZZ,G).CS_genus_symbol_list()
    print('rank9 class',d['idx'],gs)
G7=block_diagonal_matrix([A1,cartan_D(6)])
print('rank7',QuadraticForm(ZZ,G7).CS_genus_symbol_list())
