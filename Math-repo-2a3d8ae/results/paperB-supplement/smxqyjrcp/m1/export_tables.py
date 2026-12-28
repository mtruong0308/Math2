import json, csv
from fractions import Fraction

data=json.load(open('fullroot_det_le_512.json'))
recs=data['records']
with open('classes_fullroot_det_le_512.csv','w',newline='') as f:
    w=csv.writer(f)
    w.writerow(['idx','m','detR','root_system','roots','W','Out','orbit_size','stab','image_order','status','invol_nontriv','OL','OSharp','nH','glue'])
    for r in recs:
        glue=';'.join(','.join(row) for row in r['glue'])
        w.writerow([r['type_index'],r['m'],r['detR'],'+'.join(r['comps']),r['roots'],r['W'],r['Out'],
                    r['orbit_size'],r['stab'],r['image_order'],r['status'],r['invol_nontriv'],r['OL'],r['OSharp'],
                    len(r['H']),glue])
with open('gram_matrices_fullroot_det_le_512.txt','w') as f:
    f.write("Gram matrices of the 92 full-root rank-23 classes with det R <= 512 (A_L = Delta_3^2)\n")
    f.write("Bases are those built from R and H; each matrix is 23 x 23, even positive definite, det 8.\n\n")
    for r in recs:
        f.write(f"=== class {r['type_index']}  m={r['m']} detR={r['detR']} R={'+'.join(r['comps'])} roots={r['roots']} |O(L)|={r['OL']} status={r['status']} ===\n")
        for row in r['GL']:
            f.write('[' + ' '.join(f"{x:2d}" for x in row) + ']\n')
        f.write('\n')
with open('sections_fullroot_det_le_512.txt','w') as f:
    f.write("Explicit integral involution sections M for the 62 split full-root rank-23 classes with det R <= 512\n")
    f.write("Convention: M^T G M = G (column action), M^2 = I, M acts nontrivially on A_L = L^v/L.\n")
    f.write("G is the corresponding matrix in gram_matrices_fullroot_det_le_512.txt.\n\n")
    for r in recs:
        if r['status']=='split':
            f.write(f"=== class {r['type_index']}  m={r['m']} R={'+'.join(r['comps'])} ===\n")
            for row in r['section']:
                f.write('[' + ' '.join(f"{x:3d}" for x in row) + ']\n')
            f.write(f"action on Delta_3^2 is nontrivial; outer permutation of simple roots = {r['section_perm']}\n\n")
e8=json.load(open('e8_classes.json'))
with open('gram_matrices_e8_rank23.txt','w') as f:
    f.write("Gram matrices of the 9 rank-23 classes containing an E8 root summand, L = E8 + L15\n")
    f.write("Blocks are diag(Cartan(E8), G15); det 8, even positive definite, A_L = Delta_3^2.\n\n")
    for r in e8:
        f.write(f"=== E8-class {r['idx']} roots15={r['roots15']} roots23={r['roots23']} |O(L)|={r['aut23']} status={r['status']} ===\n")
        for row in r['G']:
            f.write('[' + ' '.join(f"{x:2d}" for x in row) + ']\n')
        f.write('\n')
with open('sections_e8_rank23.txt','w') as f:
    f.write("Sections M = diag(I_8, M15) for the 8 split E8-containing rank-23 classes\n")
    f.write("Convention M^T G M = G, M^2 = I, nontrivial action on A_L.\n\n")
    for r in e8:
        if r['status']=='split':
            f.write(f"=== E8-class {r['idx']} ===\n")
            for row in r['M']:
                f.write('[' + ' '.join(f"{x:3d}" for x in row) + ']\n')
            f.write('\n')
print("exported tables")
