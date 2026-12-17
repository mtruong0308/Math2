import json
from fractions import Fraction

data=json.load(open('explore18c_state.json'))
res=json.load(open('analyze18_explicit_results.json'))

# gram matrices
with open('gram_matrices18.txt','w') as f:
    for i,d in enumerate(data):
        f.write(f'# class {i+1}, |O(L)|={d["aut"]}, inv3={d["inv"]}\n')
        for row in d['gram']:
            f.write(' '.join(str(x) for x in row)+'\n')
        f.write('\n')

# section matrices
with open('sections18.txt','w') as f:
    for i,r in enumerate(res):
        if r['section_matrix'] is not None:
            f.write(f'# class {i+1} section involution M (18x18), M^T G M=G, M^2=I\n')
            for row in r['section_matrix']:
                f.write(' '.join(str(x) for x in row)+'\n')
            f.write('\n')

# table
def roots_str(r):
    return ' + '.join(r['blocks'])
with open('table18.txt','w') as f:
    f.write('rank 18 positive definite even lattices with A_L = A_1^2+ (q-values 0,1/4,1/4,1/2), det L=4\n')
    f.write('Genus mass m = 692319119/15105094674429247488000\n\n')
    f.write(f'{"#":>2} {"root lattice R(L) (or R\u2032)":<34} {"m_R":>3} {"|O(L)|":>24} {"|O_#(L)|":>24} {"|Out|":>6} {"|S|":>4} {"img":>3} {"status":<22}\n')
    for i,(d,r) in enumerate(zip(data,res)):
        aut=int(d['aut']); img=r['img_order']; Osh=aut//img
        f.write(f'{i+1:>2} {roots_str(r):<34} {r["m"]:>3} {aut:>24} {Osh:>24} {r["Out_order"]:>6} {r["S_order"]:>4} {img:>3} {r["status"]:<22}\n')
    f.write('\n')
    tot=Fraction(0)
    for d in data: tot += Fraction(1,int(d['aut']))
    f.write(f'sum 1/|O(L)| = {tot.numerator}/{tot.denominator}\n')
mass=Fraction(692319119,15105094674429247488000)
f.write if False else None
print('mass equality:', tot==mass)
