from sage.all import *
def signed_perm_permutation(n, images):
    # images: list length n of signed integers +-1..+-n
    # symbols: 1..n -> +, n+1..2n -> negative
    def enc(x):
        return x if x>0 else n+(-x)
    p=[]
    for i in range(1,n+1):
        p.append(enc(images[i-1]))
    for i in range(1,n+1):
        # image of -i = - image(i)
        im=images[i-1]
        p.append(enc(-im))
    # check permutation
    assert sorted(p)==list(range(1,2*n+1))
    return Permutation(p)
n=7
gens=[]
# s0': e1->-e1, e2->-e2
im=list(range(1,n+1)); im[0]=-1; im[1]=-2
gens.append(signed_perm_permutation(n,im))
# s_i: swap i,i+1
for i in range(1,n):
    im=list(range(1,n+1)); im[i-1]=i+1; im[i]=i
    gens.append(signed_perm_permutation(n,im))
G=PermutationGroup(gens)
print('order', G.order(), 'expected', 2**(n-1)*factorial(n))
assert G.order()==2**(n-1)*factorial(n)
cc=G.conjugacy_classes()
print('num conj classes', len(cc))
ord2=[c for c in cc if c[0].order()==2]
print('num order2 classes', len(ord2))
print('sizes order2', sorted([int(c.cardinality()) for c in ord2]))
inv_count=1+sum(int(c.cardinality()) for c in ord2)
print('involutions incl id', inv_count)
