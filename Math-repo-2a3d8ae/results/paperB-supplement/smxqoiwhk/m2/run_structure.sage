exec(open('structure_lib.sage').read())
import json, time
data=json.load(open('rank15_classes.json'))
for d in data:
    G=matrix(ZZ,d['G'])
    t=time.time()
    info=analyze_class(G)
    print('=== class',d['idx'],'nroots',info['nroots'],'rankR',info['rankR'],'types',info['types'],'time',time.time()-t)
    if 'H_order' in info:
        print('  |A_R|',info['A_R_order'],'|H|',info['H_order'],'AL_iso_Delta2',info['AL_iso'],
              '|Out(R)|',info['out_order'],'|Stab|',info['stab_order'],'action_nontrivial',info['action_nonTrivial'])
        print('  stab',info['stab'])
        print('  action_perms',info['action_perms'])
        # compare |O(L)| = |W(R)|*|Stab|
        w=1
        for typ,rank in info['types']:
            if typ.startswith('A'): w*=factorial(rank+1)
            elif typ.startswith('D'): w*=2**(rank-1)*factorial(rank)
            elif typ=='E6': w*=51840
            elif typ=='E7': w*=2903040
            elif typ=='E8': w*=696729600
        print('  |W(R)|',w,'|W|*|Stab|',w*info['stab_order'],'Sage aut',d['aut'])
