exec(open('structure_lib.sage').read())
import json
for d in json.load(open('rank15_grams.json')):
    G=matrix(ZZ,d['G'])
    if d['idx']==0: continue
    info=analyze_class(G)
    C=info['C']; H=info['H']
    print('class',d['idx'],'|H|',len(H),'q(H) all int:',all(qval(C,h) in ZZ for h in H),'q nonzero:',[qval(C,h) for h in H if any(x!=0 for x in h)])
for d in json.load(open('rank9_grams.json')):
    G=matrix(ZZ,d['G']); info=analyze_class(G); C=info['C']; H=info['H']
    print('rank9 class',d['idx'],'|H|',len(H),'q(H) all int:',all(qval(C,h) in ZZ for h in H))
