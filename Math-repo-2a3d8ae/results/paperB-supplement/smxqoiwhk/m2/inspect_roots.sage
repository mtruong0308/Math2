from sage.all import *
import json
data=json.load(open('rank15_classes.json'))
G=matrix(ZZ,data[0]['G'])
Q=QuadraticForm(ZZ,G)
print(type(Q), Q)
sv=Q.short_vector_list_up_to_length(2)
print(len(sv), [len(x) for x in sv])
print(sv[1][:5])
print(type(sv[1][0]))
G1=matrix(ZZ,data[1]['G'])
Q1=QuadraticForm(ZZ,G1)
r1=Q1.short_vector_list_up_to_length(2)[1]
print('class1 first',r1[:5])
print('neg in?', any(tuple(-x) in set(tuple(y) for y in r1) for x in r1[:10]))
