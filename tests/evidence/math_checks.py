"""Public-parameter checks. Independent of any key or signing run."""
import math
import numpy as np
from scipy.stats import binom
q, gamma2, beta = 8380417, 261888, 196
def high(t):
    return (((t % q) + gamma2 - 1) // (2*gamma2)) % 16
tot=0
for start in range(0,q,200000):
    r = np.arange(start,min(start+200000,q),dtype=np.int64)
    h = high(r)
    l = (r - h*(2*gamma2) + (q//2)) % q - q//2
    keep = np.abs(l) < gamma2-beta
    for d in (-beta,beta):
        assert np.array_equal(high(r[keep]+d),h[keep])
    tot += np.count_nonzero(keep)
print('Residues passing low-bit test and stable at both extremes:',tot,'of',q)
for b,T,S in [(1,524091,524483),(2,262045,262437)]:
    intervals=[(k*T+(k>=0),k*T+(k>=0)+T-1) for k in range(-(2**(b-1)),2**(b-1))]
    for a,h in intervals:
        assert h-a+1+2*beta==S
        assert -524287 <= a-beta <= h+beta <= 524288
        for d in range(-beta,beta+1):
            assert a-beta<=a-d<=h-d<=h+beta
    print(b,'bits: targets',intervals,'scalar response gate',(T/S)**1280)
    print('log2 P[insufficient words]',binom.logsf(45,1325,(2**32%S)/2**32)/math.log(2))
p=(4*gamma2+1)/q
logD=256*math.log2(p**6+262437**(-5))
print('log2 upper bound for E D:',logD,'log2 Markov bound for three profiles:',logD+4094+math.log2(3))
print('512-attempt exhaustion, conditional toy model p=1/21:',(1-1/21)**512)
