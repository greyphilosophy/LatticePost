"""Count eligible code strings independently of the C++ enumerator by grammar."""
from collections import Counter
from functools import lru_cache
import re,sys
from pathlib import Path
@lru_cache(None)
def shapes(n):
    # Each balanced string is empty, a primitive then a rest, or a
    # bracketed balanced body followed by a balanced rest. Keep
    # (#static dots capped at 5, a dot in a loop, contains + - or ,).
    if not n: return Counter({(0,False,False):1})
    rows=Counter()
    for (k,l,m),c in shapes(n-1).items():
        rows[k,l,m]+=2*c
        rows[k,l,True]+=3*c
        rows[min(5,k+1),l,m]+=c
    for j in range(n-1):
        for (a,b,c),x in shapes(j).items():
            for (d,e,f),y in shapes(n-j-2).items():
                rows[min(a+d,5),e or a>0,c or f]+=x*y
    return rows

def counts(log):
    p=r'^n=(\d+) cap=(\d+) executed=(\d+) timeout=(\d+) short=(\d+) long=(\d+) distinct=(\d+)$'
    rows=re.findall(p,Path(log).read_text(),re.M)
    assert len(rows)==12
    total=actual=0
    for n,row in enumerate(rows,1):
        k,cap,count,over,short,long,distinct=map(int,row)
        c=shapes(n)
        size=sum(c.values())
        eligible=sum(v for (a,b,h),v in c.items() if a>=5 or (b and h))
        assert n==k and cap==2**(45-1-3*n)
        assert eligible==count==over+short+long
        assert distinct<=long
        total+=size
        actual+=eligible
        print(n,size,eligible)
    print('balanced positive-length programs',total,'requiring execution',actual)
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run Python with assertions enabled")
    counts(sys.argv[1])
