"""Aggregate audit data by disposable key. Use cwd containing set-1.json etc."""
from pathlib import Path
import csv, json, math
from scipy import stats
from statistics import stdev,mean
d={i:json.loads(Path(f'set-{i}.json').read_text()) for i in range(1,97)}
def rows(first,last,b,g):
    out=[]
    for i in range(first,last+1):
        take=[v for v in d[i] if v['bits']==b and (v['group']==g or g=='all')]
        assert len(take)==(3 if g=='all' else 1)
        assert all(v['n']==128 for v in take)
        out.append(take)
    return out
def result(first,last,b,g,name,k=1):
    x=rows(first,last,b,g)
    def pooled(n):
        return [sum(a[n] for a in p) for p in x]
    weight=1000 if name=='center' else 1e6
    vals=[weight*a/n for a,n in zip(pooled(name),pooled('n'))]
    m=mean(vals)
    se=stdev(vals)/math.sqrt(len(vals))
    p=2*stats.t.sf(abs(m/se),len(vals)-1)
    margin=se*stats.t.ppf(1-.025/k,len(vals)-1)
    return dict(mode=b,group=g,score=name,keys=len(vals),N=sum(pooled('n')),mean=m,lower=m-margin,upper=m+margin,
        p=p,adjusted_p=min(1,k*p), family=k,hits=sum(pooled('hits')),iterations=sum(pooled('trials'))/sum(pooled('n')),max_iterations=max(a['maxTrials'] for l in x for a in l))
confirm=[result(33,96,2,g,name,3) for g,name in [('all','edge'),('zeros','center'),('adaptive','edge')]]
explore=[result(a,l,b,g,k) for a,l in [(1,8),(9,32),(1,32)] for b in [1,2] for g in ['all','zeros','ones','adaptive'] for k in ['edge','center']]
summary=[result(1,l,b,'all','center') for b,l in [(0,8),(1,32),(2,96)]]
if __name__=='__main__':
    for name,records in [('exploration',explore),('confirmation',confirm),('summary',summary)]:
        with open(name+'.csv','w') as file:
            w=csv.DictWriter(file,fieldnames=['phase']+list(records[0]))
            w.writeheader()
            for r in records:
                phase=({8:'first',24:'second',32:'pooled'}[r['keys']] if name=='exploration' else name)
                w.writerow(dict(phase=phase,**r))
                if name!='exploration': print({s:round(float(v),6) if type(v)!=str else v for s,v in r.items()})
    assert sum(r['N'] for r in summary)==52224
