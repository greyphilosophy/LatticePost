"""Separate split-half study, with one independent observation per disposable key."""
from pathlib import Path
import csv, json, math
from statistics import mean, stdev
from scipy.stats import t
keys = [json.loads(Path(f'persistence-{i}.json').read_text()) for i in range(1,9)]
assert all(len(row)==2 for row in keys)
rows=[]
for mode in (1,2):
    samples=[row[mode-1] for row in keys]
    assert all(v['bits']==mode and v['n']==2048 for v in samples)
    for score, scale in [('center',1e6), ('edge',1e9)]:
        values=[v[score]*scale for v in samples]
        n=len(values)
        mid=mean(values)
        r=t.ppf(1-.025/4,n-1)*stdev(values)/math.sqrt(n)
        total=sum(v['n'] for v in samples)
        rows.append(dict(mode=mode,score=score,scale=scale,keys=n,N=total,mean=mid,lower=mid-r,upper=mid+r,
                         hits=sum(v['hits'] for v in samples),iterations=sum(v['trials'] for v in samples)/total,
                         max_iterations=max(v['maxTrials'] for v in samples)))
if __name__=='__main__':
    with open('persistence.csv','w') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        for row in rows:
            writer.writerow(row)
            print(row)
    assert sum(row['N'] for row in rows if row['score']=='center')==32768
