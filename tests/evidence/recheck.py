"""Test the single preselected split-half outcome on an independent set of keys."""
from pathlib import Path
import csv, json, math
from statistics import mean, stdev
from scipy.stats import t
keys = [json.loads(Path(f'recheck-{i}.json').read_text()) for i in range(1,33)]
assert all(len(row)==1 and row[0]['bits']==2 and row[0]['n']==2048 for row in keys)
values=[row[0]['center']*1e6 for row in keys]
n=len(values)
mid=mean(values)
se=stdev(values)/math.sqrt(n)
r=t.ppf(.975,n-1)*se
p=2*t.sf(abs(mid/se),n-1)
total=sum(v[0]['n'] for v in keys)
record=dict(mode=2,score='center',scale=1e6,keys=n,N=total,mean=mid,lower=mid-r,upper=mid+r,p=p,
            iterations=sum(v[0]['trials'] for v in keys)/total,max_iterations=max(v[0]['maxTrials'] for v in keys))
if __name__=='__main__':
    with open('recheck.csv','w') as f:
        writer=csv.DictWriter(f,fieldnames=list(record))
        writer.writeheader()
        writer.writerow(record)
        print(record)
    assert record['N']==65536
