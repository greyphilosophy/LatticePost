"""Count each study record once, with no double counting of repeated score rows."""
from pathlib import Path
import csv, json
from statistics import mean
def get_summary():
    all_rows=[[] for _ in range(3)]
    all_keys=0
    for study,size in [('set',96),('persistence',8),('recheck',32)]:
        for i in range(1,1+size):
            file=Path(f'{study}-{i}.json')
            data=json.loads(file.read_text())
            all_keys+=1
            for row in data:
                all_rows[row['bits']].append((file.name,row))
    assert all_keys==136
    totals=[]
    for mode, rows in enumerate(all_rows):
        n=sum(v['n'] for _,v in rows)
        passes=sum(v['trials'] for _,v in rows)
        keys=len(set(name for name,_ in rows))
        totals.append(dict(mode=mode,keys=keys,N=n,trials=passes,iterations=passes/n,
                           max_iterations=max(v['maxTrials'] for _,v in rows)))
    assert [r['N'] for r in totals]==[3072,28672,118784]
    assert [r['keys'] for r in totals]==[8,40,136]
    return totals
if __name__=='__main__':
    totals=get_summary()
    with open('counts.csv','w') as f:
        writer=csv.DictWriter(f,fieldnames=list(totals[0]))
        writer.writeheader()
        writer.writerows(totals)
    print(totals)
    print('All accepted:',sum(r['N'] for r in totals),'recovery modes:',sum(r['N'] for r in totals[1:]))
