"""Independently replay each witness and validate the shape with an iterative parser."""
from collections import Counter
from pathlib import Path
import hashlib
import sys

def run(program, data, limit):
    stack=[]
    jump={}
    for i,c in enumerate(program):
        if c=='[':
            stack.append(i)
        if c==']':
            j=stack.pop()
            jump[i]=j
            jump[j]=i
    assert not stack
    aux=iter(data)
    pos=pc=time=0
    mem={}
    out=bytearray()
    while pc<len(program):
        c=program[pc]
        x=mem.get(pos,0)
        time+=1
        if c=='>': pos+=1
        elif c=='<': pos-=1
        elif c=='+': mem[pos]=(x+1)%256
        elif c=='-': mem[pos]=(x-1)%256
        elif c==',': mem[pos]=next(aux,0)
        elif c=='.':
            time+=7
            out.append(x)
        elif c=='[':
            if not x: pc=jump[pc]
        elif c==']':
            if x:pc=jump[pc]
        else: raise ValueError('opcode')
        assert time<=limit
        pc+=1
    return bytes(out), time

def closed(b):
    # Working stack of outstanding terms with their local binder depth.
    pending=[0]
    i=0
    while pending:
        if i>=len(b):return False
        d=pending.pop()
        t=b[i]
        i+=1
        if t<4:
            pending.append(d+int(t>0))
            if t==3:pending.append(d)
            pending.append(d)
        elif t<=7:
            if t-4>=d:return False
        elif t<16:pass
        elif t<144:i+=1
        elif t==144:
            if i+2>len(b) or int.from_bytes(b[i:i+2],'big')>=86851-32768:return False
            i+=2
        else:return False
    return i==len(b)

def validate(path,dest,replay=True):
    data=Path('target.txt').read_bytes().replace(b'\r\n', b'\n')
    claim=Path('../../proofs/Hardness/Claim.lean').read_bytes().replace(b'\r\n', b'\n')
    start=claim.index(b'def Hard : Prop :=')
    assert data==claim[start:claim.index(b'\n\n',start)+1]
    byprice=Counter()
    best=0
    total=0
    prior=b''
    with open(dest,'w') as good:
        for row in open(path):
            h,m,program=row.split()
            b=bytes.fromhex(h)
            total+=1
            assert b>prior and len(b)>4
            prior=b
            assert b[0]!=145, 'unresolved general proof'
            if replay:
                width=1+3*len(program)
                assert width<=45
                computed,t=run(program,data,1<<(45-width))
                assert computed==b and width+(t-1).bit_length()==int(m)<=45
            if closed(b):
                best=max(best,len(b))
                byprice[int(m)]+=1
                good.write(row)
    print('distinct',total,'complete',sum(byprice.values()),'max complete bytes',best)
    print('least cost of generators in the tape branch by complete output',sorted(byprice.items()))
    digest = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    assert digest == '85a145ef0d989daba31fa132e4d8b2159542c9f4b8b47512aee13c4c74fc6de7'
    print('sha256', digest)
    print('filtered sha256',hashlib.sha256(Path(dest).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run Python with assertions enabled")
    validate(*sys.argv[1:])
