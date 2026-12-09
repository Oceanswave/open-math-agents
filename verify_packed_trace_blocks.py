"""Decode all compressed bitset certificates and prepare small Lean regression witnesses."""
from prototype_plan_encoding import enc,read,lz4
from pathlib import Path
def decode(data):
    pos=0;raw=bytearray();tokens=0
    def length(x):
        nonlocal pos
        if x!=15:return x
        while True:
            t=data[pos];pos+=1;x+=t
            if t!=255:return x
    while pos<len(data):
        token=data[pos];pos+=1;tokens+=1
        k=length(token//16)
        raw+=data[pos:pos+k];pos+=k
        if pos==len(data):break
        off=int.from_bytes(data[pos:pos+2],'little');pos+=2
        assert 0<off<=len(raw)
        m=length(token%16)+4
        for _ in range(m):raw.append(raw[-off])
    return bytes(raw),tokens
def literal(b):return hex(int.from_bytes(b,'little'))
if __name__=='__main__':
    samples=[];totals=[0,0,0,0]
    for k in (6,71):
        for t in range(13):
            rows=read(k,t)
            for i in range(0,len(rows),32):
                raw=b''.join(enc(r,5,1) for r in rows[i:i+32]);z=lz4(raw)
                data,n=decode(z);assert data==raw
                for j,x in enumerate((len(raw),len(z),n,1)):totals[j]+=x
                if t==0 and i==0:samples.append((k,n,z,raw))
    print('decoded bytes, compressed bytes, tokens, blocks',*totals)
    per=['import PackedTraceBlocks','namespace PrimeFourthUniversal.Cross.Net.Local']
    for k,n,z,raw in samples:
        name=f'packed_rounds_{k}'
        per+=['set_option maxRecDepth 20000 in','set_option maxHeartbeats 3000000 in',f'theorem {name}:unpackLZ4 {n} {literal(z)}={literal(raw)}:=by decide +kernel',f'#print axioms {name}']
    per+=['end PrimeFourthUniversal.Cross.Net.Local']
    Path('CheckPackedTraceBlocks.lean').write_text('\n'.join(per)+'\n')
