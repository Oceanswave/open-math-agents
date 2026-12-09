"""Measure exact round encodings before selecting a kernel decoder."""
from pathlib import Path
from re import findall
from ctypes import CDLL,create_string_buffer
from ctypes.util import find_library
from zlib import compress
from collections import Counter
lib=CDLL(find_library('lz4'))
def lz4(b):
    cap=lib.LZ4_compressBound(len(b));out=create_string_buffer(cap)
    n=lib.LZ4_compress_HC(b,out,len(b),cap,12)
    assert n
    return out.raw[:n]
def vn(v):
    assert v>=0
    out=[]
    while v>=128:out.append(128+v%128);v//=128
    out.append(v);return bytes(out)
def dz(n):return 2*n if n>=0 else -2*n-1
def read(k,q):
    return [[tuple(map(int,x)) for x in findall(r'\(\((\d+),\((\d+),(\d+)\)\),(\d+),(\d+)\)',l)] for l in Path(f'Local{k}q{q}.lean').read_text().splitlines() if l.startswith('private def o')]
def enc(notes,nc,mode):
    out=vn(len(notes))
    if mode==0:
        return out+b''.join(vn(n) for item in notes for n in item[:nc])
    for c in range(nc):
        column=[row[c] for row in notes]
        if mode>=1:column=[dz(b-a) for a,b in zip([0]+column,column)]
        if mode>=2:
            chunks=[]
            for v in column:
                if chunks and chunks[-1][0]==v:chunks[-1][1]+=1
                else:chunks.append([v,1])
            out+=b''.join(vn(x)+vn(rep) for x,rep in chunks)
        else:
            out+=b''.join(map(vn,column))
    return out
if __name__=='__main__':
    data=[[read(k,j) for j in range(13)] for k in (6,71)]
    for nc in [3,5]:
        for mode in (0,1,2):
            groups=[b''.join(enc(r,nc,mode) for r in rounds) for k in data for rounds in zip(*k)]
            print(nc,mode,'raw',sum(map(len,groups)),'lz4',sum(len(lz4(g)) for g in groups),'zip',sum(len(compress(g,9)) for g in groups),'whole',len(lz4(b''.join(groups))),flush=True)
