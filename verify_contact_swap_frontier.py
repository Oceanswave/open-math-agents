"""Check forced contexts and exact polarized swap inequalities along the Farey directive."""
from hashlib import sha256
from pathlib import Path
from sys import argv
import json
from contact_overlap_fast import language
from farey_return_directive import cycle, directive, product, Integer
from palindrome_swap_certificate import certify


def frontier(limit):
    bans=[b'00',b'010',b'0110',b'01110',b'111111']
    rows=[]
    cutoff=7
    lo,hi=b'111110',b'11110'
    A=tuple(map(Integer,cycle(lo.decode())))
    B=tuple(map(Integer,cycle(hi.decode())))
    d,base,_=list(language(54))[-1]
    cand54=[format(w,'054b').encode() for w in base]
    assert all(not w.startswith(v,7) for w in cand54 for v in bans)
    for m,n,i,j,up in directive(limit):
        L=m+n
        if L>limit:
            break
        merge=lo+hi
        C=product(A,B)
        V=product(product((1,0,-1,1),C),(1,-1,0,1))
        assert len(merge)==L and merge.count(b'0')==i+j
        center=merge[1:-1]
        assert merge[0:1]==b'1' and merge[-1:]==b'0' and center==center[::-1] and V[0]==V[3]
        digit=b'0' if up else b'1'
        word=digit+center+digit
        if L<=36:
            assert all(not w.startswith(word,7) for w in cand54)
            h=None
        else:
            S,T=(cycle('10'),cycle('01')) if up else (cycle('01'),cycle('10'))
            trace=V[0]*T[0]+V[1]*T[2]+V[2]*T[1]+V[3]*T[3]
            assert (trace**2 > Integer(1)<<L)==up
            cap=(m if up else n)-2
            h=min(32,cap)
            while not certify(V,S,T,L,center[:h].decode(),up):
                assert h<cap, (L,h)
                h=min(cap,2*h)
            other=b'1' if up else b'0'
            context=other+center[:h]
            forced=word
            for bit in context:
                wrong=forced+(b'1' if bit==48 else b'0')
                assert any(wrong.endswith(b) for b in bans), (L,len(forced)-L)
                forced+=bytes([bit])
            cutoff+=h+1
        bans.append(word)
        rows.append(dict(length=L,zeros_in_mediant=i+j,forbidden_end=digit.decode(),
                         context_beyond_pair=h,cutoff=cutoff,word_sha256=sha256(word).hexdigest()))
        print(L,h,cutoff,flush=True)
        if up:
            hi,B=merge,C
        else:
            lo,A=merge,C
    return dict(last=rows[-1]['length'],cutoff=cutoff,base_window=54,base_offset=7,rows=rows)


if __name__=='__main__':
    max_length=int(argv[1]) if len(argv)>1 else 3000000
    result=frontier(max_length)
    if len(argv)>2 or len(argv)==1:
        dest=Path(argv[2]) if len(argv)>2 else Path(__file__).with_name("contact-swap-frontier.json")
        if dest.exists():
            assert result==json.loads(dest.read_text())
        else:
            dest.write_text(json.dumps(result,indent=2)+'\n')
    print('Verified',len(result['rows']),'central words through length',result['last'],'with cutoff',result['cutoff'])

