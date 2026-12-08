"""Enumerate return words at depth 1,000 and verify their repetition bound using direct string comparisons."""
from contact_word_refinement import refine,core,return_words
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import json


def witness(w,c):
    for b in range(1,(len(w)-c)//2+1):
        t=b+c
        a=w.find(w[b:b+t],0,b+t-1)
        if a>=0:
            assert a<b and w[a:a+t]==w[b:b+t]
            return a,b,t
    return None


def census(n):
    for _,words,_ in refine(n):
        pass
    common,rounds=core(words,n)
    strings=sorted(format(w,f'0{n}b') for w in common)
    lo,hi=0,n//2+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if all(witness(w,mid) is not None for w in strings):
            lo=mid
        else:
            hi=mid
    worst=next(w for w in strings if witness(w,hi) is None)
    assert all(witness(w,lo) is not None for w in strings)
    returns=return_words(common,n)
    # Verify the entire recurrent overlap graph, including coverage of every edge by a return loop.
    mask=(1<<(n-1))-1
    split=[w>>1 for w in common if w%2==0 and w+1 in common]
    assert len(split)==1
    start=split[0]
    total=set()
    for word in returns:
        v=start
        for bit in word:
            edge=2*v+int(bit)
            assert edge in common
            total.add(edge)
            v=edge&mask
        assert v==start
    assert total==common
    result={'n':n,'forward_viable':len(words),'past_rounds':rounds,'core':len(common),'word_list_sha256':sha256(('\n'.join(strings)+'\n').encode()).hexdigest(),'minimum_excess':lo,'extremal_word_sha256':sha256(worst.encode()).hexdigest(),'zero_frequency_bounds':[str(x) for x in sorted(Fraction(w.count('0'),len(w)) for w in returns)],'cycles':[{'length':len(w),'zeros':w.count('0'),'bits':w} for w in returns]}
    return result


if __name__=='__main__':
    import sys
    n=int(sys.argv[1]) if len(sys.argv)>1 else 1000
    result=census(n)
    target=Path(__file__).with_name(f'contact-return-{n}.json')
    if target.exists():
        assert json.loads(target.read_text())==result
    else:
        target.write_text(json.dumps(result,indent=2)+'\n')
    print(n,result['core'],result['minimum_excess'],result['zero_frequency_bounds'],result['word_list_sha256'],flush=True)

