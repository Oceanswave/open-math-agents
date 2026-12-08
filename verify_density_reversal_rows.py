from itertools import groupby


def brute(bits):
    runs=[len(list(g)) for _,g in groupby(bits)]
    long=sum(r for r in runs if r>=5)
    flat=sum(bits[m-5:m] in ('00000','11111') for m in range(5,len(bits)+1))
    assert long<=5*flat
    return flat


def check():
    for j in range(2**16):
        word=format(j,'016b')
        n=brute(word)
        assert n==brute(word[:-1])+(word[-5:] in ('00000','11111'))
    for start in range(5):
        for j in range(2**12):
            word=format(j,'012b')
            b=d=1
            boxes=[(b,d)]
            for bit in word:
                if bit=='0':d+=b
                else:b+=d
                boxes.append((b,d))
            qualifies=[29*(x*y)**2<=(x*x+y*y)**2 for x,y in boxes]
            flat=0
            for k in range(start,8):
                if word[k:k+5] in ('00000','11111'):
                    assert qualifies[k] or qualifies[k+5]
                    flat+=1
            assert flat<=2*sum(qualifies[start:])
    print('65,536 binary words and 20,480 shifted intervals passed the run-count and endpoint charging checks.')


if __name__=='__main__':
    check()

