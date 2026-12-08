"""Check the cutoff budget on all choices in a binary refinement tree."""
def visit(m,n,depth,counts):
    if not depth:
        return
    L=m+n
    for update_lower in (True,False):
        a,b=(n,m) if update_lower else (m,n)
        m1,n1=(m,L) if update_lower else (L,n)
        X=L+(m1+n1)
        for next_lower in (True,False):
            next_retained=m1 if next_lower else n1
            Y=2*(m1+n1)+next_retained
            ordinary=(next_lower==update_lower and a>=9*b)
            if ordinary:
                assert Y**64 >= X**64+9*b
            else:
                assert 30*Y >=31*X and Y**64 >=3*X**64
            counts[int(ordinary)] += 1
        visit(m1,n1,depth-1,counts)

if __name__=='__main__':
    counts=[0,0]
    visit(5,6,15,counts)
    assert all(counts)
    print(f'Checked {sum(counts)} pairs of successive mutations, including {counts[1]} additive updates.')

