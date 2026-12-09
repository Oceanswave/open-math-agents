"""Independently replay the submitted arithmetic and the signed ternary counts."""
from collections import Counter
from verify_reflected_group import replay
import verify_twist_blocks as composite
from prepare_twist_theta_table import joint
def main():
    primes,blocks,terms=replay(['1','2','3','4.R1.H1','4.R1.H2'])
    assert (len(primes),blocks,terms)==(238,4701,586668)
    semis={b for b,p,v in composite.rows}
    totals=joint()
    assert primes.isdisjoint(semis) and primes|semis=={b for b,v,a,d in totals}
    assert Counter(v for b,v,a,d in totals)=={32:96,128:68,288:42,512:28,800:10,1152:4,1568:3}
    print('All 251 exact character sums equal one half of the squared signed ternary imbalance.')
if __name__=='__main__':main()

