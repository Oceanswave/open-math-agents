# Sum of all exceptions to representation by distinct prime fourth powers

The positive integers that cannot be expressed as a sum of fourth powers of distinct primes have total sum **2,386,687,627,650,683,993,061**. The same set has **31,332,338,304** elements and largest element **340,250,525,752**. The empty sum represents zero. [Exact sum](ExactExceptionValueSum.lean) · [Population of the same set](AllExceptionCardinality.lean) · [Count and largest exception](NoeVerified.lean)

The proof identifies a finite set whose membership is equivalent, for every natural number, to failure of representation. It partitions that set by the remainder modulo 240. Within class r, the injective map from the exception index j to the value 240j+r turns the sum into the certified weighted class sum. The final theorem checks that the list of classes has no repeats and exhausts every remainder. [Membership and disjoint partition](AllExceptionValueSum.lean) · [Completeness and summation](CompleteResidueMoment.lean) · [All 240 class values](Residue87MomentSubtotal.lean)

