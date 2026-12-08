import WeightedPopulation
namespace FourthKernel.Moments
open Finset PrimeFourthWide
def stripeSum (k n x start len:ℕ):ℕ:=
  ∑ i∈range len,2^(start+i)*ones n (x &&& indexMask k (start+i))
theorem stripe_append (k n x s a b:ℕ):
    stripeSum k n x s (a+b)=stripeSum k n x s a+stripeSum k n x (s+a) b:=by
  simp [stripeSum,Finset.sum_range_add,Nat.add_assoc]
theorem weighted_stripes (k n x:ℕ):weightedPopulation k n x=stripeSum k n x 0 k:=by
  simp [weightedPopulation,stripeSum]
#print axioms stripe_append
end FourthKernel.Moments

