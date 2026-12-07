import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x2869 : List ℕ := [3, 3611669969358, 103, 3, 5, 8225421482480, 3, 7, 6239724852352, 3, 31, 6867740646431, 3, 4001665774510, 5, 3, 7731023438122, 11, 3, 5, 29, 3, 101, 17, 3, 13, 19, 3, 7, 5, 3, 2219197314354, 3691931408030, 3, 5, 7, 3, 67, 13, 3, 17, 31, 3, 11846187228266, 5, 3, 10169049469897, 41, 3, 5, 11, 3, 7345021877925, 97, 3, 149, 7, 3, 9139398933617, 5, 3, 11, 131, 3, 5, 8155454472980, 3, 83, 12339082147267, 3, 7, 43, 3, 2448684659640, 5, 3, 7546805991808, 7, 3, 5, 12080194210813, 3, 5175674181773, 11, 3, 5220379065234, 47, 3, 41, 5, 3, 7, 11427541769763, 3, 5, 23, 3, 61, 7, 3, 8619679296029, 8302612491702, 3, 13, 5, 3, 6237851250268, 29, 3, 5, 4742569475217, 3, 7, 5803981636298, 3, 8095834939011, 11, 3, 23, 5, 3, 19, 7983079293917, 3, 5, 17, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x2869 : band asFor41 middle41 2869 candidate41x2869=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x2869 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 22953≤d) (hi : d<23977) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x2869 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2869+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
