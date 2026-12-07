import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x4533 : List ℕ := [5, 3, 7, 11, 3, 5, 6048800251019, 3, 17, 7, 3, 15994006934274, 13, 3, 11, 5, 3, 89, 23, 3, 5, 45971814553048, 3, 7, 18283742044779, 3, 46057611638821, 191, 3, 36353713711090, 5, 3, 59, 30346236013467, 3, 5, 11, 3, 13, 79, 3, 23, 17, 3, 7, 5, 3, 11, 67, 3, 5, 7, 3, 19, 33465301856214, 3, 9648441996540, 37092853191842, 3, 17, 5, 3, 32259909404574, 83, 3, 5, 21667485412040, 3, 31970395484835, 11, 3, 44480746248019, 7, 3, 39522498600102, 5, 3, 13, 37, 3, 5, 35377127234045, 3, 23036200189529, 43, 3, 7, 23, 3, 103, 5, 3, 163, 7, 3, 5, 29, 3, 19994012223962, 2410832808584, 3, 131, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x4533 : band asFor41 middle41 4533 candidate41x4533=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x4533 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 36265≤d) (hi : d<37089) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x4533 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<4533+103
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
