import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x344 : List ℕ := [14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x344 : band asFor457 middle457 344 candidate457x344=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x344 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2753≤d) (hi : d<2961) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x344 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<344+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
