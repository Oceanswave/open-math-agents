import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x113 : List ℕ := [5, 11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x113 : band asFor449 middle449 113 candidate449x113=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x113 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 905≤d) (hi : d<1129) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x113 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<113+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
