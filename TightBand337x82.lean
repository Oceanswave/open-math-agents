import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x82 : List ℕ := [3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x82 : band asFor337 middle337 82 candidate337x82=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x82 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 657≤d) (hi : d<969) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x82 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<82+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
