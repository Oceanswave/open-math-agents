import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x84 : List ℕ := [143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x84 : band asFor257 middle257 84 candidate257x84=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x84 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 673≤d) (hi : d<1081) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x84 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<84+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
