import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x82 : List ℕ := [3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x82 : band asFor281 middle281 82 candidate281x82=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x82 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 657≤d) (hi : d<1025) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x82 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<82+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
