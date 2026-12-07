import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x85 : List ℕ := [3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x85 : band asFor401 middle401 85 candidate401x85=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x85 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 681≤d) (hi : d<953) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x85 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<85+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
