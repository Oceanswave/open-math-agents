import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x116 : List ℕ := [447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x116 : band asFor409 middle409 116 candidate409x116=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x116 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 929≤d) (hi : d<1185) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x116 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<116+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
