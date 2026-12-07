import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x116 : List ℕ := [447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x116 : band asFor521 middle521 116 candidate521x116=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x116 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 929≤d) (hi : d<1129) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x116 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<116+25
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
