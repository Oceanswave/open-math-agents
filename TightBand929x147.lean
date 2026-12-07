import TightSetup929
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate929x147 : List ℕ := [11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass929x147 : band asFor929 middle929 147 candidate929x147=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule929x147 {a d : ℕ} (ac : a<929) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1177≤d) (hi : d<1297) (big : 4578170<a*929*d) (mod : (a*929*d)%16=1) : Excludes (a*929*d) (a*929*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup929 ac ap am
  apply at_band pass929x147 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<147+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
