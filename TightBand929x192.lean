import TightSetup929
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate929x192 : List ℕ := [29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass929x192 : band asFor929 middle929 192 candidate929x192=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule929x192 {a d : ℕ} (ac : a<929) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1537≤d) (hi : d<1641) (big : 4578170<a*929*d) (mod : (a*929*d)%16=1) : Excludes (a*929*d) (a*929*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup929 ac ap am
  apply at_band pass929x192 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<192+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
