import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x240 : List ℕ := [17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x240 : band asFor457 middle457 240 candidate457x240=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x240 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1921≤d) (hi : d<2129) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x240 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<240+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
