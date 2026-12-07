import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x84 : List ℕ := [143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x84 : band asFor457 middle457 84 candidate457x84=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x84 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 673≤d) (hi : d<881) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x84 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<84+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
