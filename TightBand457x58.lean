import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x58 : List ℕ := [3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x58 : band asFor457 middle457 58 candidate457x58=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x58 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 465≤d) (hi : d<673) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x58 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<58+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
