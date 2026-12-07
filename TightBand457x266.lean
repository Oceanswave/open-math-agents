import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x266 : List ℕ := [8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x266 : band asFor457 middle457 266 candidate457x266=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x266 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2129≤d) (hi : d<2337) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x266 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<266+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
