import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x370 : List ℕ := [3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5, 3, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x370 : band asFor457 middle457 370 candidate457x370=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x370 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2961≤d) (hi : d<3169) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x370 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<370+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
