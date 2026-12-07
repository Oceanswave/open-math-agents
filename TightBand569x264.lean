import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x264 : List ℕ := [5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x264 : band asFor569 middle569 264 candidate569x264=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x264 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2113≤d) (hi : d<2305) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x264 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<264+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
