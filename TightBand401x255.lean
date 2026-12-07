import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x255 : List ℕ := [13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x255 : band asFor401 middle401 255 candidate401x255=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x255 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2041≤d) (hi : d<2313) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x255 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<255+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
