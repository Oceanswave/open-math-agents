import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x51 : List ℕ := [61375292, 3, 5, 37219735, 3, 64726166, 30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x51 : band asFor401 middle401 51 candidate401x51=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x51 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 409≤d) (hi : d<681) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x51 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<51+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
