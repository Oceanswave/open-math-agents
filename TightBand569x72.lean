import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x72 : List ℕ := [41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x72 : band asFor569 middle569 72 candidate569x72=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x72 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 577≤d) (hi : d<769) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x72 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<72+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
