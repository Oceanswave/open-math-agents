import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x244 : List ℕ := [3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x244 : band asFor409 middle409 244 candidate409x244=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x244 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1953≤d) (hi : d<2209) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x244 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<244+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
