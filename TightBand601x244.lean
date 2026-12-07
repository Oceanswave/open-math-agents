import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x244 : List ℕ := [3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x244 : band asFor601 middle601 244 candidate601x244=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x244 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1953≤d) (hi : d<2121) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x244 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<244+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
