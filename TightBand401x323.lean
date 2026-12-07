import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x323 : List ℕ := [5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x323 : band asFor401 middle401 323 candidate401x323=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x323 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2585≤d) (hi : d<2857) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x323 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<323+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
