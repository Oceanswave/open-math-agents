import TightSetup1129
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1129x142 : List ℕ := [3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1129x142 : band asFor1129 middle1129 142 candidate1129x142=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1129x142 {a d : ℕ} (ac : a<1129) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1137≤d) (hi : d<1233) (big : 4578170<a*1129*d) (mod : (a*1129*d)%16=1) : Excludes (a*1129*d) (a*1129*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1129 ac ap am
  apply at_band pass1129x142 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<142+12
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
