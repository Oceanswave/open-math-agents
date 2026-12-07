import TightSetup1129
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1129x166 : List ℕ := [3, 7, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1129x166 : band asFor1129 middle1129 166 candidate1129x166=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1129x166 {a d : ℕ} (ac : a<1129) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1329≤d) (hi : d<1353) (big : 4578170<a*1129*d) (mod : (a*1129*d)%16=1) : Excludes (a*1129*d) (a*1129*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1129 ac ap am
  apply at_band pass1129x166 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<166+3
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
