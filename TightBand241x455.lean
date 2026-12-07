import TightSetup241
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate241x455 : List ℕ := [11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5, 26582562469, 3, 13, 11, 3, 29303591659, 23, 3, 7, 5, 3, 8277840815, 40397698595, 3, 5, 7, 3, 13017077890, 31, 3, 59, 17, 3, 41, 5, 3, 59951993338, 19, 3, 5, 37, 3, 58112628044, 58377519609, 3, 42937746361, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass241x455 : band asFor241 middle241 455 candidate241x455=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule241x455 {a d : ℕ} (ac : a<241) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3641≤d) (hi : d<4089) (big : 4578170<a*241*d) (mod : (a*241*d)%16=1) : Excludes (a*241*d) (a*241*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup241 ac ap am
  apply at_band pass241x455 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<455+56
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
