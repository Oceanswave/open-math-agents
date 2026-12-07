import TightSetup113
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate113x1588 : List ℕ := [3, 1615045601713, 1671525178584, 3, 47, 5, 3, 7, 113, 3, 5, 11, 3, 1561590672238, 7, 3, 41, 1546094237298, 3, 13, 5, 3, 11, 934413555595, 3, 5, 37, 3, 7, 17, 3, 5899650414, 13, 3, 19, 5, 3, 2119780604356, 1439760735490, 3, 5, 54975038256, 3, 479995981017, 11, 3, 17, 103, 3, 7, 5, 3, 1185003181165, 19, 3, 5, 7, 3, 13, 1792979750853, 3, 79, 43, 3, 533114012074, 5, 3, 1170745844066, 65031686062, 3, 5, 13, 3, 97, 534681438876, 3, 22521031096, 7, 3, 94249316266, 5, 3, 31, 29, 3, 5, 59, 3, 11, 2412344842178, 3, 7, 1278177281203, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass113x1588 : band asFor113 middle113 1588 candidate113x1588=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule113x1588 {a d : ℕ} (ac : a<113) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 12705≤d) (hi : d<13457) (big : 4578170<a*113*d) (mod : (a*113*d)%16=1) : Excludes (a*113*d) (a*113*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup113 ac ap am
  apply at_band pass113x1588 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1588+94
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
