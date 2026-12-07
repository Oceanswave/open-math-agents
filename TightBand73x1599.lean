import TightSetup73
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate73x1599 : List ℕ := [11, 3, 1561590672238, 7, 3, 41, 1546094237298, 3, 13, 5, 3, 11, 934413555595, 3, 5, 37, 3, 7, 17, 3, 5899650414, 13, 3, 19, 5, 3, 2119780604356, 1439760735490, 3, 5, 54975038256, 3, 479995981017, 11, 3, 17, 103, 3, 7, 5, 3, 1185003181165, 19, 3, 5, 7, 3, 13, 1792979750853, 3, 79, 43, 3, 533114012074, 5, 3, 1170745844066, 65031686062, 3, 5, 13, 3, 97, 534681438876, 3, 22521031096, 7, 3, 94249316266, 5, 3, 31, 29, 3, 5, 59, 3, 11, 2412344842178, 3, 7, 1278177281203, 3, 2166929957825, 5, 3, 13, 7, 3, 5, 401161077561, 3, 83, 2192973922707, 3, 2042370258362, 71, 3, 1039023744844, 5, 3, 7, 31, 3, 5, 1062336033996, 3, 478041896438, 7, 3, 11, 2461592716536, 3, 1413860922649, 5, 3, 1290159556624, 935699288133, 3, 5, 17, 3, 7, 23, 3, 13, 37, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass73x1599 : band asFor73 middle73 1599 candidate73x1599=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule73x1599 {a d : ℕ} (ac : a<73) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 12793≤d) (hi : d<13817) (big : 4578170<a*73*d) (mod : (a*73*d)%16=1) : Excludes (a*73*d) (a*73*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup73 ac ap am
  apply at_band pass73x1599 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1599+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
