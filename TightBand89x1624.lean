import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x1624 : List ℕ := [3, 2119780604356, 1439760735490, 3, 5, 54975038256, 3, 479995981017, 11, 3, 17, 103, 3, 7, 5, 3, 1185003181165, 19, 3, 5, 7, 3, 13, 1792979750853, 3, 79, 43, 3, 533114012074, 5, 3, 1170745844066, 65031686062, 3, 5, 13, 3, 97, 534681438876, 3, 22521031096, 7, 3, 94249316266, 5, 3, 31, 29, 3, 5, 59, 3, 11, 2412344842178, 3, 7, 1278177281203, 3, 2166929957825, 5, 3, 13, 7, 3, 5, 401161077561, 3, 83, 2192973922707, 3, 2042370258362, 71, 3, 1039023744844, 5, 3, 7, 31, 3, 5, 1062336033996, 3, 478041896438, 7, 3, 11, 2461592716536, 3, 1413860922649, 5, 3, 1290159556624, 935699288133, 3, 5, 17, 3, 7, 23, 3, 13, 37, 3, 41, 5, 3, 2016195300936, 11, 3, 5, 1760602759433, 3, 17, 13, 3, 1203441112243, 33719396479, 3, 7, 5, 3, 23, 61, 3, 5, 7, 3, 1374044578460]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x1624 : band asFor89 middle89 1624 candidate89x1624=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x1624 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 12993≤d) (hi : d<14017) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x1624 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1624+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
