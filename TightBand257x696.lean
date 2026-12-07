import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x696 : List ℕ := [14799657493, 3, 5, 7, 3, 71, 41, 3, 43, 133149093971, 3, 73698999393, 5, 3, 13, 156502627750, 3, 5, 29, 3, 17, 114121051886, 3, 11, 7, 3, 53, 5, 3, 55494248720, 37, 3, 5, 19, 3, 149741292136, 21919236902, 3, 7, 102399918292, 3, 102935648951, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x696 : band asFor257 middle257 696 candidate257x696=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x696 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 5569≤d) (hi : d<5921) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x696 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<696+44
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
