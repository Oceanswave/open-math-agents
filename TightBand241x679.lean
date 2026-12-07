import TightSetup241
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate241x679 : List ℕ := [3, 112682169879, 104182177374, 3, 5, 13, 3, 11, 23, 3, 37, 19269607270, 3, 7, 5, 3, 67, 14799657493, 3, 5, 7, 3, 71, 41, 3, 43, 133149093971, 3, 73698999393, 5, 3, 13, 156502627750, 3, 5, 29, 3, 17, 114121051886, 3, 11, 7, 3, 53, 5, 3, 55494248720, 37, 3, 5, 19, 3, 149741292136, 21919236902, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass241x679 : band asFor241 middle241 679 candidate241x679=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule241x679 {a d : ℕ} (ac : a<241) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 5433≤d) (hi : d<5881) (big : 4578170<a*241*d) (mod : (a*241*d)%16=1) : Excludes (a*241*d) (a*241*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup241 ac ap am
  apply at_band pass241x679 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<679+56
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
