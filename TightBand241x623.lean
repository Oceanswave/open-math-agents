import TightSetup241
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate241x623 : List ℕ := [5, 6901691548, 3, 121341237805, 29, 3, 7, 71, 3, 13, 5, 3, 1439352045, 7, 3, 5, 77472330299, 3, 23, 11, 3, 5490723765, 13, 3, 31, 5, 3, 7, 104485485372, 3, 5, 120938186628, 3, 29, 7, 3, 58689256124, 137155328729, 3, 49964544367, 5, 3, 17, 73, 3, 5, 53, 3, 7, 19, 3, 10547931212, 11, 3, 113867540281, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass241x623 : band asFor241 middle241 623 candidate241x623=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule241x623 {a d : ℕ} (ac : a<241) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4985≤d) (hi : d<5433) (big : 4578170<a*241*d) (mod : (a*241*d)%16=1) : Excludes (a*241*d) (a*241*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup241 ac ap am
  apply at_band pass241x623 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<623+56
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
