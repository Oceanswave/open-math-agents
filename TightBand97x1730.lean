import TightSetup97
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate97x1730 : List ℕ := [2016195300936, 11, 3, 5, 1760602759433, 3, 17, 13, 3, 1203441112243, 33719396479, 3, 7, 5, 3, 23, 61, 3, 5, 7, 3, 1374044578460, 107, 3, 2184252974957, 19, 3, 290609245716, 5, 3, 2485301096164, 73, 3, 5, 11, 3, 71, 67, 3, 1344031199506, 7, 3, 781834272571, 5, 3, 11, 13, 3, 5, 43, 3, 1367685869147, 53, 3, 7, 1093869618163, 3, 17, 5, 3, 1372518035816, 7, 3, 5, 31, 3, 1492837664257, 11, 3, 37, 1557943064733, 3, 13, 5, 3, 7, 673310353075, 3, 5, 41, 3, 2441766588366, 7, 3, 23, 13, 3, 2738487916965, 5, 3, 2259001006306, 17, 3, 5, 4533706545, 3, 7, 47, 3, 993182404832, 11, 3, 441059623883, 5, 3, 53, 37, 3, 5, 1814617520812, 3, 11, 1005947862551, 3, 1345595821737, 29, 3, 7, 5, 3, 19, 59, 3, 5, 7, 3, 31, 83]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass97x1730 : band asFor97 middle97 1730 candidate97x1730=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule97x1730 {a d : ℕ} (ac : a<97) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 13841≤d) (hi : d<14865) (big : 4578170<a*97*d) (mod : (a*97*d)%16=1) : Excludes (a*97*d) (a*97*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup97 ac ap am
  apply at_band pass97x1730 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1730+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
