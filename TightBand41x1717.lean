import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x1717 : List ℕ := [3, 5, 17, 3, 7, 23, 3, 13, 37, 3, 41, 5, 3, 2016195300936, 11, 3, 5, 1760602759433, 3, 17, 13, 3, 1203441112243, 33719396479, 3, 7, 5, 3, 23, 61, 3, 5, 7, 3, 1374044578460, 107, 3, 2184252974957, 19, 3, 290609245716, 5, 3, 2485301096164, 73, 3, 5, 11, 3, 71, 67, 3, 1344031199506, 7, 3, 781834272571, 5, 3, 11, 13, 3, 5, 43, 3, 1367685869147, 53, 3, 7, 1093869618163, 3, 17, 5, 3, 1372518035816, 7, 3, 5, 31, 3, 1492837664257, 11, 3, 37, 1557943064733, 3, 13, 5, 3, 7, 673310353075, 3, 5, 41, 3, 2441766588366, 7, 3, 23, 13, 3, 2738487916965, 5, 3, 2259001006306, 17, 3, 5, 4533706545, 3, 7, 47, 3, 993182404832, 11, 3, 441059623883, 5, 3, 53, 37, 3, 5, 1814617520812, 3, 11, 1005947862551, 3, 1345595821737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x1717 : band asFor41 middle41 1717 candidate41x1717=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x1717 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 13737≤d) (hi : d<14761) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x1717 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1717+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
