import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x2008 : List ℕ := [3, 3658487897518, 13, 3, 1057679912660, 5, 3, 7, 127, 3, 5, 29, 3, 19, 7, 3, 1858395324141, 17, 3, 3427118649659, 5, 3, 109, 778117884277, 3, 5, 42355736793, 3, 7, 43, 3, 11, 19, 3, 17, 5, 3, 4170237949615, 482756483969, 3, 5, 13, 3, 61, 218200412286, 3, 360408136151, 41, 3, 7, 5, 3, 1357220244262, 11, 3, 5, 7, 3, 1887011447741, 23, 3, 2115964991323, 3365534864271, 3, 11, 5, 3, 13, 17, 3, 5, 588502426016, 3, 3888180961592, 3793883541524, 3, 2447648840523, 7, 3, 59, 5, 3, 23, 331956694424, 3, 5, 11, 3, 41, 19, 3, 7, 53, 3, 67, 5, 3, 11, 7, 3, 5, 47, 3, 1194852921572, 61, 3, 13, 4575092912563, 3, 2825679704604, 5, 3, 7, 71, 3, 5, 1653197279461, 3, 73, 7, 3, 2793496083553, 4348219973629, 3, 37, 5, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x2008 : band asFor89 middle89 2008 candidate89x2008=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x2008 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 16065≤d) (hi : d<17089) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x2008 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2008+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
