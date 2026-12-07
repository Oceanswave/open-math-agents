import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x1973 : List ℕ := [5, 17, 3, 2688620060029, 657363419762, 3, 71, 7, 3, 101, 5, 3, 2138704187842, 3770730158808, 3, 5, 1362409670720, 3, 17, 1951948879189, 3, 7, 11, 3, 13, 5, 3, 2298639038850, 7, 3, 5, 1455892161343, 3, 11, 1881431960952, 3, 3658487897518, 13, 3, 1057679912660, 5, 3, 7, 127, 3, 5, 29, 3, 19, 7, 3, 1858395324141, 17, 3, 3427118649659, 5, 3, 109, 778117884277, 3, 5, 42355736793, 3, 7, 43, 3, 11, 19, 3, 17, 5, 3, 4170237949615, 482756483969, 3, 5, 13, 3, 61, 218200412286, 3, 360408136151, 41, 3, 7, 5, 3, 1357220244262, 11, 3, 5, 7, 3, 1887011447741, 23, 3, 2115964991323, 3365534864271, 3, 11, 5, 3, 13, 17, 3, 5, 588502426016, 3, 3888180961592, 3793883541524, 3, 2447648840523, 7, 3, 59, 5, 3, 23, 331956694424, 3, 5, 11, 3, 41, 19, 3, 7, 53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x1973 : band asFor41 middle41 1973 candidate41x1973=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x1973 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 15785≤d) (hi : d<16809) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x1973 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1973+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
