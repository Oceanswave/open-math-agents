import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x728 : List ℕ := [5, 19, 3, 149741292136, 21919236902, 3, 7, 102399918292, 3, 102935648951, 5, 3, 31, 7, 3, 5, 144726164019, 3, 47, 43, 3, 13, 17, 3, 11, 5, 3, 7, 23, 3, 5, 77408552469, 3, 100989150325, 7, 3, 29750626881, 219488854206, 3, 17, 5, 3, 61, 31, 3, 5, 11, 3, 7, 85153056985, 3, 23, 79, 3, 5841592575, 5, 3, 11, 19, 3, 5, 59, 3, 213153407087, 175162325628, 3, 205175796032, 133510478872, 3, 7, 5, 3, 37, 13, 3, 5, 7, 3, 248705147526, 11, 3, 5771003241, 271695153368, 3, 73, 5, 3, 271804416108, 157299219744, 3, 5, 63456883695, 3, 93208152653, 116742003219, 3, 19, 7, 3, 13, 5, 3, 29, 61, 3, 5, 243176074272, 3, 130125527801, 37, 3, 7, 11, 3, 61210535187, 5, 3, 208153264805, 7, 3, 5, 41476557705, 3, 11, 17, 3, 205113965196, 190985967709]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x728 : band asFor89 middle89 728 candidate89x728=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x728 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 5825≤d) (hi : d<6849) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x728 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<728+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
