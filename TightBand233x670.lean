import TightSetup233
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate233x670 : List ℕ := [3, 7, 19, 3, 10547931212, 11, 3, 113867540281, 5, 3, 112682169879, 104182177374, 3, 5, 13, 3, 11, 23, 3, 37, 19269607270, 3, 7, 5, 3, 67, 14799657493, 3, 5, 7, 3, 71, 41, 3, 43, 133149093971, 3, 73698999393, 5, 3, 13, 156502627750, 3, 5, 29, 3, 17, 114121051886, 3, 11, 7, 3, 53, 5, 3, 55494248720, 37, 3, 5, 19, 3, 149741292136, 21919236902, 3, 7, 102399918292, 3, 102935648951, 5, 3, 31, 7, 3, 5, 144726164019, 3, 47, 43, 3, 13, 17, 3, 11, 5, 3, 7, 23, 3, 5, 77408552469, 3, 100989150325, 7, 3, 29750626881, 219488854206, 3, 17, 5, 3, 61, 31, 3, 5, 11, 3, 7, 85153056985, 3, 23, 79, 3, 5841592575, 5, 3, 11, 19, 3, 5, 59, 3, 213153407087, 175162325628, 3, 205175796032, 133510478872, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass233x670 : band asFor233 middle233 670 candidate233x670=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule233x670 {a d : ℕ} (ac : a<233) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 5361≤d) (hi : d<6385) (big : 4578170<a*233*d) (mod : (a*233*d)%16=1) : Excludes (a*233*d) (a*233*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup233 ac ap am
  apply at_band pass233x670 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<670+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
