import TightSetup241
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate241x735 : List ℕ := [102399918292, 3, 102935648951, 5, 3, 31, 7, 3, 5, 144726164019, 3, 47, 43, 3, 13, 17, 3, 11, 5, 3, 7, 23, 3, 5, 77408552469, 3, 100989150325, 7, 3, 29750626881, 219488854206, 3, 17, 5, 3, 61, 31, 3, 5, 11, 3, 7, 85153056985, 3, 23, 79, 3, 5841592575, 5, 3, 11, 19, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass241x735 : band asFor241 middle241 735 candidate241x735=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule241x735 {a d : ℕ} (ac : a<241) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 5881≤d) (hi : d<6313) (big : 4578170<a*241*d) (mod : (a*241*d)%16=1) : Excludes (a*241*d) (a*241*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup241 ac ap am
  apply at_band pass241x735 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<735+54
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
