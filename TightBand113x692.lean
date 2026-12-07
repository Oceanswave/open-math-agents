import TightSetup113
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate113x692 : List ℕ := [7, 5, 3, 67, 14799657493, 3, 5, 7, 3, 71, 41, 3, 43, 133149093971, 3, 73698999393, 5, 3, 13, 156502627750, 3, 5, 29, 3, 17, 114121051886, 3, 11, 7, 3, 53, 5, 3, 55494248720, 37, 3, 5, 19, 3, 149741292136, 21919236902, 3, 7, 102399918292, 3, 102935648951, 5, 3, 31, 7, 3, 5, 144726164019, 3, 47, 43, 3, 13, 17, 3, 11, 5, 3, 7, 23, 3, 5, 77408552469, 3, 100989150325, 7, 3, 29750626881, 219488854206, 3, 17, 5, 3, 61, 31, 3, 5, 11, 3, 7, 85153056985, 3, 23, 79, 3, 5841592575, 5, 3, 11, 19, 3, 5, 59, 3, 213153407087, 175162325628, 3, 205175796032, 133510478872, 3, 7, 5, 3, 37, 13, 3, 5, 7, 3, 248705147526, 11, 3, 5771003241, 271695153368, 3, 73, 5, 3, 271804416108, 157299219744, 3, 5, 63456883695]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass113x692 : band asFor113 middle113 692 candidate113x692=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule113x692 {a d : ℕ} (ac : a<113) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 5537≤d) (hi : d<6561) (big : 4578170<a*113*d) (mod : (a*113*d)%16=1) : Excludes (a*113*d) (a*113*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup113 ac ap am
  apply at_band pass113x692 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<692+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
