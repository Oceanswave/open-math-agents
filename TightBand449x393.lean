import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x393 : List ℕ := [5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x393 : band asFor449 middle449 393 candidate449x393=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x393 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3145≤d) (hi : d<3369) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x393 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<393+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
