import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x337 : List ℕ := [3, 5, 2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x337 : band asFor449 middle449 337 candidate449x337=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x337 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2697≤d) (hi : d<2921) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x337 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<337+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
