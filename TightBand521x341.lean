import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x341 : List ℕ := [6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x341 : band asFor521 middle521 341 candidate521x341=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x341 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2729≤d) (hi : d<2921) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x341 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<341+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
