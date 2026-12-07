import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x355 : List ℕ := [3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x355 : band asFor433 middle433 355 candidate433x355=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x355 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2841≤d) (hi : d<3081) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x355 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<355+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
