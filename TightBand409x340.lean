import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x340 : List ℕ := [3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x340 : band asFor409 middle409 340 candidate409x340=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x340 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2721≤d) (hi : d<2977) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x340 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<340+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
