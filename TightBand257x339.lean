import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x339 : List ℕ := [2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x339 : band asFor257 middle257 339 candidate257x339=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x339 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2713≤d) (hi : d<3121) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x339 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<339+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
