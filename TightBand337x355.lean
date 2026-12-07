import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x355 : List ℕ := [3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x355 : band asFor337 middle337 355 candidate337x355=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x355 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2841≤d) (hi : d<3153) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x355 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<355+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
