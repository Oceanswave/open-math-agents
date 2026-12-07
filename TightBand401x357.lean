import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x357 : List ℕ := [8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x357 : band asFor401 middle401 357 candidate401x357=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x357 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2857≤d) (hi : d<3129) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x357 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<357+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
