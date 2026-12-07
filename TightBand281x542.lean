import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x542 : List ℕ := [4754155122, 5, 3, 7, 17, 3, 5, 23, 3, 9258061597, 7, 3, 11, 46014962981, 3, 29648458307, 5, 3, 36093871191, 67, 3, 5, 71149794138, 3, 7, 13, 3, 29, 68000381689, 3, 23, 5, 3, 43, 11, 3, 5, 41, 3, 2122228783, 16478757056, 3, 86218222387, 31, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x542 : band asFor281 middle281 542 candidate281x542=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x542 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4337≤d) (hi : d<4705) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x542 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<542+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
