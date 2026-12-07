import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x312 : List ℕ := [11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x312 : band asFor281 middle281 312 candidate281x312=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x312 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2497≤d) (hi : d<2865) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x312 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<312+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
