import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x220 : List ℕ := [3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x220 : band asFor281 middle281 220 candidate281x220=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x220 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1761≤d) (hi : d<2129) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x220 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<220+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
