import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x450 : List ℕ := [13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5, 26582562469, 3, 13, 11, 3, 29303591659, 23, 3, 7, 5, 3, 8277840815, 40397698595, 3, 5, 7, 3, 13017077890, 31, 3, 59, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x450 : band asFor281 middle281 450 candidate281x450=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x450 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3601≤d) (hi : d<3969) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x450 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<450+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
