import TightSetup809
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate809x221 : List ℕ := [29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass809x221 : band asFor809 middle809 221 candidate809x221=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule809x221 {a d : ℕ} (ac : a<809) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1769≤d) (hi : d<1881) (big : 4578170<a*809*d) (mod : (a*809*d)%16=1) : Excludes (a*809*d) (a*809*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup809 ac ap am
  apply at_band pass809x221 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<221+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
