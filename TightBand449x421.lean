import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x421 : List ℕ := [3, 11, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x421 : band asFor449 middle449 421 candidate449x421=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x421 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3369≤d) (hi : d<3393) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x421 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<421+3
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
