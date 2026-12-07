import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x57 : List ℕ := [30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x57 : band asFor449 middle449 57 candidate449x57=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x57 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 457≤d) (hi : d<681) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x57 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<57+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
