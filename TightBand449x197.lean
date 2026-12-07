import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x197 : List ℕ := [19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x197 : band asFor449 middle449 197 candidate449x197=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x197 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1577≤d) (hi : d<1801) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x197 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<197+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
