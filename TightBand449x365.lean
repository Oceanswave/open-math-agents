import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x365 : List ℕ := [23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x365 : band asFor449 middle449 365 candidate449x365=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x365 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2921≤d) (hi : d<3145) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x365 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<365+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
