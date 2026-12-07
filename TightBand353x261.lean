import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x261 : List ℕ := [4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x261 : band asFor353 middle353 261 candidate353x261=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x261 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2089≤d) (hi : d<2377) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x261 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<261+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
