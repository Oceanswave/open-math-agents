import TightSetup881
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate881x159 : List ℕ := [19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass881x159 : band asFor881 middle881 159 candidate881x159=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule881x159 {a d : ℕ} (ac : a<881) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1273≤d) (hi : d<1401) (big : 4578170<a*881*d) (mod : (a*881*d)%16=1) : Excludes (a*881*d) (a*881*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup881 ac ap am
  apply at_band pass881x159 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<159+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
