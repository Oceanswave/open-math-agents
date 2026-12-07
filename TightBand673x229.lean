import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x229 : List ℕ := [3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x229 : band asFor673 middle673 229 candidate673x229=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x229 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1833≤d) (hi : d<1977) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x229 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<229+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
