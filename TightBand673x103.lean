import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x103 : List ℕ := [3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x103 : band asFor673 middle673 103 candidate673x103=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x103 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 825≤d) (hi : d<969) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x103 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<103+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
