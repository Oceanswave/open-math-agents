import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x118 : List ℕ := [3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x118 : band asFor617 middle617 118 candidate617x118=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x118 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 945≤d) (hi : d<1105) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x118 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<118+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
