import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x118 : List ℕ := [3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x118 : band asFor601 middle601 118 candidate601x118=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x118 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 945≤d) (hi : d<1113) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x118 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<118+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
