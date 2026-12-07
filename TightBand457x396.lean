import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x396 : List ℕ := [1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x396 : band asFor457 middle457 396 candidate457x396=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x396 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3169≤d) (hi : d<3329) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x396 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<396+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
