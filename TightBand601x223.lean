import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x223 : List ℕ := [3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x223 : band asFor601 middle601 223 candidate601x223=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x223 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1785≤d) (hi : d<1953) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x223 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<223+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
