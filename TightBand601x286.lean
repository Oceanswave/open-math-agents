import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x286 : List ℕ := [3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x286 : band asFor601 middle601 286 candidate601x286=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x286 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2289≤d) (hi : d<2457) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x286 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<286+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
