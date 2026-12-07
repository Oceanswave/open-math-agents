import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x307 : List ℕ := [3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x307 : band asFor601 middle601 307 candidate601x307=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x307 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2457≤d) (hi : d<2537) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x307 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<307+10
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
