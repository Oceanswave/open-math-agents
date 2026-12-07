import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x326 : List ℕ := [3800158763, 3771621008, 3, 11849315345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x326 : band asFor577 middle577 326 candidate577x326=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x326 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2609≤d) (hi : d<2641) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x326 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<326+4
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
