import TightSetup809
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate809x102 : List ℕ := [19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass809x102 : band asFor809 middle809 102 candidate809x102=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule809x102 {a d : ℕ} (ac : a<809) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 817≤d) (hi : d<953) (big : 4578170<a*809*d) (mod : (a*809*d)%16=1) : Excludes (a*809*d) (a*809*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup809 ac ap am
  apply at_band pass809x102 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<102+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
