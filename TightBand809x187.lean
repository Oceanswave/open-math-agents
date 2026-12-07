import TightSetup809
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate809x187 : List ℕ := [3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass809x187 : band asFor809 middle809 187 candidate809x187=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule809x187 {a d : ℕ} (ac : a<809) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1497≤d) (hi : d<1633) (big : 4578170<a*809*d) (mod : (a*809*d)%16=1) : Excludes (a*809*d) (a*809*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup809 ac ap am
  apply at_band pass809x187 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<187+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
