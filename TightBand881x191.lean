import TightSetup881
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate881x191 : List ℕ := [11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass881x191 : band asFor881 middle881 191 candidate881x191=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule881x191 {a d : ℕ} (ac : a<881) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1529≤d) (hi : d<1657) (big : 4578170<a*881*d) (mod : (a*881*d)%16=1) : Excludes (a*881*d) (a*881*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup881 ac ap am
  apply at_band pass881x191 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<191+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
