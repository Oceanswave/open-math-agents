import TightSetup769
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate769x233 : List ℕ := [5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass769x233 : band asFor769 middle769 233 candidate769x233=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule769x233 {a d : ℕ} (ac : a<769) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1865≤d) (hi : d<1985) (big : 4578170<a*769*d) (mod : (a*769*d)%16=1) : Excludes (a*769*d) (a*769*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup769 ac ap am
  apply at_band pass769x233 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<233+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
