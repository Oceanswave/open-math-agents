import TightSetup769
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate769x114 : List ℕ := [11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass769x114 : band asFor769 middle769 114 candidate769x114=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule769x114 {a d : ℕ} (ac : a<769) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 913≤d) (hi : d<1049) (big : 4578170<a*769*d) (mod : (a*769*d)%16=1) : Excludes (a*769*d) (a*769*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup769 ac ap am
  apply at_band pass769x114 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<114+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
