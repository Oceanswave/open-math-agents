import TightSetup769
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate769x216 : List ℕ := [7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass769x216 : band asFor769 middle769 216 candidate769x216=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule769x216 {a d : ℕ} (ac : a<769) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1729≤d) (hi : d<1865) (big : 4578170<a*769*d) (mod : (a*769*d)%16=1) : Excludes (a*769*d) (a*769*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup769 ac ap am
  apply at_band pass769x216 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<216+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
