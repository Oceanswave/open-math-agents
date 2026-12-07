import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x73 : List ℕ := [3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x73 : band asFor577 middle577 73 candidate577x73=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x73 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 585≤d) (hi : d<769) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x73 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<73+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
