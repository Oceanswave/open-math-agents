import TightSetup937
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate937x148 : List ℕ := [3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass937x148 : band asFor937 middle937 148 candidate937x148=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule937x148 {a d : ℕ} (ac : a<937) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1185≤d) (hi : d<1305) (big : 4578170<a*937*d) (mod : (a*937*d)%16=1) : Excludes (a*937*d) (a*937*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup937 ac ap am
  apply at_band pass937x148 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<148+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
