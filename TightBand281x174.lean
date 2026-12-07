import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x174 : List ℕ := [7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x174 : band asFor281 middle281 174 candidate281x174=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x174 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1393≤d) (hi : d<1761) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x174 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<174+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
