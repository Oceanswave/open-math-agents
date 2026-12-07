import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x241 : List ℕ := [3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x241 : band asFor521 middle521 241 candidate521x241=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x241 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1929≤d) (hi : d<2129) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x241 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<241+25
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
