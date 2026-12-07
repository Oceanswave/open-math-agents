import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x91 : List ℕ := [3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x91 : band asFor521 middle521 91 candidate521x91=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x91 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 729≤d) (hi : d<929) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x91 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<91+25
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
