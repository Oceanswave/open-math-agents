import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x76 : List ℕ := [3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x76 : band asFor601 middle601 76 candidate601x76=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x76 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 609≤d) (hi : d<777) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x76 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<76+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
