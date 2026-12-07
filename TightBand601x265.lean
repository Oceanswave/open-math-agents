import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x265 : List ℕ := [3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x265 : band asFor601 middle601 265 candidate601x265=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x265 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2121≤d) (hi : d<2289) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x265 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<265+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
