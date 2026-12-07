import TightSetup137
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate137x1316 : List ℕ := [896162503294, 41, 3, 61, 59, 3, 7, 5, 3, 1009344889742, 103, 3, 5, 7, 3, 23, 119480349382, 3, 13, 11, 3, 19, 5, 3, 71, 625458316131, 3, 5, 414474363427, 3, 11, 13, 3, 43, 7, 3, 29, 5, 3, 37, 19, 3, 5, 83, 3, 490662256208, 17, 3, 7, 67, 3, 576440790564, 5, 3, 97, 7, 3, 5, 443088658824, 3, 101, 23, 3, 11, 61, 3, 860343461513, 5, 3, 7, 13, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass137x1316 : band asFor137 middle137 1316 candidate137x1316=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule137x1316 {a d : ℕ} (ac : a<137) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 10529≤d) (hi : d<11105) (big : 4578170<a*137*d) (mod : (a*137*d)%16=1) : Excludes (a*137*d) (a*137*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup137 ac ap am
  apply at_band pass137x1316 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1316+72
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
