import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x2997 : List ℕ := [5602910130698, 3, 2203065830494, 12273384317966, 3, 7, 5, 3, 29, 4463200684688, 3, 5, 7, 3, 13, 11520787841753, 3, 12827722282153, 8789808900145, 3, 964095589661, 5, 3, 37, 8597829303485, 3, 5, 13, 3, 43, 61, 3, 11, 7, 3, 127, 5, 3, 665696986330, 107, 3, 5, 41, 3, 9977093763009, 10123398329462, 3, 7, 17, 3, 19, 5, 3, 13, 7, 3, 5, 53, 3, 23, 37, 3, 3818967837726, 239566427331, 3, 11, 5, 3, 7, 19, 3, 5, 43, 3, 79, 7, 3, 9673471822627, 73, 3, 103, 5, 3, 41, 157, 3, 5, 11, 3, 7, 7119337862122, 3, 13, 59, 3, 29, 5, 3, 11, 17, 3, 5, 10148474293887, 3, 5587068467107, 13, 3, 19, 1642478898594, 3, 7, 5, 3, 139, 10806318494401, 3, 5, 7, 3, 97, 11, 3, 15352436167590, 109, 3, 8130588559165, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x2997 : band asFor41 middle41 2997 candidate41x2997=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x2997 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 23977≤d) (hi : d<25001) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x2997 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2997+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
